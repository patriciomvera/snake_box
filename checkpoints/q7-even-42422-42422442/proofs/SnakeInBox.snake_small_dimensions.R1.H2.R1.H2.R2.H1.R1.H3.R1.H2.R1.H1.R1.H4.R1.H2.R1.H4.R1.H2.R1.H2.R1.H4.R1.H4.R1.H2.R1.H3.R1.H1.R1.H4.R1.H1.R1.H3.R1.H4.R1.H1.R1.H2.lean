import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s28509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212987154456) (lf 57349) (lf 57349)) (node (lf 11289668611578869858322) (lf 9371846801737359360040) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974937) (lf 1062930883167813644) (lf 974937) (lf 974937)) (node (lf 1675403390463279188) (lf 936856487249608764) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 5033287691) (lf 14228676692) (lf 5033287691) (lf 5033287691)) (node (lf 68723839311931) (lf 9371783759039157452854) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369941) (lf 114362363183116) (lf 8389369941) (lf 8389369941)) (lf 141304224768237)) (node (node (lf 1269899) (lf 756691601501437976) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 9372081028500401651824) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1062939682751217700) (lf 6778560549) (lf 6778560549)) (lf 3440913)) (node (node (lf 8486322021408760414342) (lf 1144052852273938456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285601153092) (lf 720654014831771656) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091621) (lf 936853187104063524) (lf 139104396091621) (lf 139104396091621)) (lf 3539277))) (node (node (node (lf 1597579) (lf 138551552344088) (lf 1597579) (lf 1597579)) (node (lf 65424767508519) (lf 116560715481146) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728663) (lf 801730896981164044) (lf 1728663) (lf 1728663)) (node (lf 2023667) (lf 1062963874020294718) (lf 2023667) (lf 2023667))) (node (node (lf 13892706443) (lf 1008913531129298998) (lf 13892706443) (lf 13892706443)) (node (lf 34638576148511) (lf 9371810782835944980538) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843423) (lf 846764700405825550) (lf 1843423) (lf 1843423)) (lf 14093884496544902529118)) (node (node (lf 990895282853200020) (lf 1144006672784883736) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 117111747289221) (lf 17181597708) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 846774597218435122) (lf 16577798375) (lf 16577798375)) (lf 3522847)) (node (node (lf 128104447402121) (lf 7084369466302363254814) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298815684) (lf 7010501413119470108680) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13503521126143666995278) (lf 8707709970787567370278) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 1080971123556745246) (lf 13221568645) (lf 13221568645)) (node (lf 1515577) (lf 123158724870216) (lf 1515577) (lf 1515577)) (node (lf 1843417) (lf 140748628738060) (lf 1843417) (lf 1843417)) (lf 17248886969)) (node (node (lf 7748434236364146507923) (lf 918841539252813888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866551) (lf 9298239979323086733370) (lf 140200551866551) (lf 140200551866551)) (node (lf 9445746397716005191840) (lf 7010609502809062080526) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17249067249)) (node (node (lf 8191210140627843104910) (lf 1135007169977434136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259987013) (lf 1062972118612672548) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 1062957274937262148) (lf 15638241481) (lf 15638241481)) (lf 3260715)) (node (node (lf 2885984269) (lf 7600959365160463040542) (lf 2885984269) (lf 2885984269)) (node (lf 114912858317001) (lf 1153022668803866632) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762366017742) (lf 8781496949281563050026) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3244399))) (node (node (node (lf 1677795335) (lf 13087719478) (lf 1677795335) (lf 1677795335)) (node (lf 34638576115755) (lf 131955623329876) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810587) (lf 1062950674377408524) (lf 1810587) (lf 1810587)) (lf 16980599019)) (node (node (lf 10671546503) (lf 1080976073842098252) (lf 10671546503) (lf 10671546503)) (node (lf 175926223011896) (lf 9298239982621621616704) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925315) (lf 1153055654555844622) (lf 1925315) (lf 1925315)) (lf 3219847)) (node (node (lf 10773348921001831055364) (lf 954873077803057176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262138234951729288) (lf 116012436881464) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 8560054952304818077732) (lf 16040943787) (lf 16040943787)) (lf 3506497)) (node (node (lf 1958055) (lf 123156577386536) (lf 1958055) (lf 1958055)) (node (lf 1745107) (lf 1071971069651173384) (lf 1745107) (lf 1745107)) (node (lf 141303419347153) (lf 1153025970157371442) (lf 141303419347153) (lf 141303419347153)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 107214597963800) (lf 548883) (lf 548883)) (node (lf 102816619585683) (lf 109963377180726) (lf 102816619585683) (lf 102816619585683)) (node (lf 679959) (lf 101165807632396) (lf 679959) (lf 679959)) (node (lf 16443662549) (lf 1153029269363392572) (lf 16443662549) (lf 16443662549))) (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (node (lf 12953559227) (lf 9371846809433940754486) (lf 12953559227) (lf 12953559227)) (node (lf 16980386013) (lf 130855843250188) (lf 16980386013) (lf 16980386013)) (lf 141304224719085)) (node (node (lf 12550660251) (lf 900806791724777496) (lf 12550660251) (lf 12550660251)) (node (lf 1663171) (lf 114358336774152) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1062940782262845478) (lf 15638241445) (lf 15638241445)) (lf 3178773)) (node (node (lf 57727112241189) (lf 100066161770526) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285601103884) (lf 6936642379230459625480) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1135039063399416036) (lf 1044949473765949476) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3457359))) (node (node (node (lf 1089541) (lf 819744752982736926) (lf 1089541) (lf 1089541)) (node (lf 93696104730989123407855638) (lf 139650460008506) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023575) (lf 882795691481792524) (lf 2023575) (lf 2023575)) (node (lf 17114783987) (lf 1153051259730493502) (lf 17114783987) (lf 17114783987))) (node (node (lf 927828394254614662) (lf 1144021519950659638) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106115691405495) (lf 9298059835337991585850) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 6936714440123032567822) (lf 1843297) (lf 1843297)) (lf 115457101795695841518534718)) (node (node (lf 1302559) (lf 13422362648) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 122609506304014) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 855785095008075832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709)) (node (node (lf 101716168319113) (lf 7084387480700872769566) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322848423038629232654) (lf 6936723444023752441864) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140203907735783) (lf 6936777505910978658346) (lf 140203907735783) (lf 140203907735783)) (lf 3514795))) (node (node (node (lf 882795696851320965) (lf 13087604776) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 35737953443865) (lf 113263388508236) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 855777391849848844) (lf 761883) (lf 761883)) (lf 1153056760913526968)) (node (node (lf 1243006692703223812) (lf 1135012670153392192) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12819292319) (lf 8855337980866691924032) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 8707709957593427836942) (lf 942183) (lf 942183)) (lf 17249050865)) (node (node (lf 15100813471) (lf 927843783054671896) (lf 15100813471) (lf 15100813471)) (node (lf 12101460469257547055112) (lf 950360687853895722) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638012073) (lf 17181573280) (lf 15638012073) (lf 15638012073)) (lf 3227955)) (node (node (lf 7315218445) (lf 9371846796239801221150) (lf 7315218445) (lf 7315218445)) (node (lf 132505178595529) (lf 8560136001704948105224) (lf 132505178595529) (lf 132505178595529)) (node (lf 202317723713644) (lf 8707718980185845383210) (lf 202317723713644) (lf 202317723713644)) (lf 3408241))) (node (node (node (lf 4899151881) (lf 13087752250) (lf 4899151881) (lf 4899151881)) (node (lf 138001394393267) (lf 138553498501216) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728715) (lf 114361826246668) (lf 1728715) (lf 1728715)) (lf 17114816699)) (node (node (lf 31337759285257) (lf 1135020368882270286) (lf 31337759285257) (lf 31337759285257)) (node (lf 17248559295) (lf 8855365006862502707272) (lf 17248559295) (lf 17248559295)) (node (lf 1597603) (lf 6936714443421567451156) (lf 1597603) (lf 1597603)) (lf 3318163)) (node (node (lf 1026913085091496068) (lf 927853678659469336) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 140750105501756) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 6936777502612443775012) (lf 1941613) (lf 1941613)) (lf 3195205)) (node (node (lf 11476983951) (lf 6863008542915004121128) (lf 11476983951) (lf 11476983951)) (node (lf 1744981) (lf 1153051256106614792) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 8560136028093227171896) (lf 16175145169) (lf 16175145169)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 109964249595928) (lf 1204357) (lf 1204357)) (node (lf 1089971177395601554) (lf 123157516910646) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 13959954444) (lf 974871) (lf 974871)) (node (lf 16443547861) (lf 140751448539196) (lf 16443547861) (lf 16443547861))) (node (node (lf 630797) (lf 17047249022) (lf 630797) (lf 630797)) (node (lf 138551351550138) (lf 9371873831031705026614) (lf 138551351550138) (lf 138551351550138)) (node (lf 1810645) (lf 1071984262045827084) (lf 1810645) (lf 1810645)) (lf 139104127525053)) (node (node (lf 12684894363) (lf 1144001175226662936) (lf 12684894363) (lf 12684894363)) (node (lf 97926681115941660810297348) (lf 140751649439752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 846770199171924010) (lf 16443547845) (lf 16443547845)) (lf 3375385)) (node (node (lf 31338833158153) (lf 112160789856286) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323589) (lf 846764700003172360) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399366860) (lf 1153051257985663012) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 864780749256523806) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 116561118134336) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 1071946878649925644) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 1153051260133146692) (lf 16577781943) (lf 16577781943))) (node (node (lf 18253725704) (lf 918841538850160698) (lf 18253725704) (lf 18253725704)) (node (lf 12953575607) (lf 9298077849736501100602) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818524) (lf 1153011674090078222) (lf 193520556818524) (lf 193520556818524)) (lf 9445881521099733975230)) (node (node (lf 10551960982613777367054) (lf 15033171992) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912811079) (lf 116010826072120) (lf 6912811079) (lf 6912811079)) (node (lf 13282160193960349040712) (lf 882808891795603516) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211559)) (node (node (lf 15637749897) (lf 9371783745845017919518) (lf 15637749897) (lf 15637749897)) (node (lf 131405666967755) (lf 7010528434717234380808) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114734831) (lf 6936804527508742930474) (lf 17114734831) (lf 17114734831)) (lf 3228003))) (node (node (node (lf 9597689991) (lf 918841537642201128) (lf 9597689991) (lf 9597689991)) (node (lf 12953526455) (lf 138552156323916) (lf 12953526455) (lf 12953526455)) (node (lf 1007691) (lf 1071950177184858124) (lf 1007691) (lf 1007691)) (lf 1153055660596461752)) (node (node (lf 14295408773) (lf 1008916280780783688) (lf 14295408773) (lf 14295408773)) (node (lf 9371810785588751548574) (lf 8855355995265201438784) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925349) (lf 8560145012202737745934) (lf 1925349) (lf 1925349)) (lf 141304224555201)) (node (node (lf 319523) (lf 1144016568389681176) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 950367284923760682) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 6272640672762163413028) (lf 7315742763) (lf 7315742763)) (lf 3178809)) (node (node (lf 7315365901) (lf 9372026940224896368670) (lf 7315365901) (lf 7315365901)) (node (lf 132506252353741) (lf 1153024867827154952) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363565) (lf 1062963872678117418) (lf 141303419363565) (lf 141303419363565)) (lf 3506545))) (node (node (node (lf 110512261111943) (lf 13087801408) (lf 110512261111943) (lf 110512261111943)) (node (lf 7010609527555859234970) (lf 139654889193596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1663131) (lf 1098981670956531724) (lf 1663131) (lf 1663131)) (lf 2072701)) (node (node (lf 10330573028832560988168) (lf 1144030866671910996) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559201) (lf 9298086866831360507980) (lf 12953559201) (lf 12953559201)) (node (lf 7852597349) (lf 8560136008302017871892) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 10847144912192706764834) (lf 1080977167783411736) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13758980235) (lf 122609506746436) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 7010609514903689986084) (lf 7584194661) (lf 7584194661)) (lf 3375433)) (node (node (lf 16040386703) (lf 8855274917277769089064) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726248130400632852) (lf 765690004797243404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255348851) (lf 140751448506424) (lf 8255348851) (lf 8255348851)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 123158389325848) (lf 1335431) (lf 1335431)) (node (lf 34638441930803) (lf 105565599039546) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023641) (lf 134151156957196) (lf 2023641) (lf 2023641)) (node (lf 8523800691) (lf 1153049060572987452) (lf 8523800691) (lf 8523800691))) (node (node (lf 5301854223) (lf 878307492667850806) (lf 5301854223) (lf 5301854223)) (node (lf 69823350956091) (lf 7600923351756606799930) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 140753326931980) (lf 794719) (lf 794719)) (lf 9445872513899808129212)) (node (node (lf 14832607393) (lf 918826688060915736) (lf 14832607393) (lf 14832607393)) (node (lf 112713432342661) (lf 116011093688332) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 1044928582776586282) (lf 7449944167) (lf 7449944167)) (lf 3408159)) (node (node (lf 11342766245) (lf 131951999451166) (lf 11342766245) (lf 11342766245)) (node (lf 990906280989769924) (lf 1062937482117349384) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826572574799) (lf 7010609516003201613862) (lf 69826572574799) (lf 69826572574799)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 918841536971112478) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925142) (lf 139650862661696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 855775192826560524) (lf 15101272277) (lf 15101272277)) (node (lf 17248985321) (lf 140753864622196) (lf 17248985321) (lf 17248985321))) (node (node (lf 10134659219) (lf 1135009371618508858) (lf 10134659219) (lf 10134659219)) (node (lf 17114341567) (lf 9371873833230728282170) (lf 17114341567) (lf 17114341567)) (node (lf 141302345441441) (lf 936842190511226894) (lf 141302345441441) (lf 141302345441441)) (lf 17249067261)) (node (node (lf 105014166282391) (lf 864791188308672536) (lf 105014166282391) (lf 105014166282391)) (node (lf 15503843527) (lf 17181696160) (lf 15503843527) (lf 15503843527)) (node (lf 16175145191) (lf 140750106132540) (lf 16175145191) (lf 16175145191)) (lf 3326247)) (node (node (lf 12550758539) (lf 8855301933377975222302) (lf 12550758539) (lf 12550758539)) (node (lf 8191291231262545068174) (lf 936846588155150344) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 7231970447087142141994) (lf 140203773452495) (lf 140203773452495)) (lf 3309929))) (node (node (node (lf 11208417415) (lf 1144021519011135528) (lf 11208417415) (lf 11208417415)) (node (lf 1531963) (lf 131955220676686) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 846777889042399244) (lf 1827037) (lf 1827037)) (lf 8389615675)) (node (node (lf 3691192343) (lf 1135017070347386952) (lf 3691192343) (lf 3691192343)) (node (lf 1441187619047702584) (lf 8855365002464456196160) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1062963870799069198) (lf 1925351) (lf 1925351)) (lf 9482770506746634698944)) (node (node (lf 1368227) (lf 1080969471201902616) (lf 1368227) (lf 1368227)) (node (lf 128107132035209) (lf 1071972721200316458) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 6789167521225479897124) (lf 15906726091) (lf 15906726091)) (lf 3375425)) (node (node (lf 1400975) (lf 109962437656616) (lf 1400975) (lf 1400975)) (node (lf 1080987069898670284) (lf 936856483759947784) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194345) (lf 8560136024794692288562) (lf 16175194345) (lf 16175194345)) (lf 3309941))) (node (node (node (lf 109962438189190) (lf 13691805772) (lf 109962438189190) (lf 109962438189190)) (node (lf 9224218816401005428890) (lf 7600896327959819272246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321749) (lf 1044939574134423564) (lf 6510321749) (lf 6510321749)) (lf 14020088513050675216444)) (node (node (lf 2080595979) (lf 1135039060579942512) (lf 2080595979) (lf 2080595979)) (node (lf 17248559289) (lf 9372081008709192351820) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 765702107344224292) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 12282306727) (lf 1135023662652096536) (lf 12282306727) (lf 12282306727)) (node (lf 1679437) (lf 882780298318807048) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 8707709969688055742500) (lf 68726792429645) (lf 68726792429645)) (lf 3375437)) (node (node (lf 1974465) (lf 7600959370658021179432) (lf 1974465) (lf 1974465)) (node (lf 8117540287063797563540) (lf 140747017928716) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 7231979464182001549372) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 107213658325016) (lf 155653) (lf 155653)) (node (lf 11289920815357227327522) (lf 9371900844932887904296) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 729111) (lf 90170691190796) (lf 729111) (lf 729111)) (node (lf 13724936101522781798484) (lf 8560172059089269456956) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476787339) (lf 15033720928) (lf 11476787339) (lf 11476787339)) (node (lf 8389107771) (lf 9298023804341949300790) (lf 8389107771) (lf 8389107771)) (node (lf 8389369933) (lf 140750642249740) (lf 8389369933) (lf 8389369933)) (lf 141304224768189)) (node (node (lf 1532059) (lf 10603446296) (lf 1532059) (lf 1532059)) (node (lf 614467) (lf 950352988990685192) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1071946882005975076) (lf 15906709733) (lf 15906709733)) (lf 3457297)) (node (node (lf 1384489) (lf 92369580261406) (lf 1384489) (lf 1384489)) (node (lf 12249052438445024641036) (lf 6936615357632695353352) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091597) (lf 8560145024297365651492) (lf 139104396091597) (lf 139104396091597)) (lf 3359055))) (node (node (node (lf 1335443) (lf 878294296917508126) (lf 1335443) (lf 1335443)) (node (lf 34638307680295) (lf 123157785346106) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 828752495148040204) (lf 1826967) (lf 1826967)) (node (lf 2089207) (lf 1071971073275052094) (lf 2089207) (lf 2089207))) (node (node (lf 10671480967) (lf 1080963977066709046) (lf 10671480967) (lf 10671480967)) (node (lf 69823216705591) (lf 7527172404258653405242) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 114359947870222) (lf 1827023) (lf 1827023)) (lf 14093884496544902398014)) (node (node (lf 120958896832666) (lf 12214255640) (lf 120958896832666) (lf 120958896832666)) (node (lf 8412670172896167502018) (lf 17181696012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 855781796473192498) (lf 15638257831) (lf 15638257831)) (lf 3178789)) (node (node (lf 12416524453) (lf 7527091324072197799966) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 7231862342004387381256) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182222) (lf 8781496947082539794470) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 1134996726899245086) (lf 11074183301) (lf 11074183301)) (node (lf 35737953558569) (lf 131954818023496) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777865) (lf 801734195516096524) (lf 1777865) (lf 1777865)) (lf 17248755897)) (node (node (lf 1220629) (lf 954870336271843392) (lf 1220629) (lf 1220629)) (node (lf 12819325087) (lf 9372026955618059157562) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005126304) (lf 7231970431693979353102) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17249067233)) (node (node (lf 8191210140627843072142) (lf 864793387331960856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57730333745221) (lf 140752454975524) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241449) (lf 1071964474192019524) (lf 15638241449) (lf 15638241449)) (lf 3391789)) (node (node (lf 7315218469) (lf 7822320294045380313118) (lf 7315218469) (lf 7315218469)) (node (lf 123709085573325) (lf 7010609499510527197192) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 9002857878166480322602) (lf 1974385) (lf 1974385)) (lf 3285391))) (node (node (node (lf 1677795333) (lf 12482723875) (lf 1677795333) (lf 1677795333)) (node (lf 105016045559987) (lf 138552693194836) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827019) (lf 140749836845068) (lf 1827019) (lf 1827019)) (lf 16980598971)) (node (node (lf 12282224791) (lf 1135019269370642508) (lf 12282224791) (lf 12282224791)) (node (lf 12953575613) (lf 9372026958916594040896) (lf 12953575613) (lf 12953575613)) (node (lf 1925283) (lf 765699907515662356) (lf 1925283) (lf 1925283)) (lf 3227907)) (node (node (lf 92370051022980) (lf 1008916274136809496) (lf 92370051022980) (lf 92370051022980)) (node (lf 8560262142083443769480) (lf 116012436914236) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 8707628904894762926116) (lf 16846250155) (lf 16846250155)) (lf 3522881)) (node (node (lf 1564815) (lf 131952670539816) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 1098992667415445512) (lf 1728707) (lf 1728707)) (node (lf 17248952557) (lf 140751448457266) (lf 17248952557) (lf 17248952557)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265520603160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213631667) (lf 112162400469046) (lf 133603213631667) (lf 133603213631667)) (node (lf 778263) (lf 103364830920716) (lf 778263) (lf 778263)) (node (lf 139104664576213) (lf 1044949475376562236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 909820593553129611) (lf 16912769148) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 139101174472891) (lf 7600977392753112088630) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843421) (lf 134154378182668) (lf 1843421) (lf 1843421)) (lf 141304224653533)) (node (node (lf 12550627475) (lf 918821190502694936) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 116012436488200) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 140748629737510) (lf 16443613413) (lf 16443613413)) (lf 3195157)) (node (node (lf 31338833174537) (lf 102265185058846) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082885) (lf 936830095480487944) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152652) (lf 1062963872275464228) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539279))) (node (node (node (lf 872488965) (lf 878301993499017246) (lf 872488965) (lf 872488965)) (node (lf 93696104730989123407757334) (lf 109964048269376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 114360215437324) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880247) (lf 1153052359242137662) (lf 16577880247) (lf 16577880247))) (node (node (lf 1006739465) (lf 864793393975787578) (lf 1006739465) (lf 1006739465)) (node (lf 12953575611) (lf 9371846811632964010042) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348696) (lf 7010501416418004992014) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358985975)) (node (node (lf 10551960965571011592206) (lf 13690830872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 140752454795278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 1062950677867495480) (lf 1908841) (lf 1908841)) (lf 3309861)) (node (node (lf 128104447385737) (lf 7379535385880762466334) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920488879339945998) (lf 936839991085285384) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192058063) (lf 7010564482205951082538) (lf 132507192058063) (lf 132507192058063)) (lf 3539297))) (node (node (node (lf 1006706695) (lf 837761900606865448) (lf 1006706695) (lf 1006706695)) (node (lf 11511056563710617518104) (lf 116561923440716) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 680011) (lf 114360618139660) (lf 680011) (lf 680011)) (lf 1153056760913395896)) (node (node (lf 1243039678052057092) (lf 1135014321366990912) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 17114325175) (lf 9298059838636526469184) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 8781496933888400261134) (lf 942187) (lf 942187)) (lf 17249050849)) (node (node (lf 15101075617) (lf 954865381221548056) (lf 15101075617) (lf 15101075617)) (node (lf 12101532535098123534344) (lf 950362886877184042) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8855486620552901755048) (lf 1062977066146562152) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277107)) (node (node (lf 4093943821) (lf 9298077834343338311710) (lf 4093943821) (lf 4093943821)) (node (lf 132506252353743) (lf 8707709954294892953608) (lf 132506252353743) (lf 132506252353743)) (node (lf 202317723713640) (lf 1153025969620500522) (lf 202317723713640) (lf 202317723713640)) (lf 3441009))) (node (node (node (lf 4899282953) (lf 12885426211) (lf 4899282953) (lf 4899282953)) (node (lf 103916399583387) (lf 139653010145376) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056403) (lf 1044938474622779404) (lf 2056403) (lf 2056403)) (lf 16846315707)) (node (node (lf 10330428896601853558792) (lf 1008922877850550356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197744801) (lf 9298086864632337252424) (lf 141300197744801) (lf 141300197744801)) (node (lf 8929278100447367282850) (lf 6936741465019331723284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326211)) (node (node (lf 125355399856260) (lf 1135019264605519896) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 140751649865788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930667) (lf 6936804524210208047140) (lf 68727060930667) (lf 68727060930667)) (lf 3260741)) (node (node (lf 16040419495) (lf 7379535391378320605224) (lf 16040419495) (lf 16040419495)) (node (lf 64327135043605) (lf 1153055654153191432) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952529) (lf 1153024871048380472) (lf 17248952529) (lf 17248952529)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 112163272884248) (lf 1335429) (lf 1335429)) (node (lf 1089973376418857106) (lf 131953610063926) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038938879508502) (lf 127554087092236) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461525) (lf 8707908141265799938108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1171471) (lf 837769597188259894) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1099005860212703244) (lf 16980353229) (lf 16980353229)) (lf 9445872513900345131228)) (node (node (lf 12684845205) (lf 11274616856) (lf 12684845205) (lf 12684845205)) (node (lf 97926681115943859833552900) (lf 116009482878988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 855777398426681386) (lf 16443547813) (lf 16443547813)) (lf 3424537)) (node (node (lf 57728185999397) (lf 113260301500446) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960662733) (lf 855771899257929736) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 6936741474914936373286) (lf 1957999) (lf 1957999)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 878307491057238046) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669479) (lf 123158187999296) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 140748494503948) (lf 6510288969) (lf 6510288969)) (node (lf 17249001717) (lf 1062977069367787624) (lf 17249001717) (lf 17249001717))) (node (node (lf 18253709320) (lf 954870335869190202) (lf 18253709320) (lf 18253709320)) (node (lf 106115691372703) (lf 9371864826031473524794) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556818520) (lf 6936723447322287325198) (lf 193520556818520) (lf 193520556818520)) (lf 9445881521099197104318)) (node (node (lf 86441664369572064459407374) (lf 16107044888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 129756533358700) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960349040680) (lf 114361827065916) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227943)) (node (node (lf 8560118005452542083208) (lf 7379562407478526738462) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858300559) (lf 936842190108573704) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194319) (lf 7010591503803715354666) (lf 16175194319) (lf 16175194319)) (lf 3342691))) (node (node (node (lf 10134560903) (lf 954870334661230632) (lf 10134560903) (lf 10134560903)) (node (lf 12416639145) (lf 139651667968076) (lf 12416639145) (lf 12416639145)) (node (lf 614427) (lf 140748897206284) (lf 614427) (lf 614427)) (lf 2056315)) (node (node (lf 116558232961156) (lf 1080973869248479267) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 9298077853035035983936) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1153025967741452302) (lf 1990885) (lf 1990885)) (lf 17248952545)) (node (node (lf 352291) (lf 900825483422728216) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 116012436766762) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 6936723459416915230756) (lf 7449960491) (lf 7449960491)) (lf 3277113)) (node (node (lf 1351139265865875468) (lf 100066832859176) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 132506252353737) (lf 936853185225015304) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 140751448391722) (lf 132507192107217) (lf 132507192107217)) (lf 3178869))) (node (node (node (lf 110512261111941) (lf 13423108168) (lf 110512261111941) (lf 110512261111941)) (node (lf 9224227824150620029098) (lf 7084387493895012302902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056347) (lf 140750105313292) (lf 2056347) (lf 2056347)) (lf 68727329366077)) (node (node (lf 10330573028832560971784) (lf 1080987068958376032) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17248559293) (lf 8855446073854818779212) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 1153024868632461332) (lf 7047258181) (lf 7047258181)) (lf 3178761)) (node (node (lf 10847144904496058220550) (lf 1135020364117164056) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 140753462091886) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930637) (lf 7231970443788607258660) (lf 68727060930637) (lf 68727060930637)) (lf 3408201)) (node (node (lf 1071961176328683662) (lf 7379562412976084877352) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 134704738771141) (lf 846754799297871884) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 1153049060304551992) (lf 7852679219) (lf 7852679219)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 131952334995480) (lf 1597575) (lf 1597575)) (node (lf 31339772796967) (lf 109963645616186) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777815) (lf 17181179916) (lf 1777815) (lf 1777815)) (node (lf 8523800679) (lf 8781713131959281877052) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961593097067773902854) (lf 900827140072210486) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35738356211743) (lf 7822284280641524072506) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 140753461166092) (lf 778319) (lf 778319)) (lf 9335178535360133824700)) (node (node (lf 14832607381) (lf 927833887449874456) (lf 14832607381) (lf 14832607381)) (node (lf 125908377215173) (lf 122608163454988) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 1062942981286101034) (lf 7047274535) (lf 7047274535)) (lf 3440927)) (node (node (lf 12416524455) (lf 138549069316126) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697860) (lf 1071944681372106760) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438324303) (lf 7231970444888118886438) (lf 69826438324303) (lf 69826438324303)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 954870333990141982) (lf 4630814725) (lf 4630814725)) (node (lf 9076626847213796245654) (lf 112163608428616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 114360349671436) (lf 14564368585) (lf 14564368585)) (node (lf 17248985273) (lf 1153051262549065832) (lf 17248985273) (lf 17248985273))) (node (node (lf 12013707411) (lf 1135014320964337722) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117023) (lf 8855392020763685584954) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345375905) (lf 6936804512115580141582) (lf 141302345375905) (lf 141302345375905)) (lf 141304359002353)) (node (node (lf 105014166282383) (lf 900819985864507416) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 950352990869733412) (lf 13893165191) (lf 13893165191)) (node (lf 15638257865) (lf 1062953976402378814) (lf 15638257865) (lf 15638257865)) (lf 3162411)) (node (node (lf 15772115115) (lf 9298023791147809767454) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297806) (lf 1153019370268934152) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 936852087995072554) (lf 17114718439) (lf 17114718439)) (lf 3342697))) (node (node (node (lf 13356032135) (lf 12214255651) (lf 13356032135) (lf 13356032135)) (node (lf 34638710399027) (lf 138552290541646) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810643) (lf 855785088431357964) (lf 1810643) (lf 1810643)) (lf 8523833403)) (node (node (lf 3691241495) (lf 1144024269602144328) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047702584) (lf 9298086860234290741312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 1071971070053826574) (lf 1990887) (lf 1990887)) (lf 3162371)) (node (node (lf 1400995) (lf 1135012667535654936) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 1098994318964588586) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 6936741473815424745508) (lf 15906726059) (lf 15906726059)) (lf 3408193)) (node (node (lf 1958059) (lf 112161460944936) (lf 1958059) (lf 1958059)) (node (lf 1080987069898670280) (lf 1153029265873731592) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363537) (lf 8707709977384637136946) (lf 141303419363537) (lf 141303419363537)) (lf 3252619))) (node (node (node (lf 109962438189188) (lf 13825761358) (lf 109962438189188) (lf 109962438189188)) (node (lf 9224227823600260169882) (lf 8264979114614571089974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 1062953972912341004) (lf 6510321741) (lf 6510321741)) (lf 14020088513050138345532)) (node (node (lf 3959676955) (lf 1144052852273938467) (lf 3959676955) (lf 3959676955)) (node (lf 17248559265) (lf 9371900865823608832078) (lf 17248559265) (lf 17248559265)) (node (lf 7315693605) (lf 846766900637040676) (lf 7315693605) (lf 7315693605)) (lf 3293455)) (node (node (lf 100616656707719) (lf 1144030862041055256) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551710789) (lf 114358336192520) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501005) (lf 8781496945983028166692) (lf 8389501005) (lf 8389501005)) (lf 3391821)) (node (node (lf 16107700392) (lf 7822320299542938452008) (lf 16107700392) (lf 16107700392)) (node (lf 9003002018649834406036) (lf 87970862497804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 8560145037491505184828) (lf 2007157) (lf 2007157)) (lf 3539327))))) (node (node (node (node (node (lf 90119) (lf 1335320) (lf 90119) (lf 90119)) (node (lf 11289920813158002606098) (lf 102266795671606) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 680007) (lf 91270202834956) (lf 680007) (lf 680007)) (node (lf 1675407238955302996) (lf 8707746011679214305340) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 13624270987) (lf 15033983072) (lf 13624270987) (lf 13624270987)) (node (lf 8389140541) (lf 9371810780636921724982) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 127557308317708) (lf 15101305045) (lf 15101305045)) (lf 139105067245805)) (node (node (lf 10671579283) (lf 837756396002066456) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 950362884595482632) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 140748495519780) (lf 16443580645) (lf 16443580645)) (lf 3490065)) (node (node (lf 31338833174565) (lf 7084306415907579953182) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124496039062568972) (lf 936826796945555464) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127590605) (lf 8707718976887310499876) (lf 139104127590605) (lf 139104127590605)) (lf 3408207))) (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (node (lf 93694038668630720082395158) (lf 131953878499386) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023623) (lf 846766893925957644) (lf 2023623) (lf 2023623)) (node (lf 2023655) (lf 140751448555582) (lf 2023655) (lf 2023655))) (node (node (lf 13892706439) (lf 1080971125167358006) (lf 13892706439) (lf 13892706439)) (node (lf 69823216705567) (lf 7600959380553625829434) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 1062937482520002574) (lf 2089183) (lf 2089183)) (lf 14093884496544365527102)) (node (node (lf 120958896783508) (lf 12482723864) (lf 120958896783508) (lf 120958896783508)) (node (lf 7822338331541218279556) (lf 122606285078542) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 1062947379332612146) (lf 16577781927) (lf 16577781927)) (lf 3195173)) (node (node (lf 11342749833) (lf 9297978755151535980574) (lf 11342749833) (lf 11342749833)) (node (lf 61028197523471) (lf 936838891573641224) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735787) (lf 1153024869840420902) (lf 140203907735787) (lf 140203907735787)) (lf 3473761))) (node (node (node (lf 13221666949) (lf 1135014319085289502) (lf 13221666949) (lf 13221666949)) (node (lf 35737953558553) (lf 138551887888456) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 828755793682972684) (lf 761931) (lf 761931)) (lf 15638143161)) (node (node (lf 46730922074131) (lf 1008913531800387648) (lf 46730922074131) (lf 46730922074131)) (node (lf 17114325179) (lf 9372080998813587701818) (lf 17114325179) (lf 17114325179)) (node (lf 843877) (lf 936852086116024334) (lf 843877) (lf 843877)) (lf 17249067201)) (node (node (lf 8191210140077751713934) (lf 900822184887795736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 950352991003951142) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 140750643003460) (lf 16175145161) (lf 16175145161)) (lf 3162419)) (node (node (lf 4093992973) (lf 8855337962174994251806) (lf 4093992973) (lf 4093992973)) (node (lf 132505178595533) (lf 7231970428395444469768) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946281) (lf 1153024870108856362) (lf 62129856946281) (lf 62129856946281)) (lf 3342703))) (node (node (node (lf 40133852209157) (lf 12483584058) (lf 40133852209157) (lf 40133852209157)) (node (lf 138001528627387) (lf 139652204838996) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056415) (lf 855787287454646284) (lf 2056415) (lf 2056415)) (lf 17114816755)) (node (node (lf 12282159239) (lf 1144026468625399884) (lf 12282159239) (lf 12282159239)) (node (lf 106115691421857) (lf 9372081002112122585152) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990851) (lf 1062937482922655764) (lf 1990851) (lf 1990851)) (lf 3252619)) (node (node (lf 125355601207458) (lf 1135017065582231576) (lf 125355601207458) (lf 125355601207458)) (node (lf 8560262142083443753096) (lf 122609506680892) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 8781415881189735350308) (lf 15772246187) (lf 15772246187)) (lf 3547567)) (node (node (lf 1958079) (lf 138549740404776) (lf 1958079) (lf 1958079)) (node (lf 1990867) (lf 140751448113160) (lf 1990867) (lf 1990867)) (node (lf 16175177937) (lf 7010609525898806263864) (lf 16175177937) (lf 16175177937)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 107214866432024) (lf 1106053) (lf 1106053)) (node (lf 837769598262853778) (lf 113261912113206) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 974919) (lf 104464342564876) (lf 974919) (lf 974919)) (node (lf 16980549861) (lf 1062963873886076988) (lf 16980549861) (lf 16980549861))) (node (node (lf 106507) (lf 16913031292) (lf 106507) (lf 106507)) (node (lf 16980091067) (lf 8855364996966898057270) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 17181573132) (lf 14832804045) (lf 14832804045)) (lf 141304224653501)) (node (node (lf 12550627467) (lf 927828389891653656) (lf 12550627467) (lf 12550627467)) (node (lf 46734412161093) (lf 114358336872456) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 801734202898137130) (lf 15906676933) (lf 15906676933)) (lf 3277077)) (node (node (lf 57728185999399) (lf 105563719991326) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323595) (lf 738678308946083848) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399416012) (lf 140751448342564) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 837759151492251678) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957927) (lf 112163071557696) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 1044925280483049484) (lf 6510288981) (lf 6510288981)) (node (lf 17114783975) (lf 1062963874422947908) (lf 17114783975) (lf 17114783975))) (node (node (lf 149534520999944) (lf 878307492936286266) (lf 149534520999944) (lf 149534520999944)) (node (lf 106115691405471) (lf 7600977394952135344186) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348696) (lf 936838891976294414) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204578824383)) (node (node (lf 10551960982613777399830) (lf 13825064984) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 950352989795991572) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 140749837697080) (lf 62129454227529) (lf 62129454227529)) (lf 3326245)) (node (node (lf 12416524425) (lf 8855274911780210950174) (lf 12416524425) (lf 12416524425)) (node (lf 12322920488879339913230) (lf 1153012773199069192) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 8707664936990316838954) (lf 16175194343) (lf 16175194343)) (lf 3162467))) (node (node (node (lf 2617319431) (lf 878304193193394216) (lf 2617319431) (lf 2617319431)) (node (lf 1405158271937331240) (lf 123158993305676) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1007699) (lf 1044928579017981964) (lf 1007699) (lf 1007699)) (lf 1108019664322756792)) (node (node (lf 1243039678253408260) (lf 1144021520621748288) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 140200551833759) (lf 9371846814931498893376) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 1153024868229808142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050817)) (node (node (lf 123158188531870) (lf 1080966172666970136) (lf 123158188531870) (lf 123158188531870)) (node (lf 12101532535098123517960) (lf 1004406082405629994) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925227) (lf 1071986464424575084) (lf 1925227) (lf 1925227)) (lf 3359031)) (node (node (lf 7315365925) (lf 9371864810638310735902) (lf 7315365925) (lf 7315365925)) (node (lf 123709085556937) (lf 8781496930589865377800) (lf 123709085556937) (lf 123709085556937)) (node (lf 202317723697256) (lf 936856486041649194) (lf 202317723697256) (lf 202317723697256)) (lf 3457393))) (node (node (node (lf 40134926082057) (lf 12886237248) (lf 40134926082057) (lf 40134926082057)) (node (lf 138001394393259) (lf 138554572243056) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728667) (lf 1062952873400696844) (lf 1728667) (lf 1728667)) (lf 16846250171)) (node (node (lf 10330573011789929414664) (lf 1080980471888609364) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559225) (lf 9371873840927309676616) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 7010528441314304147476) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 1368103) (lf 1144026463994478616) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 140750105600060) (lf 13893214411) (lf 13893214411)) (node (lf 7584194667) (lf 936849888569131044) (lf 7584194667) (lf 7584194667)) (lf 3293509)) (node (node (lf 12819193999) (lf 7600896320263237877800) (lf 12819193999) (lf 12819193999)) (node (lf 102762974726248130400632900) (lf 87970459795468) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014928) (lf 936853188446240824) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 113260637044760) (lf 1597573) (lf 1597573)) (node (lf 8929061901273685835922) (lf 138550679928886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777875) (lf 129753110380556) (lf 1777875) (lf 1777875)) (node (lf 1135041812513980628) (lf 8781695117560772362300) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080497675) (lf 878304194132918326) (lf 2080497675) (lf 2080497675)) (node (lf 35738356244535) (lf 9372080996614564446262) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 140753058463756) (lf 1810637) (lf 1810637)) (lf 9445872513900345131196)) (node (node (lf 12684894357) (lf 837761893560287256) (lf 12684894357) (lf 12684894357)) (node (lf 117111747322053) (lf 122606552645644) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 882798996190953514) (lf 15369543845) (lf 15369543845)) (lf 3522841)) (node (node (lf 57727112224777) (lf 116558836432926) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629957) (lf 882793497022201864) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574827) (lf 7010528451209908797478) (lf 69826572574827) (lf 69826572574827)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 900809546275553310) (lf 4630618117) (lf 4630618117)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 765703198936973324) (lf 6510288921) (lf 6510288921)) (node (lf 16577896633) (lf 140753327751276) (lf 16577896633) (lf 16577896633))) (node (node (lf 1204243) (lf 1008913531397734458) (lf 1204243) (lf 1204243)) (node (lf 140200686117047) (lf 8855364999165921312826) (lf 140200686117047) (lf 140200686117047)) (node (lf 141302345441489) (lf 7010510423617259749390) (lf 141302345441489) (lf 141302345441489)) (lf 9445881518900173848766)) (node (node (lf 88521357615247) (lf 16912449560) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503794375) (lf 130856850292846) (lf 15503794375) (lf 15503794375)) (node (lf 108807456308923179341512744) (lf 1044938478381236284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260711)) (node (node (lf 3959775243) (lf 7527136360068471586846) (lf 3959775243) (lf 3959775243)) (node (lf 131405532717199) (lf 1153014972222357512) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 8707691958588081111082) (lf 140203773485263) (lf 140203773485263)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 1008913530189774888) (lf 11208302727) (lf 11208302727)) (node (lf 12953526441) (lf 116562057658446) (lf 12953526441) (lf 12953526441)) (node (lf 1007643) (lf 846774590507466764) (lf 1007643) (lf 1007643)) (lf 8523849851)) (node (node (lf 1237015) (lf 1080973869248479299) (lf 1237015) (lf 1237015)) (node (lf 35738356260921) (lf 7822347334334842257472) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876163) (lf 936856484162600974) (lf 1876163) (lf 1876163)) (lf 17248952513)) (node (node (lf 417827) (lf 918839882200645656) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 1044951123436044330) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 936839992964333604) (lf 16040960235) (lf 16040960235)) (lf 3178813)) (node (node (lf 1400999) (lf 102265856147496) (lf 1400999) (lf 1400999)) (node (lf 1008921229322191048) (lf 8560145008904202862600) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175194349) (lf 8781713122063677227050) (lf 16175194349) (lf 16175194349)) (lf 3195253))) (node (node (node (lf 92368171745412) (lf 13423370312) (lf 92368171745412) (lf 92368171745412)) (node (lf 9224227824150620029082) (lf 7379535399074901999670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956932425629850) (lf 882809985133166604) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088513050675347548)) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 141300197728417) (lf 9298167931624653324364) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047258149) (lf 1153051256911921172) (lf 7047258149) (lf 7047258149)) (lf 3211529)) (node (node (lf 88859811120682653817520134) (lf 1144027563506122776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 87970057125896) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 936852087592419364) (lf 8389533805) (lf 8389533805)) (lf 3424585)) (node (node (lf 1581225) (lf 9298023796645367906344) (lf 1581225) (lf 1581225)) (node (lf 134704470204565) (lf 114358738862092) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 1153051259327840312) (lf 16443662515) (lf 16443662515)) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 131954482479128) (lf 1204363) (lf 1204363)) (node (lf 34638441930791) (lf 112162668904506) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728711) (lf 747687700647411724) (lf 1728711) (lf 1728711)) (node (lf 8523800631) (lf 1153051259596275772) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671480971) (lf 918841538581725238) (lf 10671480971) (lf 10671480971)) (node (lf 69823350956087) (lf 8855301948771138011194) (lf 69823350956087) (lf 69823350956087)) (node (lf 1040479) (lf 140753863868428) (lf 1040479) (lf 1040479)) (lf 9445872510601273245884)) (node (node (lf 103364831690900) (lf 954855485616750616) (lf 103364831690900) (lf 103364831690900)) (node (lf 117111478853765) (lf 116011227922444) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 1098971778305130538) (lf 7449927719) (lf 7449927719)) (lf 3473695)) (node (node (lf 11342766217) (lf 139648580960286) (lf 11342766217) (lf 11342766217)) (node (lf 1062970472298815690) (lf 140748226887688) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438291535) (lf 936852087726637094) (lf 69826438291535) (lf 69826438291535)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 1008913529518686238) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651826838) (lf 113263120072776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777877) (lf 1044926379994693644) (lf 1777877) (lf 1777877)) (node (lf 16443580601) (lf 1153055660864077932) (lf 16443580601) (lf 16443580601))) (node (node (lf 12013723795) (lf 1144021520219095098) (lf 12013723795) (lf 12013723795)) (node (lf 12819325111) (lf 9298167921729048674362) (lf 12819325111) (lf 12819325111)) (node (lf 9445746397716005191888) (lf 7010591488410552565774) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 141304359002337)) (node (node (lf 8191075032088930599054) (lf 918834384642424856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 950362886474530852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 1071961175657136190) (lf 15638257833) (lf 15638257833)) (lf 3195179)) (node (node (lf 1053944578863022218) (lf 9371810767442782191646) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125265038) (lf 6936804508817045258248) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 8560136020396645777450) (lf 16040911055) (lf 16040911055)) (lf 3162479))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638710399019) (lf 139651802185806) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810635) (lf 114361557778444) (lf 1810635) (lf 1810635)) (lf 17114833147)) (node (node (lf 10671546515) (lf 954875284275494988) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028284) (lf 9371873836529263165504) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 140751448162318) (lf 1892547) (lf 1892547)) (lf 3187075)) (node (node (lf 1466531) (lf 1144019866924613656) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 140751649718314) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 7010528450110397169700) (lf 16846282987) (lf 16846282987)) (lf 3440961)) (node (node (lf 1564839) (lf 113260972589096) (lf 1564839) (lf 1564839)) (node (lf 1080987069898653896) (lf 1044949471886901256) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194321) (lf 1153024870645727282) (lf 16175194321) (lf 16175194321)) (lf 3449251))) (node (node (node (lf 2885787659) (lf 13826023502) (lf 2885787659) (lf 2885787659)) (node (lf 1548349) (lf 8855274924974350483510) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1098982770468175884) (lf 8389402717) (lf 8389402717)) (lf 14020088509751603462204)) (node (node (lf 1302683) (lf 1144052852273938499) (lf 1302683) (lf 1302683)) (node (lf 9445602264933595545760) (lf 9372081013107238862932) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564549) (lf 855774099891798052) (lf 7852564549) (lf 7852564549)) (lf 3375377)) (node (node (lf 12282290311) (lf 1135039055815114776) (lf 12282290311) (lf 12282290311)) (node (lf 42336231399437) (lf 1062924286097981448) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 9002857874867945439268) (lf 139104396091627) (lf 139104396091627)) (lf 3457357)) (node (node (lf 1466419) (lf 8265042157312772997160) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 846758097832804364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415253) (lf 8707718990081450033212) (lf 68727329415253) (lf 68727329415253)) (lf 107214597963811))))) (node (node (node (node (node (lf 155655) (lf 1597464) (lf 155655) (lf 155655)) (node (lf 11289920815357025861650) (lf 105565330604086) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 974931) (lf 93469226123276) (lf 974931) (lf 974931)) (node (lf 16980549875) (lf 8781532987974186729532) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476885643) (lf 16107462768) (lf 11476885643) (lf 11476885643)) (node (lf 1423205656265465914) (lf 9298059833138968330294) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101305037) (lf 129756331606028) (lf 15101305037) (lf 15101305037)) (lf 139105067180221)) (node (node (lf 10671579275) (lf 864777994168942616) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 1004406080123928584) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 765703206855852070) (lf 15638241477) (lf 15638241477)) (lf 3522833)) (node (node (lf 22542605918217) (lf 7379454321087469649950) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601153036) (lf 1152999579059339272) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167116) (lf 936856485638996004) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440975))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93696104730989123407855654) (lf 138550948364346) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1630359) (lf 855774093314916364) (lf 1630359) (lf 1630359)) (node (lf 2023607) (lf 1153049060707205182) (lf 2023607) (lf 2023607))) (node (node (lf 13892837519) (lf 1135014320695902262) (lf 13892837519) (lf 13892837519)) (node (lf 69823216672799) (lf 8855337977568157040698) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 6272631653468280750094) (lf 1826975) (lf 1826975)) (lf 14093884494345342271550)) (node (node (lf 120958896832660) (lf 12885426200) (lf 120958896832660) (lf 120958896832660)) (node (lf 8412634141899923931268) (lf 950352989393338382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 140749435043890) (lf 15503777959) (lf 15503777959)) (lf 3227941)) (node (node (lf 15637749925) (lf 9371765731446508404766) (lf 15637749925) (lf 15637749925)) (node (lf 12322920488879339946054) (lf 1153011673687425032) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194347) (lf 1153051258119880742) (lf 16175194347) (lf 16175194347)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 1144021518340046878) (lf 13221798021) (lf 13221798021)) (node (lf 31339772715033) (lf 139651399532616) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007709) (lf 846770192460890124) (lf 1007709) (lf 1007709)) (lf 1153056760913527000)) (node (node (lf 46730922074117) (lf 1080971125838446656) (lf 46730922074117) (lf 46730922074117)) (node (lf 140200551866527) (lf 7527172407557188288576) (lf 140200551866527) (lf 140200551866527)) (node (lf 876647) (lf 8560136005003482988558) (lf 876647) (lf 876647)) (lf 141304358904033)) (node (node (lf 12953329823) (lf 918836583665713176) (lf 12953329823) (lf 12953329823)) (node (lf 12101532535098123534404) (lf 950357389318963242) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16175145129) (lf 129756332032108) (lf 16175145129) (lf 16175145129)) (lf 3195187)) (node (node (lf 7315365931) (lf 9298059819944828796958) (lf 7315365931) (lf 7315365931)) (node (lf 123709085573321) (lf 936852085713371144) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792662171752) (lf 8560145027595900534826) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375473))) (node (node (node (lf 2751668233) (lf 12482797626) (lf 2751668233) (lf 2751668233)) (node (lf 103916399648939) (lf 131956428636256) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826971) (lf 882808885621522444) (lf 1826971) (lf 1826971)) (lf 17114816747)) (node (node (lf 819742003734659206) (lf 1135020366734786638) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575585) (lf 8855355999663247949896) (lf 12953575585) (lf 12953575585)) (node (lf 1990819) (lf 6272631656766815633428) (lf 1990819) (lf 1990819)) (lf 3285391)) (node (node (lf 1026913085091496068) (lf 1144024264971190296) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 1062972120223285308) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1153014974101405732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178821)) (node (node (lf 1958031) (lf 139649252048936) (lf 1958031) (lf 1958031)) (node (lf 1728659) (lf 1153049057083326472) (lf 1728659) (lf 1728659)) (node (lf 17248952553) (lf 7231970454783723536440) (lf 17248952553) (lf 17248952553)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 107215269134360) (lf 1138821) (lf 1138821)) (node (lf 1089973376620322978) (lf 116560447045686) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 581655) (lf 107762877497356) (lf 581655) (lf 581655)) (node (lf 16980549845) (lf 1071971073140834364) (lf 16980549845) (lf 16980549845))) (node (node (lf 106501) (lf 17046986878) (lf 106501) (lf 106501)) (node (lf 16980123837) (lf 9298086854736732602422) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 1062977062656868364) (lf 16980353237) (lf 16980353237)) (lf 139104664527037)) (node (node (lf 10805797013) (lf 1134993975837704216) (lf 10805797013) (lf 10805797013)) (node (lf 97926681079912863791333380) (lf 122609506254856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 828755800662409258) (lf 15906676901) (lf 15906676901)) (lf 3293461)) (node (node (lf 57727112241161) (lf 109961766567966) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 765699906710355976) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 8781713118765142343716) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473749))) (node (node (node (lf 2483101701) (lf 878304192522305566) (lf 2483101701) (lf 2483101701)) (node (lf 101717107957911) (lf 113262583201856) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385289) (lf 1062939679260966924) (lf 5973385289) (lf 5973385289)) (node (lf 17114783927) (lf 140751448604740) (lf 17114783927) (lf 17114783927))) (node (node (lf 18253725708) (lf 900827140340645946) (lf 18253725708) (lf 18253725708)) (node (lf 140200686117051) (lf 8855355991966666555450) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348696) (lf 8707601871202370748430) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099734106334)) (node (node (lf 10551960982613777399822) (lf 14227767320) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 116009886548010) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 855787294031331388) (lf 62129453998121) (lf 62129453998121)) (lf 3162407)) (node (node (lf 15637881001) (lf 9297996769550045495326) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644899552838074382) (lf 6936741458422261956616) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735759) (lf 1153019372550635562) (lf 140203907735759) (lf 140203907735759)) (lf 3195235))) (node (node (node (lf 2617368583) (lf 900827139132686376) (lf 2617368583) (lf 2617368583)) (node (lf 1405154423445192728) (lf 131955086458956) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 679963) (lf 1062942977795899404) (lf 679963) (lf 679963)) (lf 1153056760108089528)) (node (node (lf 14295408787) (lf 954873085252239432) (lf 14295408787) (lf 14295408787)) (node (lf 17114325151) (lf 8265060184905422045248) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 936853185627668494) (lf 1892581) (lf 1892581)) (lf 141304224686305)) (node (node (lf 303139) (lf 1135009369000722456) (lf 303139) (lf 303139)) (node (lf 114912455614601) (lf 950363986388828202) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 140753327358060) (lf 7449976939) (lf 7449976939)) (lf 3424567)) (node (node (lf 7315169293) (lf 9371900839435329765406) (lf 7315169293) (lf 7315169293)) (node (lf 132505178579145) (lf 9002857859474782650376) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 1044949474168602666) (lf 132507192107241) (lf 132507192107241)) (lf 3482023))) (node (node (node (lf 79791760605869319544422404) (lf 12885450816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 138001260109995) (lf 139654083887216) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 1071960072789655564) (lf 2056395) (lf 2056395)) (lf 9372081034555501134010)) (node (node (lf 10330573028832560988180) (lf 1135023667417153620) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115557171361) (lf 9372081006510169096264) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315726437) (lf 7231970434992514236436) (lf 7315726437) (lf 7315726437)) (lf 3449251)) (node (node (lf 10846928731713944436742) (lf 954876376337989656) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15772262603) (lf 140752455172156) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930661) (lf 8707691955289546227748) (lf 68727060930661) (lf 68727060930661)) (lf 3342661)) (node (node (lf 16040419471) (lf 7822257249148155150376) (lf 16040419471) (lf 16040419471)) (node (lf 102762089264516544363790356) (lf 738668406630367244) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 1062963873617641528) (lf 1990771) (lf 1990771)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 116561319460888) (lf 1138823) (lf 1138823)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 130852622024716) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 9003056046445689634876) (lf 2023543) (lf 2023543))) (node (node (lf 2080497671) (lf 864791194952532022) (lf 2080497671) (lf 2080497671)) (node (lf 35738356244511) (lf 7527136375461634375738) (lf 35738356244511) (lf 35738356244511)) (node (lf 2072797) (lf 1071986461069115404) (lf 2072797) (lf 2072797)) (lf 9445872513900345000124)) (node (node (lf 14832378005) (lf 864783491727163416) (lf 14832378005) (lf 14832378005)) (node (lf 125907840344261) (lf 116009885581324) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 114360619106346) (lf 1892455) (lf 1892455)) (lf 3359007)) (node (node (lf 57728185999369) (lf 123155906297886) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132676) (lf 114359947821064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574823) (lf 6936804525309719674918) (lf 69826572574823) (lf 69826572574823)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 900827138461597726) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925158) (lf 138551351017536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 846767993437601804) (lf 5973286937) (lf 5973286937)) (node (lf 16577798329) (lf 140753461969006) (lf 16577798329) (lf 16577798329))) (node (node (lf 3422724115) (lf 1080971125435793466) (lf 3422724115) (lf 3422724115)) (node (lf 12953575583) (lf 9298086856935755857978) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 6936741461720796839950) (lf 123709622460577) (lf 123709622460577)) (lf 9408965512754617893054)) (node (node (lf 88521357582479) (lf 17046683672) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512007) (lf 17181597856) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 1062952876890751036) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309863)) (node (node (lf 10994736881380117200906) (lf 7600923336363444011038) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297862) (lf 6936777487219280986120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718443) (lf 7010609518202224869418) (lf 17114718443) (lf 17114718443)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 1135014319756378152) (lf 13355786375) (lf 13355786375)) (node (lf 105565532897448) (lf 123159127523406) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608356753915930) (lf 855781789896425484) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389615731)) (node (node (lf 2080579607) (lf 1080973874818842696) (lf 2080579607) (lf 2080579607)) (node (lf 1441187619047702584) (lf 8265069192104676802624) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1044949472289554446) (lf 1876131) (lf 1876131)) (lf 17248821441)) (node (node (lf 1351843) (lf 927847081589604376) (lf 1351843) (lf 1351843)) (node (lf 119311039013001) (lf 1062965521945559082) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846266603) (lf 6567806592340562624548) (lf 16846266603) (lf 16846266603)) (lf 3350935)) (node (node (lf 1564843) (lf 105564391079976) (lf 1564843) (lf 1564843)) (node (lf 1080978823360118984) (lf 1153025967338799112) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192074449) (lf 1153051258388316202) (lf 132507192074449) (lf 132507192074449)) (lf 3277173))) (node (node (node (lf 109960357789828) (lf 13691543628) (lf 109960357789828) (lf 109960357789828)) (node (lf 9224227824150619963546) (lf 7527109351664846848054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 114361960480780) (lf 1810525) (lf 1810525)) (lf 14020088513050675347516)) (node (node (lf 2080595987) (lf 1144037463741677664) (lf 2080595987) (lf 2080595987)) (node (lf 12953526433) (lf 9372026965513663807564) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 747687708834709540) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 10847144912192639614982) (lf 1080980466318344216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634004080183119200394) (lf 846751500762972168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194637) (lf 8560136017098110894116) (lf 7584194637) (lf 7584194637)) (lf 3244363)) (node (node (lf 1974441) (lf 7527172394363048755240) (lf 1974441) (lf 1974441)) (node (lf 9003002018649834406084) (lf 1062927584632881164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 1153052358839484472) (lf 16846315699) (lf 16846315699)) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 138549404860440) (lf 1335435) (lf 1335435)) (node (lf 31339772698647) (lf 113262180548666) (lf 31339772698647) (lf 31339772698647)) (node (lf 2023635) (lf 765702099425329164) (lf 2023635) (lf 2023635)) (node (lf 7986798647) (lf 1153052359107919932) (lf 7986798647) (lf 7986798647))) (node (node (lf 113810124955787) (lf 954870335600754742) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823350956063) (lf 9298023806540972556346) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 738678309348737038) (lf 778271) (lf 778271)) (lf 2089087)) (node (node (lf 120957017735316) (lf 1008898681950502936) (lf 120957017735316) (lf 120957017735316)) (node (lf 125908377247941) (lf 129757338238988) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 140748898172970) (lf 16040927463) (lf 16040927463)) (lf 3490079)) (node (node (lf 15637749927) (lf 6863008537417445982238) (lf 15637749927) (lf 15637749927)) (node (lf 1062970472097464516) (lf 6936714436824497684488) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584177088541573222) (lf 8560136018197622521894) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 1080953531370700830) (lf 11074084997) (lf 11074084997)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 1062940778772611084) (lf 15101272265) (lf 15101272265)) (lf 16443449529)) (node (node (lf 12013756563) (lf 900827140743299136) (lf 12013756563) (lf 12013756563)) (node (lf 105015911309471) (lf 9371954898024021098554) (lf 105015911309471) (lf 105015911309471)) (node (lf 8302034753247350751392) (lf 936849887092736014) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 141304359002305)) (node (node (lf 8191210140627843104918) (lf 1080963973643681816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 1004406082002976804) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 140750240350270) (lf 16175145189) (lf 16175145189)) (lf 3244331)) (node (node (lf 4093992997) (lf 7527172388865490616350) (lf 4093992997) (lf 4093992997)) (node (lf 8781650092016033906830) (lf 936849886690082824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 8707709972986590625834) (lf 17114718415) (lf 17114718415)) (lf 3211631))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (node (lf 33539064487979) (lf 123159530176596) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056413) (lf 1044936275599491084) (lf 2056413) (lf 2056413)) (lf 16980599027)) (node (node (lf 12282159251) (lf 1008918479804039244) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028280) (lf 9298167925027583557696) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 1153051256509267982) (lf 1990891) (lf 1990891)) (lf 3195139)) (node (node (lf 1351717) (lf 927851479636181016) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 140752455024682) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 936842191987621924) (lf 16040943819) (lf 16040943819)) (lf 3473729)) (node (node (lf 1368207) (lf 116559507521576) (lf 1368207) (lf 1368207)) (node (lf 696403) (lf 1062963870396416008) (lf 696403) (lf 696403)) (node (lf 16175177961) (lf 8707718984583891894322) (lf 16175177961) (lf 16175177961)) (lf 3187075))) (node (node (node (lf 2885804043) (lf 14228414548) (lf 2885804043) (lf 2885804043)) (node (lf 4362575931) (lf 9297996782744185028662) (lf 4362575931) (lf 4362575931)) (node (lf 6241820749) (lf 140750239547404) (lf 6241820749) (lf 6241820749)) (lf 141304224768245)) (node (node (lf 1269907) (lf 1144052856904466556) (lf 1269907) (lf 1269907)) (node (lf 1597507) (lf 9298240000213807661152) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 114360216453156) (lf 7852564517) (lf 7852564517)) (lf 3408145)) (node (node (lf 127005875298439) (lf 1144046255204073496) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551661581) (lf 140746615259144) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1153024869706203172) (lf 139104127639757) (lf 139104127639757)) (lf 3490125)) (node (node (lf 63225878437907) (lf 9298059825442386935848) (lf 63225878437907) (lf 63225878437907)) (node (lf 729159) (lf 855765297221763084) (lf 729159) (lf 729159)) (node (lf 1675407238955417700) (lf 1153025970828460092) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 89620801110040))))))
set_option maxRecDepth 524288 in
private def p28509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13f41f583128de3055c71f46e9872a0e3c23a469d8fbe1d12301c6f10e29032e30180cb0dd21f6234ac69508be1a720b4c15702d10cae182832a8e17016c21546ef8f861f5a373c76b0dce1f5c30046ed8a2605960ab81648dcb055c74946e181763a7a302c7df0e5d17c65ee863917c917462e88be48b231b9439943a1899a1bb43d943438b0e0a1e2ab817f8ab211d208dc11b08e905ae275802702fe13ac013863101ca08f2008c1570a2617d40b580110421098e39882018fc21cf20b1c2010332059c5ec815702ca3a740b1421f83aa2eca100c3a117163a6c5df81571756054410f8be30a26098c5e9821d050e2f1c0b2816b0306069c0078011008e2f745bd851b068605c439886e10e7a1d1c2c88bb304023a545dc4201816e08022c8c07d036e15342a9855117c22f7c2ea85618d1e16221a1cbd916f6096474f8bb904c22ecc0de855b0ac207dc5ef839b17c20dfc2e28a4e850f098c5e9821f17c6144c0ab828704b2096c7488bb8850f2eac1318bd304422ecc74d8bbf05aa087410f8be30a2605445bd81db03b22f845c2851d009e05dc39786dd0eaa0a1c0e8867117be0ba65f2855b0bc61622131c26305d10d060ab816a85d32f7c5bd81c91d55098e10f8be30a262eac0a883a117163a6c5df815705d22f1c34782e302ca0a440c181a704b2098c5ee8bb90a3602dc10d82010e8e1b84398817085d3075c5d98221838a2dea10fcbab1d362efc7528bb90e16085c10e8bd304422f1c10f8bdd034e3a9c2ef8be505d207ea10fcea51772085c74d8bbf043a2f4c1108bc702a2146c0c6821f0ce219cc5ef8be50a1e178c2c4854d0ab62ecc0f18b8500fe3a3439886e10e7a0a0c0db421f9d362efc0c6851b09e20e845c587d50a6e0cfc75686050fa61b74397821e8443055c2c8421f9d362efc27883a11716063428d87d50a6e0cfc75686050fae1b9c3b585330442087c10e85fb161a2c247578eb117b20c0401c834306820c4c20987950dde1e1c3fa85f10aee2f7a758c305008e145419345f18f7a1eb42e1851b09e20544586850f0b1615342aa855b099a2f845d985f11d1a1a8c2d1836907513abe1d08b8b06f23abc5ec830100720c4a757c3a116160c1402385151d620ca2756c3e907d62f64738c305008e145419447d589e20e845c581570f6e1b843ea860507d62f640238e709d57075c5d9470b975605441d08b8b1d5a060c0d38bdd09e2146c38583e907d62f6418280470a2a0ca419f85371d561ed2385cbab1d5a069c5ee851b09e2060c2fd83a117162c2c7578bd9060a011c28a870b0a6e0cfc19483271d63123421e83fa8e1705443da87b70dba1b84397870b06ca00047584eaf9d5a069c5ee851b09e2060c0a883a1171600e475785c30a661ed43db86dd0dc21cbc38583651d63001c0654eaf87422e2c01c8ead034e2f7428d818302a23aac18084f10ece1ed43e983130a6618141bc85730ce23ac2756c3a117163a6c5df816717b20c0427e803907d63aa45ee851b031a3ab430286711d5e1cbc36e87670f6a0c4c29983790b8615cc758c58d17bd3abe5df818d0a361c3e0a881708dd31ba43874ead831a146c0a887d31d571b7439781709d53055c28481649d4f2dec0e88bde8e771f7c39d4ea582a20e845c58e9b177e02dc2f9821b040a1d1436e87d31d4a059c5ec84fd07d61802752ce9b177e086c0a885f307422e2c05b82050e8e1b843988183034e2f7428d81708743055c02183a117be143c0b54e8f8e621f843a343a196f615a40218e9b02ae07245d9816b02c6134c28485150a2606640e88bd907362f1c1bf8e8f177e2eac5dc821b1416189c11d841b0c990e6e1d0845d07353a8e73781249d4312441fd4e9f8bea084a74dc1a302ae059c5ec8e9b02ca3a760218b8b16f600a4008830102ae134c27685090a1e144c5ee8bdf17c60dfc1f583130ece1b7439787ad1d3a07245d94e9d83b607640ea8be1170a2eac2a78519009e054426681770be6085c1088bb89d37068c74cc15702c5059e0ab80470a2a059a74bc565011206f274ac5f504ce084a749c5131d2317d4109801102d53a3e13380bb04251646131820d041e0044269816a8b1b163426885909d1b054c02781729d171bf4744c7f10e2d3a1e209871b0fba1e52742c15d01fe040c1094e83809a146c0b94e81811211d225cc4a1097212dc357846f076d39fe25083e1087210aa73ec4a108821b4c2604e7b89420f0c1b683b8827b03f409e4e5f8946397a6a8c151029e054c6a84e798abe170273bc66d0cd613aa73ace51028a041e083802686cb146c0ba435f86ca105c1af4e7382ae39c628a816a8abf157c2ae847486e70dcc23a855d077d39be07f8101004d39b63d0878d8fce1e32735c107011539a63f387a09ccf0da41c14e6586ea0efa205c41108161a8a731c4a306660db41e083b89cc312841e38e5f86660ef272ec6690d65396e25083cd090e12f272cc6630d35395e1b683969cab129431786690d6e07bc13b4e5381e21c5c3f8871084e71a8c38f87a90ff109ae1358087037909c6139847304e1394606e81050289393e2bf858509d53936084813e9c9712642168479095d392607e813e9c8f036c0964e45893210d42594e4388f6390624c84ab886a12aa71fc04302d530a605d821097472e8c019802f16f12e8e614802b1745) (ReplayFast.packedGroup 6 0x103c0764ef580d203b275ac57d0cc21a4a256c43309590fee24783fa8f4f1d643b087f10f521c5c3d38eb502593bce25580d70f5604b4390c7650e411d3e3ee874e9de303bc777c7a31ddb1f743894eeb8c4a18842754ee989163b52773c4970cc60a3434b47e58fce1f9433d4ee58cc61a5a771c7f10212198c3a68229058607f413a4ee18eb21d843f887a90e2e1e9c0968449095d3b7e3f8874d04513b7614e874b8e962c2a103c2070fdd393625382c31c993b6e25282bb027e11cc3584be197c21c5a5d5c6670cca13aa38fc71f17560b7276cc4a50cd20b1c35b4ed787c212341fd4ed587c20fea769c49502493b4618a83f69d9f036c3974ecd8eb20b72765c5030b113b261f083f69d8f1ea43d34ec5892e1a4a2e7c5550b9e0012761c0bb04193b0606b872e80f7129416785b10d6901e603c800d00f53afe25282cf0d613ae624486968a4b14fc2924eb5880612ba756c52b0482193a755c6090c223a9e2db85bb09d53a5603483489d2316c43574be38d82188c25286070c1a19745f14e8f8cb20a0433c4e69892e1a625f1c6af0b4a16a427545f1893a17c25f0c7f10f3d0ace25382b301c604fa2f8c4af0f3e1fc438b87ef0be118de24e863697bb392c16d8bb98f4e2eae3d48760974b110c2a2864e8e4f12842208726970b1e7c587c7f10fdd2c3624985830d312c2e24e861d053a1a8a584c49d0c3a0a9c35147b1837613aa3b9c2bf01c63932393c14b0e4d1d56351874b8fde1d263f8875905b518de23e82030c6e1f9420087e70f4212ba1b2c4a106c91d1e19983628e83149c33c47338fce1f92397c49f052e03ec096472789161b5c260465180d22dd2322c7e70ee518de24e865504061a8c3f287e70fe517c609684110d45158616286b08a9b19a431184a50d8a0abc358436588820d92293ce690fc9149631184a50a7213ac33385a50d5d145e04c80b08997181c30684ea898f1ea438f436589121b2c26042e985b6088638b82078fe21d62101c6550cf105c621e864a82c310ec24883f8829f123418a83f8817f149c292842a80b719a402cc62f0d61002626f84e3017e084a002c5030b15000e7568bd3043e2ee40b18ba5029e05c45f184ff0be6001412c82611766056c0ec81d503b62e145d58be1009e088c28e81770e5e1cc43ef87e10e461d1c102800302c2061474a8bbe800b087c5dc817117c617cc0b18ba509fe3ab45e9814f16162c3c1108bb3000a2eac0ac81e103be0d945f08b8500fe06dc39f87db0e921ec41018207042e08640048bbf099a145c28c8eab17ba016c02c86370c8900161108bb3043e2ee40b88be30be6058c5d28ead17a6053c11182030e961f0c39a874105d22e140f38be10aa6147400242e980fe013c75a81b68443087c5dc817117c617cc0b18ba51d5a2f4c0a781d903aa076c5c28bab17c2088c027851d04063a3c0bb417182c62e94110817109ea17c2110c54d098e2f840ed82e917662f7c28585d5044215845e344c7843e2ee47568bd30a9a153c5ef850b098e096412d8bc70d1e16240fc8ea6898f058c5d2814f06ca2eac263821f17723ab45e982230aa62ecc0ec8b85009e05dc39887e10e8e132c101436583aa07843aa8bb282e33ab45e9821f177205c41b2822304322eac5df81e117c2146458643659d5a2f4c10f8bb902c62e940a7836517c2076c0f081e717662eac5c282610a36013c03f8bdd036e1cfc3ed873302de0614328436589923ab45e9821f1772058c5d2814f0a3a2eac0ea81df17662e14130807f036e1cfc3ed874904050ba60b18ba503b6070c5d9417182e22f7c0b18ba5039e2dea0b8cead17a6087c5dc8163174a053c584850b1d222f741b28bc70d1e0ba45d9826102e22eac0ef8b8500fe06dc39f87db0e4e2f9475c81930c762efa75cc163174a3a960a7816082e33ab45e9821f17723a445ee8b0902c62e940a7822303123a940b843659d5a2f4c10f8bb902c62e940a781bf176607640ea8b851756013c111818906ca3a9675781609d23058c5d28ea51d222f1a752c5df0a16058c5d2868f0b12156c752400582ee00140db4ead82c62e940eb8ea49d4f1a3c1484e93843a147475c47d9810e11d210fcead043e3a4c5e3421f843e2f7c5f282f30d1a0a4239ec14f0ea21d4c3ef87c30e5e1ca40b8816f098a00040b0421f8e7a058c5d28ea7177e06145d58163174a070c10f473d82c62e9427d8ea7177e053c0e18bb30e7a1cbc3ef87230fb20582370c15d0dc112e620b841909713af63138ebb888615243264eb9829e06140b8473d82c62e940ea81d717562f4c0c2873c9d6f125c34b4eb5898e05da759c15d0bea08423b6c79d0ed93abe30287229d4f3a9c756c163174a3a4c5e382671d493aae0cd81809d4f058c5d2815d1d2a3a965d981c116f53a7650c8e9b854a263274ac163174a2c2c5878e971d262f1c1768291092e2dec0e78bdf0ab61a1c13584749d27058c5d28e9183962dea71fc337004d2f6618083eb06211916322842a97170a5c14a8988961b18f45ee4b0982c62e943ecc03316f51f5e21d842a8ca318f45df46498c921064328410d8aaa1622085c10d0216009a3eac2ab04e11b7639786dd0ea209323d9c4930d2d1d562a98be08db71b6c00546df8dbe002a3a2c50f0b111cf60a8821d02e205bc28e804f17c207bc5c247158602)) (q (ReplayFast.packedGroup 6 0xd827d6c36d076d3eae0498fa9865e0eb27d3c441091612fa7d2c65b054209ca7d1c36907513e8622983a89f3f03740604f9d8ad21a527cdc65d0d653e660bc823c9f2b3e540784e73808e39ca7caceed1f293e5e32e86b09f2b1e8c2594f839d121e7c2594f8186d20e9a7bbc4250c993b86228867a9d0701141934e7586ce39562b4839c8fe31b6c3a847e782f208d23f0c38d08e91f7e2a4835e8fbb189c32647db86660d6a3e7c2471f011f1601e804107f11f0e072805708550c7e18f8ec88f7b121425e47bb81be009a3d7c6711eed1eb624d8f8287ef0f841fb449989323b823d3c4990f4d1ea62538e748a4b1b04292437389460dca3cec2bd1ca91e6e0c78e82825f127c097416f82a205ba259c499096508160aa820482e705440b9417782a205da0dbc153036d0c3e180830e86230c04188431386020c4a1d4c49b07510fc61ef83f087db0f7c1f644b1893212c2351c49d0d4504ce24f81328257127c0954131893e04c2352c49d0d491a8624e86a08d53127435443af89360eba1d6c49b07590e9e24d83a68757126c1d544578f52115a382c7a90e091b8e3ed86e28f2b1f843ca46df8fc21b7a3b4c7e10ed11c963f087248efb1f3c3be47038f9e1c0a209c7dd08251bae3f386ea8ef71f9c3bd47438fce1d0a3bbc7f10eed1d5e3ab87c48f331d5c3dd476f8eae1dba37dc79d0df51bde3ce86f68ea71f0c3a9470d8f861c32266c7df09991b6e3ef86da8f2f1f7c3de44cd8f5a13323cac7af0999115e3cd84568eef1e5c22b46eb8f32115a209c79508250dae3bb836a80171bac00546e38dc6002a792c65b01f63c927c9c51b02eb05440ba44ad893212b27c8c0db025b127c096422f8bea02f411782109da310ec2468ed08d4f12743534f33891e3cca761c15d1d8505861f081609e171294785471580721c5275ec2531d7904f6253813c9d3f057474f4e5d894a3972732c4a31cc90c8e182832286530c1419445f987ca17e2135c15b04d503061f380c0830305640c044c38942130a260c4a1098112fe25084be897b128425e43fd87c20ff21fcc3e107f10dde1848376864b0c141924327860a0c9a1dcc4a307710cf6183833c837b056c0de43bb89460eea1dbc4a3076d0ef625183bc877f128c1df46b7894a1ada357c4a50d5d1ace25286b284270574109421582ba0852108c15d042108360ae820c841f05741074c2982ba30a20a1c4a7028539262538e48827f129c09f4141894e0502358c4a50d611ad625286b48f9710fc3e54f23857e3c8a159c14705653cc632e8f309e430ad47904e9782b63a5a72dc43f1cb539462538e508a7f192c3248f350c4214fa7c7c0c3023d3e3607e8f8b81c60b240a2c4a702893e2621e860f0c953e1e19a842a9f0b15cc71a4f838256114c1d44f8181b212ae21a849901e23bbc2554f379ece3cdc1934f7f86da0e727bec4430d9215143234f3387c2184c7994f7b8afa18a27bcc4a3066610aa7bbc69f0caa1b6433c85450bf619322b0c4a50c4615827bac2bf1ee7038c11c47cb8942121c1e684be8eeb172c3e587748eff1ea43bf47838f061faa7b8c52b1df317ec3244e6789423be2322c32f1cce0d24322877a9edf188c3608f6d894a15863348560895f12642574f6b893e035c0964f699dda03c2103c20705bd3d9e330865f09d53d963ee87749ec73bbc0754f6184ae37aa7afc2d71e8203c27aec5811eb91c4e38987dd0eba0b6a7a1c4891e853d762be84ea9d231aec32e8e909e7b19741678f3c8fdf1fc424e87ef0d453a462528e909eb71b2432e84a50c463a427acc65b093a0a8c30e86a28be317c47abc403080209ca7aac5690d31016625382cd00b13d4e079877087df0f7c1f743f787ee3b4418d858a9ea301ac0594f1d893e3c727a7c7c70b953d362aa86289e970cbc1a547cb8fba1f2a1fdc43d07f53d2612182de9e8f1ae47a2c6230c953bce24f8ef29c8f035c0774791893e0a9c723405b894a016a3c1c7a90f211d9605987078eca1c1a079c7f10f0503ae079840301d53d0e36787489e7b129479e4f419dda1d721fdc3e107f53b461f08ed0829f0f840a74f3f8f561d8c1704f3d8d7616c435947cd8f9e1f3279dc41b0852192a79cc4931e6f160c3494f358c4a14e43234f3386360fda798c4a50d72188c35843fb8c1e0fea3a6c74d0fe23cbe3ac82de83d307a411e4f2d8d922c32795c4930d313ca61e48e5e84430a5c06b82db04421cba793c7330eb53c961528273893a09ca3aac49d0ea93c8e25380e302120512786c36d08e9182e30584ea846f126423e86551e1908d611a8429046d09ce139812c9e4318bc788c4a50d7e3c423b9c4a70ee53c7e14082da80b70b0402d4f1d825a088416f4f1b840e0b7278cc3df061a0fb2767c7f10e991e4e2db86288c5b1fc43c984128c5318a431684ea8e2f0a6c38b8ece9e2f2ee416f4ea187c23a8278ac45516111d2625083d3087e12f238bc71705021d223b1c7650ec53c4e3fb87898f9e1e22788c65d0d613c3e03480f09e1b1a8c5c284ae9e171af424484c09e0712840a48f028f6339dc3d842b381fa0aca784c3e508e91ec615e827504ee082c3d84f078a46152a782c06900053c0e07182c91c913c0604e80269dff197c34b4efd8c4e192a77dc65516113be624383d1097914fe29f8eb509d53b961458ee49def) (ReplayFast.packedGroup 6 0x30ba89ac1c91c1939a632e8e68a26744cc89a8dc9038a31ea89ac1c703a23122899cdfd1b6e0724632513184be372a6e3cdc704c2096c6de4dc79bf6097c6e3512f8e0e1eaa896c3c3097944ae639912983823712893cc07037e300a892c1cf1ab5448e1308d1ea243069474c511f8a1e059288ec4850872130288dc10904e207640a05019828e406288cc48f0b02184c34951178756445622284aea22711ec257400b80160c42888c04307f9443e021804707f144360348a46a21712447645085a10a12ba884c5750aee2942866d0cd0f41441e23e84aea20b05740ad827110c9112e38e87890e36127c04c832f0826112c1d451038206048a780c451074d049e06e81271c9203f40a080d101c23c020a7c43b029d406607e8122828709dc80c8270820f03740a1814101c2041a314c6290d69049e24880fd023d047608e8461024d1e4e32c86788d671ac43c986b2a20319d40489054a1ff1e6439650fd8212050287dc41b084e0d827c8d0991f21087e034821ea1f3187411b42298c3a08a27cfc14721f104160828f9ea1f3125c87c40dd81ba392287cc28f21ef03f409050f58dee1ee2879c369075543c63318274a1df11bc35950ed81b2035c4c44fb581c23ed276dc41908363b6a875c2bb0d6143a62b986590cf5439e0538140a1cb137c2c550afa15e04ca871c59305721ad23c7c47f061a1e3a22bc4570fd5405e1979016a1c3199c35b50df8af619ea86bd0df21ae285a86fd0df14520a844ce50df85460a9c4c550d7a1ae281286ec04321b7144c1a050d9801e007406950d7854a262286ac0450655434e03484aaa02f01a480b50d1888e12ba867c47907e143363bd8386a167141485950cb8c3a1fbe3f784aea1933bc472140ef81b203ba863ceef095d43162fa8c28a1870f2c26150c18132333285fc1032105058618e80d102c1395e2c18e56a17b0944313909e8fdf1fbc3cf50bb8926160c1cb50b9888615141ad4f4d8a163d3285bc00f00ed3bf61288efc9f3b17ec7ce400b8ede002a85ac0670161020e0418026a167140c34a50b185763cc21d0c0a7077d01861d0806100151d162ad8744a15f3fbc1d650ad88ba12f2855ce4b210b3c543cf4f11878a0eea72ecc2902491afe020832a855f421414784970d7e197434c850b094a040c1578e5d04ee3c442aa815b083e18a4854c30908e9429e2d886b4a14b16c472e50a380d602c2850c7ab0e0e02c284fc6d5174942760618124a13716bc1db509997c2392a84bc2b91e61425629585caa127117c2398124a1230ae42df86b4a11f147c5d5508d88520512845c64f0cce199428f850509d542263a9824ca10f03ec152865b0be1421635f865d092e0a3c34b5081801e4202841c66904e9420624a8ea2a0ff038c0a281f1047940ae04c902b075541f62a4864ea0f704ac83cc0f5024941de2298386a0eb06ec13b5073813204aa838c49508e9406e07d901a8f9f035c25545b980ce1f3a2dac5b90b6a13aa837c50d064d0cf619e842a9f4b036c7d2506d81323f3a3c7c3ed0f1e0e22835c6590eed41a630e84130fe940ce819812aa0cf0cec0528e7aa0cb144419150638d863d12830cec7095d417e04c8ca2a0bb19a435b505b82f206ca82cc333076d415e7278f670d2541562288386a0a73b1c2584f7b8b023dea828c099025d413e1978f80a09b11e4216830d1f6d14fe364853ea0970514824c09d0146009a7dec3c506da3ef23d6c32f0f59395e1e28e56a08f1b04822c6230c9d410e35c865d2083188c357420b841617e281fc0a7028940f630e8fb2a077150c275503986da0efa81bc515065540d63c487a4a067103c1d45031854203ec7c8502f8b3240b61d683ab081e40ae229812aa0530ccc1ec5027961e03cc32a85990d4210341d650258b7616dc26550238aaa162a810c7b50f2e167a80fc425077d3f7e32e86bb1fbd04fe166813ea03b164c350501b854a3daa80cc5f718511e0e1f687830ce9405e06b809901da1e1e77687868fdb180c3f650158916048a809c3d3091610fc25f501181fa403e07182c9027d402e197809920161e1a806c0e30279402e7b2834aa0133d941a44ef7869a0d2c1f58ef68fe3025404b87f0a00f0e1c2288674a00b103c078500388de0e7a800c6270c9d3ffe0208076863710ec308831b1d913ff631782cd0d6d3fee04981449d7f197475f4ff98a92150c1934fed82060a343318fec9f4b03ec7d24ff780a201da3d6c0990f593fd61678ff38cd21ac27f8c6b10d5e0a4c2c9813107563fbe3c4871c9fdb1a6434b84750a1615642c54feb884a193a7f4c2c91f313f9e22886a09fcb11543514fe3837209da78ace89161e1e4678a87909fc31af432e8fdf8c5e0b2c35847bd88721ef27eec10902893f0e01e80768f0f1c6c3c387ac96130a9c7e18b089fb710f41fd860f01863b24076830b1fb3103c1a44fd78ad217221dac55f076a0dda7eac24104793f4e79a8f670d2d3f461b883989f9f0cbc1d44fcd8a661e543db4fcb80820c927e4c50b0c993f1e28585889f8b0dbc23a47bb81ca1eea7e1c7f9098e04c27e0c4410da612f27dfc4410d9612f27dec5b307751a1e34384749f771e7c744812a970b2e142574fb987021e3e3be878e9f6f0fbc3c687a1095d3ed606e80269f6719543514fb18ae617227d7c2cf1e613dde22185491eee))) (q (q (ReplayFast.packedGroup 6 0x4ac7f790f29ef7197435d8f7b1d2148fe2388124a47b040423a52258f7648928d5c4e509c20c248d545db877e176c1dc523b80d6247281bc047206d0c961928045023948e62e986aea46f01a45ce52358a16470a919c5770b9948c604880aea45f010c903522d89a2134c337522b8176084a914c4d709c6162a913c1010379489619b83b4a1cb134c87252238ab606f21c4c28f0b190e161c284450711488691082a505422a4a910cabf054e29ea902d2051445487e081866904ed48763b6872b1d49486e04c83a8a433014403a521792f60c344b352159a5633940748b98a42705e406fc235047a037c109521182fa08f2907c0d720e5483612d8a22a41718bc35a52098a1614341fe506b893e41aa903c50f068148161528a6aa4070cec1df5201892211d2052c0a5004d47fe0348a889cbf01a454343c98792397a8fdc65923f547f615c90a6a3f70a0c86f5077a0ee3daa7bdcf7b0d3147e62bd8091070d47261e491c8a193036486448a58566284a451c8a3114a009a814c36120520d7a8fbc093077d47d61d883d8a1ab143486a4e2f861a38ba3b2c7650f5545161dd83bf06660f72870d14521c2161a740c4a50cd23a0413b51f3850637f2880c7330ef6120c2bd9100a0f7035c061907aa3e31a6c1fbc43b07ed47be7778e40a3db0d1405951eb8832106c8bd51e98f9a1d7a8abc0d71e4926c614d82971501269e8ab89a71361479e1408220a3cb120c14091bd23c73c9c16e4747887e0f1c3a34ded9a5212ec6f651e18f2a1efa8efc369013204ac8eecfef0751476e07d82971e39376e6ed8d2a9bbf377c69b5055888e41527cbc0cf01a2009a6efce1d097638326edcdf5097637ba6e4c5770af62b026dfc6bd1f2d36b66d68dc91bbe097c6fe4dad9bb636fc12d8dac9bb7098412e8ddaa3b30c1c1f1842aa3af15dc2e451d583c2077435b51d383ae075411e51d188be11cc08f51cf883e0f94109823aa39b0cdc02e51cb853e0a644c549a7852e269a6e9cdd31bc6097c70851c98b664162835c0fb20d5471e0508e64905720a441580269087210c4228026a1fb0b0c87e4e5f8b66397a8e2c43f078e12fa4d3c2950532269a874c48321d12c2606d8b08a387156c2c55153853a454a1b5c03d00e90c0e181836aa2f314448bc512d8caa2c2a1bac4872259027e1ba809ea28f125c8a35121807e44827e8c4951fa1418e2209062827f038c09f4fb7885a11e47db517d887245f27dfc4891f7d3cce21d8f329e03166478086a48be3195414f85f0a3831c7c09747d7895a1e943e685cc876b0f843eb408588ea02141da51918712464472551bf8212129c331849308e93f3e1b48fcea37b0a0487451bb87d2465a8dcc435086223aa8dbc495024546d68d788e30aee23e28d9c69708e6048a8d8c4970245442e21e910aa35f15ec2ba88e0a35b10e42428ec8a35719bc23a51a9860a0c241cf51a78946466a8d2c1a502d1358e21184749abf358c6af51a3854a4686351919f882204b2255c0670955057e0af8c47039a313a8cec6630d31466e24b830907c64666081866308e941461529050a32f0c148a18880a1770c1418490baa32b11141d551938cba129418483e3092e03f423a51918efa1e928c7c3050612124c2c1839ea1730c1418390b8a31b10f41fcc49107f1462e21e83f8a1334264096518981c608f28c3c589050615d46df518591820c34461518391ca236c18688f0a3031b04820517fa28a161c2ab86ae8fb70f243ed517d890a0fe28bdc179057a08f28bcc3f50651422e3078ee6a07714f481d467d88821b0c31190630d6a422c35846778cee111c33e516f8aea17225a0c44708aa3bca2d6c7210ff61a922d3c5ad0b4e13aa591c1d50a512c7e591916f16dd2c565a08b1b162a073458f517782ba056c13c45678ace13aa3cdc1510f3545d67578ea4a2e7056c0de84e1004d45c679f8e4a96bf2d7c0e08b2283db07b413c516f83962d0a8aec4a702992d9e07d8f6a835714240d5803f02d106860d0915c96832d040e781cb16cd45b626c858a96832cfc0e88b40a2d706c42f481faa2d3129425085e30db1459e2ef81faa2730da432a9138964b02645925165a2a226f28b1c2a514e545862c88176a2bf17cc05b8204a2bb148c02a81809f4b18747d2515b9d5e45328acc47d210d455e14f829d0532267a8aac479210d454e15382a31351452e026914aa2a30a84550514f809a05d28a6c04f229714740b95149809e146c0b94d83896212cc22283ff07512f5629a8ba18f321ce2113c227032606445ea42279b06065c5d04225844e10441125147851a440a8a2c5550b0d450e21e848f0c1e3b22735c5ab06720eda04fc09f1cd545061968593077d0d561aa850700820ca23c7c42f0f1d44fe281850b0c8d44f62199106a27710cc2594be187fe103c2578be1025944e62cc91370d42100420684af206a0e9a89bc7f70ff21e2476383a707fe12ba6d4c5430c99355e3e687a498ab123c249832a9887143428886949843308462a8da90396310a62ac1bf03823152610cd571ad207146105125a24a359c62981cb1b89449689281c5037e30ca892d12b1afd358e6b18d75038231a26b1c1c5037e30aa6afcdbb1896072c6af4c479ac6449462381c3184944960e491249ac731b46bc81c11b7d313e62781c50396358a627cc4f037e) (ReplayFast.packedGroup 6 0x445c8ff509d8caa19ea842c6631e59414e1f383e504213c06353840d1e013b967639106843f087c09484a905a60532736c27708ea07640ed841d077d087e10f84a9025215340a6424780ce091a2a1cec7098e3904211c4491ed50fb621a80d7054e18748428b41089209ca10fc543095204a40a6821f0d9a422c497842d1c9639b4867421f8a8604a4254814d0cc60a340819177092a0aac13a8277037606e4366908b1dca1a642fd905304a2189c10491d30836108421180e50c9e466c23a802709960e34934803d0a76030c1f68479043e28fa1f6c43501ae39043d087a30f1a3bb41f680ed00d228fa829c663051a040c13a85f5185249a276bc61d04e51ebe5d284430f5d1fc6313854723d619322dec43d1dad150e9788543025212a40a684950b7a24d449b893308fa12c43cf87a30f561e9474480f31eca1c1c3e6902f125a0db40fa8913259e24a421991408b7b39143d18eed0f3e03cc744843501ae0a241548f3902061fc40fa8efb00ce16f481789e69df7125484e45bd80be01a4033884913ba27642218a8d06660f042de835d062e1ec23f8c289020612540fa87f113c5150e2a18935126e248c23e8efb0f23414c3fc4543825212a40a692f11c8a150c5388a1708fa16e40fa89e68a8710d406b8129095205341448103092a1e7c3d18e8901e62c3c7768791142640bc506854313a61fc6033909c8a870db4251886110be216c3d18eed01ae0aac1448103092a060c2a192f9141e4bdc07880ed20f6093406380c50fe14bde02f80691412110c97b52f9892a445c5048069213b42740764f099f8e0e7a032c065018e03b22a1cf390a7a150c73b90751e114bde19983c106c54506035852f0162172c1a580932281091e12380f0a0f7035c3d18eed0f3e3a2483d52f581324bce21a80d70f463bb43cf8e8900ce41ea978c129095207e40a64fa181e63a2404c8131025e103c7d052ef81ae04c2976c435220d292e23c8a4aa0ef3a243bd907681170dc404550a987c642a2867d2691dce030c2fd90ce87370e7c1cd836d07b54bae6b38d91039230ca91cc5e124714ba623e8202a5cf0db41dd52e5850615d4971c65925c311f496fd1070ed7149c33d470d8e1a1daa940c36d25020efa948c6590aea4a4296ec28505c140ce0fa89d49e230db47884f0d89463c32228c0f31d1211542289032a5b70db48e449f183ea27c288bc36d0782445a96cc0691f2940be04c902ea5af38443398e34814b02840524a03892a4b5a4f7c9ef2036280a96bc471073d4b563b487b6a5a7026481652d18f7608f2967c36d07822a341ce85931fad41ee83d80eca0b315d42e64a8d86da0f0482c493f81f640c449f920f15194b3603480b0a597160c1b683c50739445638e8e890f121e7c88a83a8a2f311bc1ce83cf08e611bc8bc8124a5931abc35885930526426c097844908a612bc81a83aaa51f11ec257879f1d1203cc9474f0989d639dc78452c7889212ba15ac62f056a1ad2947c369247f02648195117892a4a3a84dc71d1d121e243cf911687e30db41e2909a87db12541f683f10616030c91f8398818308240605279a4f212b2962c2cb23aa08f2961c33908553f8e0858fe3004d0cae286832aa583040c8bb5151a2c6454454252bf838634421fece9902ce03441fe52bd805e13ec75252bb888a0e9a8aad15514c145e61cf804522f14ae613f82dca56f1e9c16e52b584fe28a2959c7570e714ac6197913b0f3e03cc7c052afa0c21d82956c29725570a7c51452a980863a62953c15d02b208fa4d8c29f13614a9614b829f15553ce60ae815b04e11aee35d865d1e714a8e22f86b0a5430cbc1a4529f8a1a142c764478b8f161c84095529d8a1a162294dc5751a554a6626c858884d7156c135529788e2048a94ac4e30b114a4e20d9282a5230a0c33d528f862a0e62779c47d1de5098e13181b69283035c06d8940a51b00bc75247d38536036c78e44cd899a1f4a861d0c3025d49de3349276a5171d8c16e528981f64142943c28505b94a167a082e08e3f0c8438f47e58fca1d6a18ec31d0e3f1f148878048825b1c7c09644b9897216bc1e5845d08be0edc21286aea50705e431782cb04794a0620e8474a4ff0c541af5225862a053c7e892249d1f120474750bf858a42fa93ec099238149ee1e184bea4f340243d1522582c248947cb52778b624952815c0f3205541562bd809120aa437a93ac5bf07ad49ce14b829b140949c606d926f865e47728b1c2a722c549b61868a2a9f0f11c41db4e819d0211d2318c6311f0d477604c836923b949ae31782c120b949a624b8103051a049286fc483050a437a933c4831d1d39661468e588f0302443c0924ca4cb10fc1e384bca3bb4774098524f8c5e0b2c92752639d1e3c9c16d4e818cd23a0413b83778aca0dda930c59320b941b61b4906c96632cc423a525f8d8e429616290a49dd310e47744e3f860e38fa803c77b0e66401a3c0c0af0e0e1e0292ec66304ee06ec2c5525b8dfa02c292cc0911931495e3ae82dea4ab18bc16586b6a4a718bc16590a6a4a31c0c058524f8d8e429a926c0910aee0e1a861ce8b015d12e636385af0796430c25c84bc880b127c1b4809923be04ac202924b8dd61c62924c6c70e91491e31782cb0d69491632a8659154147ee24191fa9dbf07f476f52438eb611543f252418132)) (q (ReplayFast.packedGroup 6 0x3a24969481f80ca12a4094814d212e087c2b6881f129201942548129029a25cc23e84b108fa1e8439988fb252225c240fc0650c4612a4094814d0d8a207c32e90410b263fc240fc065095204a40a686c50c4627a43cf80990ada087c24a921b1c96188c14986b10d6a19942c989f101f6280c0958403095e11f44bc881f10420c7c7534a038e3a426c3c483ff07591e2e25884b3088a1e2a4f8c94f13db11f425849e981323a240798fa1052640b435a49b1853e269e7d0879f243515b62548129029a019484b8065095204a40a686c50c4642442b6431f8c2210f418f494d9f062d9a315c9b1134d082e315820a927f123c7ed48fd9d0a3972474c4371ded239e24b8fec8be311f42f847d7890646f22b6c56d1d121e7c0328623025212a40a686c5086a1f5c257847d14b51f5e04c90e3213515b647e80650c4604a4254814d0d8a035c10f856d0fae03ec8188b6702560a4c04c86b50d62199449f84430c461b1447388e9151e3a9c12885410c9d24fe09484a9029a019447e821f0fae2d9c149847d1c821e84399893f04a2188c36286b50d6219940f080de927f11f4948893e8faf188c36287d69277164c8b7456d91fa019431181290952053436280d7043e1f5c07d812b013212a41ed893b0ada2baa49dc4a907b611f472087a10e6624ec2b6c0690ad9252e94e8398927711f49488ae88faf1f5c15c8ab7156a1ad423e85932612390247ec1290952053403288fb8c461b148fe47d781ae0264095813108920a4c72086b50f3e164c8154751a03e1ad22b6c1f500f2000a1a5c2a501f602648288be122290cc62c986a8814310cc05042eb881a1aa2050c09926090196050806505d624dc050806505d603ec06b8e450f3e3a2409580990126398c52e42eba10e0a948d1847d08f21e7c90d8e45125e445c18a914312e502563078ed080cb019409484a9029a0284175893680cb4bc409484a9029a028417580fb043e125406b843509661e7c3d187a51d123bb43e6812b0126252c03286cd051e025407880ed0482030c092909308e2040407f86990d2e15a42bf8e9f0b9217340de85930a56374c1ed8feb077d0256034806703ea2802032c1290952053497880a105d624ec4a580fb01ae10d4259879f1d1204ac04b8095013240c43d287cd0f463bb47b282d3221a03c4076894d15de23f447d8afd00ca11e406286db0dbe1d443df824d0a5e0d2c2e587d7066215b42d1494d825212a40a692f10142252c21a92e492970bac537493b887a10d406b80fb09661e7c3d18e891dda40c4095809914de24ec36683fb0c1e030c77e8a9101d924ee21a84b30f421ccc538884b88fa4a42175cfa5210e468c23e84790f3e44ec1758961127625941a6c43d1d450bae8d1879f1c890286978821f05d628a410f8495069a02844a5894d1c961e7c3d28e8901e61f3481792cf129102861f6843501ae04a4254814d043e12cc3cf8e89161e27b47318a8d0126164c09584550d42185c178879f1d12035c731809302620a4c1e08333151a10d4221849520f64bcc02f835d06c60c1418c854913d2212c12880a103e24b424f6c43509661e84399879f01e63a241f68443043e29e44f6827d05ea0a3c77e85fb25d22b048178ab693db10d4259879f01e63a2424a89ed205e287a4f6cab525ea27c21a6c1290952053410f9117062a053c8a180c3069a25344a4894f013211f481392f6869b10d406b84b30f3e1e8c74480f31dda03b403389f1205e07d44f642eb843e28a410f8925043e4bc41758129095205341a686cd051e286c03493110f561c1c5128a21206607d423c852f016601e43eb81d117a127be03389ea869b087c513821f25e24c443d0873308fa19541a6827d0cf615d4512434d8caa035c21a821f25e24c443d18eed05d61e8450d8069092a04a4254814d0f3e3a2453e8a1f06da1e943e68f650e662c3c83d809313de0d240fa80d7086a01a4076830b0caa11f410f84a9069a0fac33a856914063bea4f7c32d081a40741df434d80d2125455d89ef0a5e0d3498685cc85d7087c9788a29043e249410f93110f3e3c5409484a9029a4c4c1758a049d471b343078efc85d7189c128843501ae1e8c7768f65087a087c24a82eb0c9e14ac50d8069069a03b418580c323150bae3138251094610d406b87a31dda3d9421e83e1043e125417582f5143601a407680c30b7a462c304830506160c8406f834902b20cb421580e51d454c4e06b8a1f14fb03cc744902f0f5a2a9a53cc0f31d1229f48178a789fd7105c7f55311a27612cc21a8944a34703ec5878e890cb6468a980c2c51e613b5e06d8ed6a437026498084b3089211141ff812f1fde486a0f6c1ed04e91e2e201878aa61f1124258478b81321e2c1d5530d861615a41cd530b8b7e4bfa984c7a5260f1f348b752c981324c0425882930f3e1adc74480f3205b164c8164ff18d620a4c04c92c908060ffc7f88453215d4a2e94587aaa60b0cbc88a5303825e04c422a840aa60312c47d0879ea5ff0b1482e52fd8a8e193a353ce89161e1a943538455233d126614f87590ec212645878ec721a2102a3f8c2530fe14bee19c91c6a5f3189432752f78f3e12c28ffc025002a034a778cef11c8927ee03489faa3a71b3484551778a76193a784ceef01d90fd61fa8f08a2834374917869aa19f142c30a4a919522) (ReplayFast.packedGroup 6 0x60c5fd8c15181e2dd498b8199034613e46098c0518120d1428d804d01d201bc37a86f90e531da43cc830f0aee14d2386c70d1816301c0e38c148ddf33e468081c719f517fe27f8345032a4a34394872d0dde1e642ff84c90a6d4afe9b281cd257d4d9668d81bf1a6d00162ef8004a663146c9985363973207245c751a5807e469287ac4df0a160a4430a849102060a1a688d0f519f2072c68850f5838a070467d46f18a6e43d4037402b8de213b4287802aa6c348bc08e535f8346447a5d0cba10a6d4b56302879a80574c5c01580431d32060c0cc92d50392352c6a08fdb1a12146c29b87b70ed2024418752d59a36346468a8d071d0a0d1428d92d4a21f068c3244fdb9a960d146a0470d8e1a346c0e28d368e1b07440e48d1087e71bc486d86151fb60fcc88740cd8e1a03328cac33f00ed032e1f58039019505f60be80bea08b03cc8ca4f998c4e3e62204c6b9208909ce204840704e5103e39087fb0e3a1e2404c8599081d4d763f987190cb6102c397535b8886189c129907ca6b3029c52b5357880203c2030c06300c14d567e1811ea6a73e5c1fd5111808e44423a7cfb50855104e30e874f08263d5c196816d0a514d4614f91a305023b329a7c0fb050204b27a3c6231e8e197482186b90c0e193c34c8555207547e61b491f8a25f44bc851534d8c461b042928646a69711e423e8a62a693123c1f083fb0c1e450c34980450dd241ba9a3cf4101d543be18583488ea343bc3a8534580ee000a9a1c48707860e629a0c54925454a062499280a04b4094821533f861a4a820bfc497020605fc78f533d80d202ca92bceed24ad4cee06b93398492394a382c7050ec14cde07d8ef2a66b141c323451f899e147c30a8646a547110c1b14f13892e3c4a57ec62325462bf2999c15d02b208d272ec4f31cb94cc60b98ba10a65373614f80d723b92ece6e6834517652e8e0188ba2a65f0b1c798532d8a06161a995c2cf014e1adc2378473077e109c0a25329a0a630a42fb84749ec73d8c25747d99d2e156c3ec81bca64f0f6476883daa38303ec8e0532582ba056c13d5323931e0c344ca438187ca084a09fc0fd027d0d1e1c085c5068d4c8624191f8a533133c94c528d89fe4a3298fc0c3086e03ba98ec43d06514c6e7078e0b0b8a383298cc43d091e1482729c0670862394c5b341918322062c6a95317834e3aa2857c32f013242ba2ebc5d70a490c4601684f1068a0fac18892d5a5aa14da785c1a302c91abe01e81ad2431021632e849701fa129c0a48f0b0d7a105420c841b0d5e021409e53158b3219547d887c71f0303cc5878f81081a1a82989c435046d49ee243927a9dcb3b943f553118a4e444a830d2af05b918062009060899b1334300530f84a64a0a5f1c65d208212247df8be30c46110481285b70d2644fc2c5530d87963f02982c6230d863db2981cfc509d54b9e1e192e6a5ef05243b952f588821b2c91c52f38da648e2978c4412473122c0a484c09d7f188c75f4be38cba188c91c8be30d25446606b91188a4b1494332918097c311f421a92af17c14b4e165867ca5a3136c30a47a785963cc224cc75909321e9c5878fe588023f92967c0e31ded45ee16182748fa30b248bd45cd8b9a1f44963cec70965148634b86490c9614847b34edd848a3b7294ece1d1afe49e60e18dc4956b2ad48d1879ea47702e4069508da11a1ada90dc29f0d4e3b328f1d1e30fad485e219832f24f1456e281864893f7188c35a456787c60f94234846b0acd25862a086b68dcf1b9c03389fa8dcf48ec4b045f387d61b9c5ec40cb8be602dc0654d13989e34bc12d82611a21313e12d825f1a25311e8ad8ea4983f311c62781d1038e307a8fec4ff006e3a928dec4f51d491a4610d86909c4706147524d3d9c4634f425d8e2a97c309145f040ef848a03ba787c4371e1d439e15b90e6a2f7038c053912381fa051288cc0fb0259445e69f91231a4d032605b80c8a053443481483dca22b2f441a28e08a21b110c22083dca19b00ec3b48577061d426e2cc901ea0f70da42b990cd0961414689780ae8d23181434e914f09920812343c6910d0d17d62fa820ea06703f424b8147051e048a305c48f2232182c349443b89e61e6c18787690e610c7621d831ca05f158c0de502d894e03f4854502b8c4e094c8bd501f81e62c3c207501d8b5e19748c04fed8882122c25e4fe78ab6155c13b4fdba316185219ec0fd028102fe05f833c9f07197424486bd0d2d3d5e30e822a9e3f125c331828d0d313c4e84986989df703cc744923e9d0f11ec25843ff8f8e1f440798ec7096212cc22283ff074d1fd6247865d0d251e2e90b896c889f0f841f2861485830b0433e444d8c5e1ada207c3ad075610347f34133881e1a8c3fa87f90826131c2278132881f11542268e8702650ebe4b8879f261e1e2a097c131025e103c208845308aa0ebc78986a894073e8450189798f3e25e277bc1491c913a8e33486ae9d0b00ac277837f1cbb0d141874dd3853a3c6c8964be1852a3c7a57ec4410d861302574cf3f09612a4614f8a909577197435c85bf20812ae6362862321211aee5f186ba8a83150429d8baa956b03ec32d8f5709652a465878e89260529f653e82a5052e2b7253eca99053e2ae22f6c3cf0a8a160c2f64a799542166454e49f18d922e924bcc131025e100c963497181e6)))) (q (q (q (ReplayFast.packedGroup 6 0x196c2cc86a490a33b04744879f25aa21448dc84b31109214643e80591122110425092d51d821c843fd80fb052e035c094865b22ae3e943529197081a16646718853267222248ef933b1e6e42ec4285339852e035c47c8f372672215a96ac3052286223295fc30511e2450c47f5193860a464a8cbc6170c4e22a414c86a2a32723d48a188ea90a7465c477405990a601647d5c0d7052e4d3a02cc059104d3e4600a80250042006c07392bf1f2220ac5f0883c9f230a0414b80fb04423bcc12288a090a7016431184a5004a006c42980e719c64afc21e8861052a3eac42288f511de03ec7c84fab852a129418483e30cba125c23a888501ea209c7c8888090a71e9c44640598c46005400d864310a601648c988a725aa110c03b807b11b201a47b9c3db0005227e1668f3080b3214c3218259110a227c140887d00b212045744397860a0c2424a839680f7188c03d489f8482188c16784e5004a084c7b9886090a7190c9b3885280f71b0403d4853a3262232321c4410d8648e202cc64325e2190c9b48059232623ba02cc8eb2372188c5f09107113e1e7c07192d500b20b34079844308e6482c46781450b263eaa321d3690c461ae436188ef11d646e41408be1220e227c3d592d50ec6190c683885326d709241705369a6d61b0c311843d25aa0c148a19368a6d7188c21e92d5087a0c148a1923926d32234430936797c22212854c4a10916040c85453658c4e4afa85dc3d121754d8e250919aa57f128422091d88ddf4afc377511b855a051c88d52fd8c4e4b5625380e323b14b162198f4aa54705e40fd52a1984631140e18c60a51b41442574ac3852e2b0a92dc48f1d91495e24384bc8d7f035c35f51bb850e3b2a8afc4410d86191a2d1c5530b453d4e197830d06d24a847a983a8a29f3b1c4f64797a3761e5a888d10708023eca3cbc43d0f2d423e2498f0ca01b16647c04bed8d922fb27f4c0d91fb53f8e30786969e830b7c7a08f0e9fb701a421b824524ae03c2797c29d1cae3cba780c0d71e2a09147804fd3a5823f8a79bc62704a63a6a2a3c6270a8e094c32746c7a14212ca25cc6c709713c1e31792c49e031c447874ef58d82494a777c30d1d293abe14e8f15048a3cba74dc4410da64bf272ed1a31d99395e58780f30b323c026a5c43d1d41350614f812e88af15cc32a909d0b323e043f1440f88ae43a2097c599081e02640974d258caa0a0414c8d149a3b029c87e4d1983ce079419e4d159e361a92687ceaf0f35342615b833c9a0f038c3138fe88a2311043a483d30a8a2e942428649084a1442681c4371de91e1e1978dcc8e17026419780d70f0e3c3a35fc43700d2402a288c35b2546144435f40bf8e1602fa4bcc4931cad028604c80a11f4225e267cc6250a72193a3d9c65f0f66439267bc28b05520bf229fc48f087a183c29f4ce580623972671c01b004a039c8ec4c19887a193a60bc24518271c4c7874c0f83222ea2606c62313f6423c3584c07861a1912602c2cb0572095a5fdc0d91e1d2fb624b843d2286183c1fd8f350c8e141c7be80d11e6d2f6621a824781b2091a3cbd1430c1e123c6218fd28edf051c15b81268467447c118c6ed0d2905f6118823302f91d9e04c897124b50ff637683fc8e77030c07746fb9dde03ba37cc6fb0e6d00ae2aa85d50b1500a637c802b039200a46014729888212fa014c029005607247398c0e8d2303a4016806e8aa34b543da40298056072437c8c03005200ac0e49317182500a637c802b0392300c0148345005607248908b74805300ac348872917b213e40e485510ad200a474c912102ca3064006804316ea133c5fd876f0ece181439d87970f3630140ee81e103be06046068c1717da40342e285190b3e01fc60d81b705e60a6474d4bd98056072437c8c028a631db42984b8f831e2e3a394c02b03921be43948031180607240d28b748e531ca428d802b0392338c37c87290a361464603472997b200ac0e4872919c7066460247298df21ca45ec8c9f03be33da394c1830e5200ac0e486f91d1a30140cc8c02980f33dc0f08d028e5313e439887290e712f660c18b8f0056072437c8b75034a300a5eac7b90a6d2e3e28d8345006213e421d879b0aee2f52348c5690e1914c63dc853080572f6468786911a2a00ac37c8cf90ad200a40d18d1d09f20cfc74c8165001a010c01f8c07099e14246718b8f06fe34641f5876f0ece1a7468e8ce5031e341c0c08217045a457c6864ce593b63b444ef4bd98df233e45ec8e9902ca010c01f850919c62e3c68c819701d2244a5ecc6f919f215a401486f919f21a440d2802b04823dda3b7c03917b11a4637c8e7319f102de05b869080571be467c802b1ce63452015c6f919f21dbc68481a3034e34645c78345061633940158c069a131be467c8d09262e3462684c6f919f24aa43b78b8f0df233e40b38d15068a338c603837f1d321bb468e83eb147e28ec246911099cb338c5c78d0f01d224a2604c03f1d311dbe37c912119f1033638a803907d6033237cc1c3039e301a0b9d17502e51bd602980748db7067c78340298dda437486d81830052011c01f86f526c64c5c0cc81a30df2346c6728d411fb6352c90a8d0902a601f4180851b009a01bc37986050db6453c05b82170022349237cc1c919c6345468c8d0f1a0e0d1474280e9009a1dbc37c806e8deb) (ReplayFast.packedGroup 6 0x234641b8069172e17ac5ce48cf909e087c41347fd909e208c43e84a909c2137442985c1119e087c0a68847108216641ff87fd05f62dca3fec823043e211c2cc919b22de1ff2467c4e1109e208c26e88530b821254081801b004202a443e801506120f8c26a88a101322c948cd84750b123294014826d194207341a08c9e9143211c420859907fe2cd48b7919b108921662cc861d0d4121562548059067e0f6c406833f002a006c034934490a30c144f6885090a70f3c85c48519c9622ec8a188b2909f016443448438a5e3d2a41ec48d231520ae31186c11fe9208e33484a506120f8c08190709033035c729481791121664448480f8cb60a64401c5991a2920068899035209d0d1e72587a31eca1e843bd847908660cbc1b4830d068e4ac2207c65909360da420746f59b2232640e08dd68957024c09e440580d6000a15ac0e32245060604c8cdc823345f486e91ac81cf03ec06b91de80b3016443888070302005400d80e700ee0464362840504b2139401282b504aa23ec15c928310460f6c10a8069113638946f882191bc50ad600a801b00ee208c111c06900ce213a0c0c11901ce188c36281810836193c0fa84dd09aa23ec2a5418181aa005400d80e700ee06044008119080a090412a82b504462044401806b10450ad600a801b00ee11f43f78822844712ac869884e81cf0464362887d0302188c2528305002a0c1c00d844323b21bd4111807506c214ac073859311120ffc2e540e7804a006c15a86b50576039a111c4430445060608c8623080a016412c887d002a1394012801b118a2064362880f057643ac4fd8473102e08544158443030201d4111c25520f9060622188a1060a0c1c26e801b06c2152442a818100ce2eb45eb822317751bd62218305002a0c1c84f854504aa1bd41b0482b880a046402c88c51032005400d807711a201a4411c8fb1ee5205e128907e901f1b1431184a521c620f440c80d701f60264095871d0f9a1e2440782511f52234422190bd0c9e4254479480f903220f406b80fb1142338c150880e9003046431184a5080a016443e8f3120860a4c2c98801118a206479090b1114220f467180d901f6203e22190af11a1200608c805910fa410c2c986b90cba188c84b8ff11d7e20ca3fec06510891fbe410806911b1180e43e84e109ba170c2cc85c107b238da1a5cd2f189e348a175c0990cb60baa08cc059080a224408c888508fa421c301882710e20acc4304119880a2214448888d10fa01641828015004a450c0698119101e205c216847906963e7c4004119886a009400a83052286034c43e865b00b21fbc4618f9f107603ec152928901ae02649478fa105d61e7c08c47ef886a11e41a588711f3e209a3c8c0fb241d057e0af8c1e82370c241f181130235180e3c88f588b3b1b144fd459b860a00540128021003620ec8a1884288170794358440580b21c9c43843ad81ae1012175c7210ff61c743c48599054a0bac1d6405980b2201a1d4c5991a790bfe14c885284e70f4c85c4119860a450c08c909911b90466182914310fa008400d80990142207c0548e4b1946233c1e788ec80b3016417f811911220a6414086591dba166c13983a901f63bcc44243a985020a6441e8435075109ce1f182ff0ce2096402c84a110fa122c8d580f50232224414086590936005400d840b06d2120c22b827310821b4c79b8e7d104601d4088806717a109ce14c935d04e61baa205c2ff00b221f408c840b1121166e00a80250042006c7c8882b0c2e455a205c40b26a220e2205c40b08ef11043698e6688174d4442085991a490466272805904b2138417f86710cde0a0443e902d08ee122c24884952372046447b88f111ca2f8488388a90f564bf4383844310b2236c8c18bdd209a03a490b411980b2139412c84e105fe19c4337902d0922122c24a82810cb20c1414c840b11d6237c76e88a125fa110c468830d0592404408c8df888170a64272825909c219c4337902d0922122c8dc828107534a2c88342ff90fa016412c84e109ca214485d865b05320bfc422866f01fa40b423b848b092212548dc88f511de238c72583690f3e432c3f780f3114e103416483a901c63fea17fc851104e0c148a190bb05324bd48dc82ff0ff61eac7ac840b09662284468844325f9102e182914325ea46e4259833f25ea464c45042ff8c0621f497a8305228642ec14c8ba520d20bfc4678e4b0f3e2c3c7ac88531136235c16486c91c4a463c1ea42ff90fa0a648c982990cb60c148a192f5237212cc3cf8b0f0d461864352859b0b3a102c4298f590f463d9419782ff0ffa01a496280f1069213cc1248fcca3274bd400a801b059201dc03492bea0d342ec5d28305228621f497a91b90532126c00a801b232623441ef832f20d222848cb82c900ee4afe5eb8bd30d920f6a8cbd2f500da341c42a506981b241a47ac4ba58c060c148a192f52372110c97e88850532196c43e8ba5232e4b1c3fc51979eb2214c5094ba588860c1418386c90a8a12cc1b0879f00be2c3c351840b0c2e03c41208ba4a177214402c884711fe4afc97a88f71c961eac3b187072175216607e8293052a22a407192fd028a110c04988db21462164683c2531a0d42ee02c80fd21760a4c14a88a901c64bf40a2844301264b3446d50bb80b20b7c1208245049222a4683885890a7)) (q (ReplayFast.packedGroup 6 0x22ba1d4c27307aa2242139c1810942016443e83a907c621a4139919b11f109ce139847726c62084471878711b10f8e1d4818100b221f41f1880d116e11dc13988b10f0e22ba1f1c655053e1a7c0c0835d26ca03540f4887d0042006c054809902621c843fd86a5057a334c36988168753350443e435d8302016443e8015004a008400d835d112a0ea445183d51a8222a21ead30503010ea61d4925f11510ea623b889d04e6226c1978dcd10110d76169818103d2016443e80db05360d741ea82d1075211dc13988b124de22ba1d4c059117a21f427084dd116e17041d443d5888212843118ce286bb06049828181094221f41ae83d526c6208412283470e1623e413988d887ab466c47f435d912244b43fc84c70536036c43e8099026106060c0888483d306040f48884855b024464341e9829207a415688910d860b3c57e42ad8d3e0d9422092fd10fa138426e82ad0b8617041ae88a7068e20821aec01500364c541ae87cb00ee16641828d4317360f544048811053a0d1472b8f4e87ab01a41a3889a86bb204c44e8347848a3cba156c48b1cfa22220f4c1e90e4e088c22092fd00b221f44568899118e05241b288cb2152194c33488cd10b2166498387f68447110497941e9830223140a3818100b222d42a688f710fa07a42cc822283d30ab408481410126153447b81e9044707e447941e986120f8c80f87c722de475c47a91bf11bd060624d805910fa008400d81e901520604111834707aa164c1ae83af105d0d762c9887d06ba188c3608ff30526280c41c884521e640d44f6435d8b2621f41d78839108a211c32a835c87ab0f5442288bb0b3623fc0fc89b111950f561ea85868b37188c3608ea28b0f161c23e89ed0f421dec8fc458791623dbc47243d588fa0d1c1ea89ed0f421dec8fc89a7053e07e446043d589c2135441c858f0af602445fb4347813220e441788451ede11ec4238655068e47e42bd80910efa32643f486d521be20ca1aec47b06d244dc7c086a10f3e1004257434789c213542c742238302006c01080a90952016443e8305060e1b2411183d5088615141b0805f068e026441785e51e3d0d1e1829143068e1b24595919a868f22cc8508e4a84470c148a190b90446026466a8b29233622c4459830d115d088e3388305107220bc2cd8837061a2dc48cd418190fa12a402c8305060e0f640c086710446026441c882f1082166c98083471c96211c41b87a50b32110c1ad87cd2129088e0c084a907b2006c01080a910fa016427084dd1652088c66e86b90b82336c2cc919b1179088e8cd88b68303060425483d900360084054887d00b2138426a858704460d7431186690b963364301884111c211ec96446038c06269c1d7829324c1180e41c85731089172e04c88391082211497f859307fe3ec21aec4d509c2161c25483d900360084054887d109e200436c8f8519ba0264420418189520f6400d8021015221f402c8181044615341ae809910722104423882310890d7626a84e10b0e46d466c422389aa13842c388b1117620bc45b80990ae633620c0c4a907b2006c01080a910fa01643668223030220ba111c6cd09520f6400d8021015221f42a68cdd01322104301884683d3126c43e873b06ba172c11181f91056198c08482ad051609dc13a84e5004a084431380e31e4609440f4482b91fe238c47c859907fe475a111c49b06ba1cec25382232336232a111c49b06ba129c8cd849b0b960d7439d84a911fe238c23d84b10f3e1eac07987631002088c453829d1e9207dc42b480191fe1b6430188f88b970d7439d887d09520c14183862310564cbc76c83d911f2238c4108593086a20041ff85cb11b214ac221835a86bb0d7403d873b00b222ec1829143002a009442888ad01a63e7a428c059116211ec4068e410f3e2c3c45e873b11760d743648305228622cc2548851112a4bf422188af07aa38ba428cb0b0ca6125c816435d895201641828015060e006c1ec835c8e7712a402c8305002a0c1c00d873b07b221441aec855115e110c1ae835b0a9201d2428c67109aa138439d858709520f6442891af1a8d21460a388510e7611f443e88c1118e024483d48518e7612a416989ed0f421e943bd87330f9a415433888e1109e188c49d8ed8909f238436c860311c91cee0fc88710ce221f402c81f90e7611f441584b10f3e03cc11187a10ef62c3c8fc88e5225a2272111c87d0952005427284d500364bf4791843d0886185404983d500ee1fc4001822310263f3c408473b916222b4428879f0f462c3c7b28eed0e7622cc216884f112a4bf4221880d115e01a499f484fa25a01ec45e473b860a10f424892fd101a462c44a84350e75208e23d91388ffb1f1c8b7449b900e213c1828025086a1ff44298495104640b4329849b087a3b2441e92fd1d66030c46184b30f3e228458788db11362c2c45f48c38512446a450c7a31dda340c06c886089371ff4427843510ea126c791809309661eac38392cc893721f4197884f0ffa126c89d8823092a10d445088610f463bb43cf80d91e1e233c12283df1185233e06c82450c5a187446648a182120a240a3812290a71ff4429830907c6213c8df84e109aa12542c491a88ffb006c01080a910fa213c254801509c2137441187fd00ee233c46885c107b6417c45048d191a202645c081f70445) (ReplayFast.packedGroup 6 0x198c13c43b7860e0c241db805891c340bc34c428b85164672427c47f109d237e2808c468b4f16cc02c85a691bb11bc7358f668c173d9c30548d7805234aa083d049020d06ae0148d1a807f00fc0d590db0c9123467548648919f189c79d823c919b14e426548c785e60bc46a748c5820609da461c069130d22f68508e44916f414472248b5a23a034a2b3c7c70b910d2e1a58d130ace097468646b18c461ac2356c46f0d5a0efa459c65d0d721a62458ce4301ae3eea454c66904f5229e16e87590ec22c3c763911091474a840e481cf1ab1228608a8e48913b125c72c489981c60b24825455f883e157c775489584aa40ec324487da35a3a0c7744857886e3d947769005069120be163882e8e5b13e401a830e8de72bb404c89c886c7143c8d283911ce2059c0d383628de307040e28b3c8dcf133c8b645f98c0e17e234ec029182a346c0e08d008d1b10f4215462989260e62300cbc3175e09845db45d98cca199c75386288acf344c69045339bfe37741308dc48a474c44874423984722ea2278c43d09e2184432345058a4e19d2227c41b089e3cea278c5070a0a3b22264cb8b24e6262a262c4ef0a9e4084299445b8c461104831844f8a0a193a11cc2391b3d0fae3088ee88703371c6ec4355852e0a6c53f43119296163211cc1951aa506861f3838082eb469c02c406fa33e3eca01bc2c32095004632d829905b61d543008760800f1a3c7e3400180022cec00386ed006e2c0c0008b3b000e4374596802d030606640d181a7168a2d245aa804d0a3606845a8834500de1bcc3028175042e086c0088b46834300047398b3a800f000459d841f082a2d6c00381a10346069c32641a180024aa459d400780022cec0038b4903422d54102c5091e15068659680011676001c5a481a302ce2d441f5841d082a00dc295836116060f843734007806e2c0c596802d00022cec1f080e9000e060c0cc81a7168a2d54026851b09e20c445a88e71067e1bc2003c037160603a40008b3b02ae11ac23483e1083a107c0b38b5107d624740c58197168a2d5428481df0a4607848ea800716b20efc4bd89770b3225ba01bc00122422cea003c5df0bb2159a000c00103062d740d0835503f500060038b5d034200045a4864116aa00dc0fd81ad03362c0c1028b44806f00dc3698b5c806f00dc5ae8b17039e072c5ab868d169500de01b8b57039e2c5a01bc001169206845ae864116aa001c2f186d90b1a08e41bc845b16a200045a4844f006e13fc264876d0f7214dc19f8345098a2c0a264cce5061e2c0c19f84c5835a01e222dcb5d0bc616341c88b52889f146c28c8b4503c22d621aac5eb16a508e6235841f031247545a24219830e311a018c3450061068600081a11691081668791bc83430bdc5974037806e2d6a0b7c46d08b6049201bc001169218ec5ae40018002215c5974001806e2d2c0008b4503ba2d3c16a846d08d609dc21081df028a2c9c20e846903c20efc5ac841f23aa0f941f3816f042a05e40d08985136e26f40c9859916aa2d742f389b88343026453e416f969e0b54120841f08422d1c11c825b043229ca01bcb2f02de2c0c2628b2d006e00045a2824103c20bc45ac81a116aa13d40c991bd0a321cb43cc820502da2d5c2e28532834306740f0815908da11ac1f084210a460d540d081df22ce3c1c5a8856703ba14145a7814516b60fac5188995053e2992102c241083e1054326416f962e02ac593800103be2d120b6c68f089d000600083e102da140427a8b5116aa0d541028b1682db00040f1818502da05bc5a8803b164e311c5ac81e5000105be58b872d0f3200040c283e116a605bc581835506a63f2c5aa83910a362d5c29985c503ca2d620b7c16f0001131608a8b2e840b2c0c0b7c0ab03c62c9a0b6c16f02d90006000816f89fe13d45ad8b550c722d72000c0010e621c940b6ce23000f00cc58b4001969e08740c283e1000e1a7439180011f2605d45aa84c51c4600ec0178b5106aa2c0a000c18507c200040268e23237a2c0c2808b5506aa2d42003cb4f043a06143878b4f043a0614264816d168e0814003816e82db107c120842102da08f4829485785f62d7242ac51d229a4acc2d048538bd60f72227c50b089d21461f09200909f10bc78c484d95221e7a423ca63061a2912422c39b07b920be084908290570c8c83293348b6b16d4821482380d22f6a410c34517bd1266049912288770a7c24c4031806210ea40bc5012199204e14b8ab4902310dc96c480d890647e23cbc6c90f2d032e27e80ca901310dc80b45118da6144235dd18f0d7517b636485ec8c070f9c30145f3804217ca400c62322bd1fde02f8ba28fd31b0c57e437781120dda18fc48d063d1ebe84f87ae8efb10dc49f416ba66605aa3a8c48f23e11cee22f91788e3f10d486446ab88f64642301c421239d17ce00f90808b9710d472345c1853e458a2cdc4cf09b6189429e8c190c2912b689784ac8b0f03ec23e8281256d082e335820a80df03a4037449b891a1c7a1fac4fd0be50f8e0b28e9909a2003c0de43d5884211d21d4c1d91a11092e39e824a86bb16fc9954273859e16fc053875126561aac84641e987fe45ba0c0c48d07e9016602c81e9104d016602c88710e4e060202cc18100b221f41ae8273075222f4361880d0c4e02644f486fd0162019c034884d26b6))) (q (q (ReplayFast.packedGroup 6 0x47a47eb435595fe0d521bec9cd139e0c344e4435586aa103c1be46679f4a284a207c2b11bfe48144cb437d9a72265c910893e8013002423a4355a12e0c9e19389cb1a72052c708862321220f621a1c3dd1c210c9e4e58de3064e0d0c4cc8de31322261c4cd434389160d0c1aa829714490d565128dff12660884122837c86870d0c4c3840f05260a5c1aa88b9117618bc90592d30b7e090455b82e113d21d62207cdff081e253c06b82dd0eb23e8455b926515520b2c7ed8a7e881f03ec09682cb12810df61658a1286870df41a1896b22322ac21bec293052e0a6c53b920b0b7e079c8608aac868737fc1a1894701ae078c6668099155a49941658aa31fb629da1a1c0fb06862c5c165893c8687035c9a743279bc6122c5b48b6d0cce26e456189b5137626a44838e1d090619648748e110fc60d0c07a840f0eee31cc4db837d078e38244d9850d064e01a40208bd0868726e45618e1d16d62dbc1438343265a142c40046679bc628b43338959153a2b8406b80fb0cb2120c7f68441075a2b641e38ac9086e01a433c8b67052616fc4fd46798e321c6c3998eed0cf203c42fd82411e89199e33382931192256c54f89fb01ae03ec2c985bf24822b6a464c2930ae6387422088c89be30f5c70848c98c4644fc8704667891637c44c388c91596256c54f88cb0c463fb4220806901ae2d9c1eb8bd10e3601e47768f0f0b7e0904820864f0cca199a4c3c5731c3a188c22089869be337fc21f92651be22b6c04c81e3199937c62b98a031c39272e6f889ca9c4b120c84e4ac3936a15cc4dd478586d21e124e5c9cb0b1a38724e5c9cb135a37fc0eb89d19b8a072463949ad935a38945618ae293972b4c2bb8575139526b64dc89d1053226b2712c29f054a2a724e5ca5315622dc44e54e23854a0a7c54f473fa2c21cfa6f8caf315ff052c69c4af38b1a2bca57ac0fb24952bce70e8af315fe15dc57a4de3829a34e26ecc4ef26612bde2ba857b15ed137e26984df0b11371e2b1866e9a4701a421b8f651dda348a3c2c49f0dd61c643c2923e9a6f31646b581c11b612d6669b8b5919f52bce2ba857b15e534fe15282b11a7d370694f8b8a95a737042ba857715a53706570857b15a136d69368a2c9adf35ec63781c11b81350e2bd8c989a7b019c4ea4d2b854e3b5a4f9c06900ce27ca53cca791531349617c82f71a71348e7ec8d0299bb281c1518a18806f042401b46cf848208d235ec6cf0d7a29ba490ccdd0e391cb604990fc8bf301a403589208b0f01a4035891488af0a5c2c343f58906115a01cc03907e90e8618383a084f719a413d45f386fe1cb22d7c6210bf1113e214844e88b71b0c22d451188ee14422d4c0170be516962d485a50b5e01642754413893a104a690c4a31cd9346e16981fa9a271a3c87a4be38c1e4c624b0c6bd17c504ce24e81328317188c4b040b7831602da1f9c51307e51ece3d9869482ff19b40bf4d0f854a4d72686c4a32501342614b933a99ef254414b891099bb1e247e74cd580ce000a651c2cb0fcd046673981188c173ed4305435d8c5e0d7264fc1e31f7923de8a787608743135427283a08d670c1c18488f68bb317643594bdf852e04b211dc20b1dd246b4022862708821284129864d0a7a2f7c7fc417b81ca05ec11d4bdf82162f7a627c2d10c5637fa37ccb2725fd081e14e82068137013c04d86f902ed306678d86a2951301e45e84a0180ce01a45008f37151123ae033824901e1182e08482c31831123e307843d1e6a123c75a9143060a0fec4478a4711d63ccc3054c1f8b5e460260cd32520952f7e1f0831f091a2f6e73b930297470f3c5d14bbb8c4a3bac73b8fc4974b3c343368e771dd64b0a1dcc3b900b1086627f82189747151493f4b9b838638725c5c2870b112e062178f5296e7164c90d4b71853e39725a3c29d168d090e1218a1096bb070c64c4b5b853a0a6453d43a18b4e0c241d0805896b3073c6054b579a0e27823edc54508861f6a5aac5fb0f1d2d4e129864a96a3124c82b4b4f85324ae25a5d323132113de12284f691d314ac47445678b32395c2b34b4987863eb25a3c29914092d1628186da967b49443af4b3b890e2cd61e18f7e965f091494280ee842339441084b2d8c5e0b348c44b2b9db20b1c2148fdc84f70b1c084827a9653036486947418e82441a349d13f091218343494b278b7e01647534b2597564102121c24313c12c5e14d80db0259199e333903a96074a4479392b88e27091438980ee95fb0364122829d1ebd2bb614e8fe8875717243e387c901e61ccc77083aa956b3db420c925694fb41b47f792889407188c4c3d13f22fd26168a283d892f709443668cf692ef11bc238827492df1174237869691bb0f144bc8c4311b9252e2cc8766927f0bec1738dfe923b468c3cf84b308061004792423785320a0411b44b1a51612c247cc45f08de0e6247bc3bf00b123d631186b689ef0a7421a82db09ee3b7231bc60d238513de22392ae899b3c5c25942378caa11f421a8637220e08dc3cf87a10c32186c58787330d4a427427b854f0999081e5858245040d210e16e87550eba10442008f6880db10dc036884291e70ddc23a47d582b605743ea48f197a235fc0ca8e1891df132c34a48ed886a3d8a451c8a31b6a4a840e08d6e91d716042c191431dd601147be906e91cb481c86d869491c7) (ReplayFast.packedGroup 6 0x13146d2818909ea387c63985318066311a262cd7f03aa44aa1a7cd7f225607646668c7301560d3a227c1b106850d66704835587223842131c3552242098c70e403b8076311a1aace1d13a22f441aa8c72869f2f440d88e1106870d6403c41ef9aae444a0eec5d3204506d640b8730805700ac70481ef03ba06d20f7c02b1c1239cc22741dd86a6384204dc50f234900ae04d91210055026e63981b500560d0c70e8d7f013612a45b58b6f0382371470885e5069e0f642c688e703b6471c911402b97a231cc01a81b5013612a45b58b6f089e07bc287802b098a17942c6858b03ba125c47385570ab20a1c34b83d9021e4d7c372914519e6077c6f58ddd1b4a03a405b8709019107be2278bd118e606d419f8e1d09f217cc3b687b9039237140ea8da5262e38640c7851b015614d466685c503de387a262c30b262e0d7a227cbd118e635fc0e08dc506ab07640558ccc845b02ac0ef8ccc836b06d41aa822d1c3a098c0d28078845b31cc0da822d1c3a0d562f28e10845b170c70885e90bba387c70c8bd1045a38247588343839e35fa116c51909de0d142988e8483bb04742c690dd092e46ca0dac09b09520d0a0bbc22d04ad04e610e8f92813704e404d817703ba06d42f28fec836b122c3a4807917a2040c70e81b506aa36940ea89d086ab061c6bf92a9024906d65e889d103aa07640ed8da5199a387c8a687310e4a38442f48e19171e38240b381b483bb2bfc0fd417783ee04e404d81f502ee2dac5b788e70b1a2b4c70e41778306122c12c817703ba37c49ad8b6f16d6040c1aa8df11bfe239c2c68e1d0306152470c844f1c3e076c73c827109b623f2227c5c50a32284c14e84c486ab19a474041dd9e722dac5b788e70b1a38748da810303ba05e41aa902b119e166c22787b086ab068c131cd7f0487073c63941dd96d62dbc473858d1c3a060c24584411fda07740cd81af034606b46d28e191afe2f44277804d2662171470f81db24f1077679c8dff16d62dbc473858d1c3a46d40818deb03ba33341d981df03ce34846d28e1f0cd619b410e903b1426171470c41dd9e72040c04981dd1a4219ac336903b0c9e10941df81db11fa09c20eec3a3030611bc1d882771c3e07542a78da510aa45342e287311c321c940d881a717a206d695e8d7e82ef078c0f281dd03ae333470f8da51b8a154c8a6807f04c504e609c81770136040c12182bf01c63c8c79c83a103ee06d479c8b6b16de07646e286270a8a110c32386310dda1ec46bf850b1735090e121813882ef05dc09c432792620914508417783f2378a09cc09b16d62dbc4738af28137026c0bb809b02720d5419382c91bfe07e42cf8a6b0532288a193c139048707dc0fc859f04863d820dac1b500f22f4403383268b3f2b3c0488c7286ab026c03d8138836b01e448f81b517a104e604d813902ef052469c413986aa026c708840f02ee2dac1ee87d11466443469c89310b3e37fc09c8f790e7e2afc53d82451ba63b746f58abd0ca618d475b473f8c2e29ac32d8c188b3f2d6c55f82951525103e07e827286ab0f647084177828e34e204dc09b06aa378c245874902ee085c2cf873f081e3fb479b83cb00f22f443e0806900ce28044fb89f90f7e27aa3e0c07917a21f042fc806b0b0e246c53e89188f83259c5b889448f7f455c2068dcc881f122c3a48f3700f2103c5e8895300d6245a39fc48b0e923cdc33cc07917a216462c8890900d624022cfc177249e378a2c8c067118505de0bb8c4f108219e20bbcde309161d242e1869f0b62387c4fd859102ee16442d889fb052612e42cf81f7081d167e4a98955127249c44ab45918b6227ec1498441097216442cf8905133e26ac06c8c168b3f01642d8859f0f7e149439f9047134626fc12080d918251efe4148fe910691cfe8218525269a411c2fd824105b61d6c3ae87331dda499c4e38bfb1349167e821890b0ffe243c2418525269a411c2fd824124c516462d890430c46110425c8059120e26844da89a9106226cc4dd840f01b2120c9a68e9b0bf609043c987ed1e1d103e03c89f317a105de14981e303ae077416e8ccd1b8a36943ac804f00fe154c28e8e890b3e1f043df8591040205dc81881b686ab07e404d432780d227f20dac06b12c5026e19383551bc6026c0da840f0e7e24cc512877981ae1dda39fc489189e085c3bc80d70eee206c6ff82dd025a078c3ad844908a603e40f281d703ba33343bd924d1c3e37146d28097156616542cb873f036d206e06b877725551de63bc894712a20a7c6a082dd12921d6c3af92650ef61c0c3e6883f12891de607d829716e249f416e896d12ea1d6c3af92650ef61c0c3e6883f12cd103e207844109121de451282210482092444389e311123d1a3bcc81d10362582207d043091222cc2c9840f1e6106d651a8a19013606d43bc8a39054a455c6ff861b1082085c0f181dd199a369404b81fb02ee060c1298735211237aa420c2d122a237fa3bcc48912ba25544a182a5234604bc37e87790f8e255c9328953107f15dc048923323da0e120dacfe10c4611045b78ce310da258204dc98d107e26644ce898b189e085c14c865b1a2a37fc2cb859903ae078c0ee8dc5199a36940da809a907f26342448f31208622cc2c9840f107e21044b0440f8526103a3bbc0fb17bd19e64de82d11342454c6ff440f85ba)) (q (ReplayFast.packedGroup 6 0xa7c06b812d05ba11243f2439d81563292030c061091612ac369827d0d8629bc1ce814901fa24dc3b98a290fbe1d6c3ae87331dda1f5c52987cb1e06291c08f931f142d1f7e49b82e105ba091414992cf142d1dce49b814904fa1dcc50b80d9048a0b843ad875d0ef61ccc77690551e1e294c3e58a46873b018436986c314de122c2558671094209f44ce8a951452040c50084bb0aea24dc55189cd14ba0264001806900ce291c4f387df26820c5c20e833717160e7466c837101512a8e5378a530b1a0ab254ac77701ae24da500c4ab0d860184369848b02062a543e58a01148e297449b8a9d9f1e202254aca6f0aea19c4529858d1527024460a48f384da23ca547c9710f8d2736081848b09420f0c1b68f7f07320c4418284e3139928061e1872880c3018425586d30caa09f45008149150f26e43b98dd310c2217416190fd0aea049c04980a7141e283453ec4810b320eaa53dc59922dd29de2b98e24940309f436984ab00c2219c3388441091627dc037829f120615d44ff927b238a16344e7898e93ff209441381030916128425d89cd0b1a0ab44c8406f820619542458671094209f416e8d150eb21d6c2c98e89161e1ccc0378827104a437c4c883c3139901be7d984110ce201bc098844901264274973910893ef19544fb829f132615d42cc916f0f8e1f240798b0f0e661a8484e840d257527de32a82dd1a2a1d643ad85991d121ccc4c9892d1ed615d4224909c90cf19544cc829f05ba34543ac875b0b263a2458787331f66437c2088a4f0262024c04c92e714b10186255806113ee09f40a4844110ce49ec4ff85951ba63c0c8f18a0a93ff0a4c9678b4690cf195443382991ba63c0c4018a0c90cf249450f83471e0628121faca0b07ea2832030c9f70956110413e806110c7472c4fe927b0b2a4d448f189908b2f3c9c3eb4595943a0b742b9875b0e663892030d1cb13ee12ac32a827d097627f4030935112060b7468a875b0ebe164c399870321d2264454692e7131e15be04992cc80c3472c32a89251316219c43180d705ba345409687590eb616542cb844901ee03e458787331f66427430c856f00c2000a4fed1cb0caa27e44019351132527e64c58d41143d27de25586d30caa09f44fb89b9937224ca4fbc4ab0da626649a88a2493673a244d2c9331332406c5124987858a22a2255c6cb134a1b4c4d984ab14da1b0c0a48773130e27ae1228a14930f05243b9827d05c21d743af8eed0e0627ac54a80d91e1e2bbc3e5898715f127ae3ac848b02921cb43b990fd0126029c84d8aeb15da2a3a396c7cb238a1cb43af87030eb2426c9188af0930f024439680ae895726cc4d289eb0d8629c407e8149091609f417f89f3238a12ac1228249130e0a6432d82dd0eb21d745878eed0d4610444fb8f8f1a0527de4ff8d07150d12ae0a4848b05fe27cc8e282e10eba1d7c776870313ee2aa40348f0f0162035425549f785c21d747768759161e0a6432d8f590eaa104420080f11e06397a4f9cab70cb63b747818a8e85ff0d1c17f875905ba0a4c14c89f285ff2c3c72b82ff052627ce9678a7e93d726cc4d286d304fa2b043618b0113a3196c4dccedd1e06284a4d9c6c3134a26cc4dc8a70939f01a45cc49b99372266a4e6c36d1efe0e6426f9299062214345ed8555139710747d649b984fa035c14f921b1a8204b416e85930892114c3ac875b1d121dec977924d012629449738a5a936b09f45138b71133526ce3698a6c934b1b2c49a497d921e25f424584a104fa350490d89730b260f0c1b68b49167610741438310855b15dc15646eb81f60a9424e865504fa3dac8d187190fc61bac73a909c934711fc603499fa1be3c9c94349879e0629fa4b1c73321bd254e24581491dee106c25f494197322e340e78b74927324e40e181c1192d24fe6ea8c51039e359249ccd8f039230c248fcc4b015632e248dccb7038232a2480c90116ed083624b80ff08e902f605e820c922f382c5e383451c0124065d781c1173d239e21e86090c8d0ee618383090771232600b90b69187125c8cc48bba362451c91348b9801e0ca2420c4970f831f0408e483f892e424c34b46f180021bc458c47b38c0e1eca414c50b22b5207607e91b0903735dc63581c11b79205e6b88db7038231923f6cd1118151f0609287bf81fa0532215c42b17211ee66dd913518d11ec619f83dc8857302c0558ca0845f08bc215440b8c46102c820474f88be400a39fd04303ca3cc2212cc9f1f5a1094853468d873e2612335c043023918c65d78bcb03922dda0c8c245125506160c28c0f1b2d06160c28187032235aa0c2cb9f030a2ef22fbc2d103e517ce7058d75032a2f1a2cfd2a905ee047211cc59f047117766648bf3039e32a22e9c1cf18c9167e2cf8189031e2e7a2cfcd771792061c6cf459b87c21a3228fce0d1aea073c63444db89b6147a225c44b01324bba262c4a70e9d0d667da813c86ab3ed40a2421584de17dc10a434f84a64002131c62704ad08b609d814c8193146428e8d9e813703a4064402b84c600ac1aa802b06f208b4131834f01362f4498b8e1903c20d646d2434f9afe31cc1a7912886b300c4704434f83b608b6015837904c60d3c04d8bd1098a38641168da500620d62116c263069e026c5e8822d18e5131698b834f9afe0d3c66681d922550d3e6bf834f1c32) (ReplayFast.packedGroup 6 0x2b944a58ada882312ec15642ff8d960bfa1fac3b314f21d9a1d9c7911d16145a1acc48b02921f2c1ac42ff8dae07cc51b42d98d8629ba0f9c6c303e609f417f82d9076324dc4ce877914510b6636982d90ce20ec42c681f3076629bc529910915250ece36982d90ce207cc25d8aa3076307cc49b82d90ce21b4c4e683b105fe07cc030805f04fa267452e80d70aea026428b86fd0dfe3a24228873320e6112433d42ff87620b6417f8061091605241ac87cb03e609f45148a530b2e1f7a1d8c6d303e629ba17fc48b03e61b4c16c814900c20d643e586710b1a2bdc0a4848b238a1f2c07e8061094244843a342d983e61b2c5384235a1fe14da0f9c6cb046a07cc16c82ff124a4d4448142ff85b21b4c11a81f304fa0bfc3bc806100be195413e82ff0532210c12482411dba110424584a1131226644c1862713fa218c16e84bb1a2a1d6c0bc85930e66180c53b87c313222a341b6839c85ff1104245827d13160a7c51283a710c612ac2ca836d0976395216cc23503e626d211ac23500c2122c0a48359202647143e5827d05b2374c80883f485b319544dc42358292122c0308359202647140f9827d126a08d417f89f2846b274456041f383e608d436982d904fa10420f9c2d912060ecc12086d30dae122c2978729046a195416c8103094209f476e898903e60ec2297c2350da60b6413e852f08230a7c32a92870eb22c3c20886a28a5f08d436982d904fa0ec44ff8998876708d432a86d305b209f41d9829f0eaa1046208812d10cd0ece11a865525ba0ecc25ac9630eb50ece11a86d305b209f41d889cd13210ec64fb8998846b1b4c16c806100be09f44cd8a6d053e350411a8a5b139a294216cc48b00c209f40a4835920260b640a48655150d0b660a4806109160d6480992f704fa29b416c89eb12690b661d8872d05b10ec614e8a14874f27e4512405380a6015c73f435981fa0d6400d935486b303f49aa88c9001a00640288358873b3ffc1cc423581220b7438280b2823f409c3e340618fca1b2c361811f0e4e1b4c11a84bb00c216341568a2c825f28e474e8445025d047e39386d3046a045408881490976122c08f806104fa1554120852f073a046477481fb0c72416a1ceca3704770e9c51c42358d86018439386d3146a0184393823509161b4c25088a3051a1ca451c8a37096a34741ce42358d960184393823b09161b4c13e8ad30b1a08d45708ad10d862b8c71287eb0efe203456c91c512b2273c56442358d861c9c3698061023e122c11d87290ace471432841f383f64a8c15e902b046a1084133826908ea0ec41d981f28ca3249c5168a2b012219422b3c58d15a60f5c3ba8241242a07ec2a4852f1d7a437482d4445a48a159c74e86a50ff2131c22289b720362a62222ca190f22263211dc72700c21b4c51a86cb0e4e1b4c03086c30916110493d84a1047628e451b839d8aea0a44081827d074e280451785991a32353211dc0610e4e1b0c365844124f61dd43e5823b15ca2b2c4dd8adb00d2252a11dc0610e4e1b0c365844124f6122c13e87750a5e0a4408187cb04760e9c566839d137908ee36587270da6047c148844124f60164120811903f640ac82d82bd01ca18e4999823a874f19542ba856722de1f1c3e480f3161e1ccc350909d081a111424083a715a914be51c8a2f0a5e28da3bac95d12b6241c4ab8a7b0b322a3a297c65514f61f1c587909b10b202644d0412f95ca26ec0978ada80db14bc3ba806c823f1b0c08f87e580c21b4c132c7271469047e39382650292047c03088a325ee095c0d190fd03b2079c05380930fca15a451c85670b921f1c84d8a2e8fcb43f405387e5127224fa3f2c5671471099636582648e8f1a7459988f28acf1664517426580c21c9c08f86d30c76122c13e82650976044408a8ee90e8e15a42c685551472159c1298927131a1f9466a89f48fcb28bc04c8a3114fa28ba2b3c8d70ace28ba3a3c11f0e4e1b4c030864104ca12ec24582ad052228e40fd82530fca235c2b38a2f139a1d1c4aa8f05158d235e4c682a7140d1f965698575166a2b944dd8adb152a04ba132c48b0e5209942c687cb07862afa1ceca9d15b90996245872904ca07ec0d187e512820e7460a47e583b21a72132cad30aea26ec3f2895a823f047c25d87270da6228c14681031585047e45186d3051a122c394811f04ca040c25088d70b1a0e3459848a38d96228a46bc1d711ad228e39382908fcb1f2c1e18acb0e162b6a08fc7270916018436984a10fca03f44a98ef7096a10842148abd051a2ab40a4833d1dee272c14688cb0292122c04e81d901fa047c451815700863ed255ec7e50e4e018451c92cf0292337469447e58e4e01843f2828d15791f963f2811109761c9c3698ac383f6122c36984a115862d845df8c5d23762e2c055850f197e077c0d94ac380c21c9c6f78575146d2af651c8e9d1bd92a162e0916515091f9669487270fca018451c828d0e4e01843698abd0b1a1f2c4e68abf931a28ac517870b124d2af60fd828d25362a543f3826711ad2ab68dd8fc917152a564dd82a7150528061f08dc08fcb1c9c0308a008b8317043f24a01931a286451c82a51a51272e2ba8dda820f037408342eb85d6406a3f2d153134104b62ba9287025a1124921477393921de4555455589420db459a83110aaa272c14344ab8caa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ec048928c84773a1c2938e870f421dec82a4211859a0ad2074c5b1078a1092042c2f31a3d01be0148d4e80a71c9c029405b812202641b480af0f021bf42248efa80a703a4037805b00a602147f690431eb649d2042c0e900de122c02d805324ca3cc41498211010a0f4402c887b12c1021602c8085104a2582108c05910ee258208cc5bf248d04460d6864e81d301bc9828290819708ec515406f8e4e01ba04dcf23042101be0378119013628e4146844100a648e413e80cb126e18ac4ce8a29142e3b0412282e881970d94029844124720a3408a83fb14ca02447df805b0196189c0488053088203a44bf857703f64d6c129896716aa192a074c62701221104029805b03f64d6c129882b148e193c034830d22d62de2065c6271f7e11047a183cb1e6e20ac1bd85f900f22de43c5837d061a12ac57d409b823219c41b2811502220a34220805324721224037805b0942024404d82ff0b8615dc07485c105a22c745ff8c7b0d1e43941438c7d041e162c62b850d019631d2074c5770b8602447df844100a6085c31381fb2546060c129864b0c9e1a3c8b5931718022df46308c3f185e03a412542ff87f63efc51a8f430796249c4c68a2b071628ba04dc11900de02441b28115051a11040299239074e18ac17f402d805a026a1d3c0910882016c0298627074e170c2bb8c9903f61a3c5a943a787f63efc1d383ad125e26545308a3f07961e1c52a43ad81220eb45218933134a3a2c99e43ad87963cdc1d68913125a0ec449443ad88fe10c41fa865b07f2342407d83ad13b90fe62c88993169619144c743f5943e262c3c38a1a874f0fec7df8f43078e4d6c530899912660e9c68489e287a302647d086fd24610ec6217806b13450e2e034832f0132039c5c08a9a86f72aac37989c9254a03ec861411980de04641c5434986f60d221c5c05b0b1a014c1ac8091193215dc53641198522014c7f683cb0882122c260811100b612841c583e1023223cc0488c3318a617945ae438b80a60e2c2f2835887170f2c029874900b612840488b2111e617946298c99038630cc758884719050d660488d4285ff0b4463f41f383122eb2037c06f0882016c029827d03e648e4146895512da242c5b8894683e701bc220805b00a609f491c828d145a26443bc8a1c80df016c49581f304fa014c02d844114a228b47f6923905fe0f2c52980532472016c527899126a20a7c0378a1c85ff294c32a8edd147626445248555141507ce029805b14a228b4245874924ca016c529844100a648e402d8411149d01b625a92dc80b71c9c02d892700b609f417f8359051a01b497a838b07620f4440a81f287a3410c2c98f310526188c97a844100da014c13e809913d21d6437e87c705ae02bc12084090a56171c0e481cf03e6006400f815702b602a465343b1a5ea1ffc0f9c4410c46014c32e869320860d940888fed00da01642509025164e3b141f281f287170e2c488890d101e24121acc05b05fe0d640298fed078609f41d883d107ea03ec14b927d12590fd631180591292202c4f4875905c20b7412082930cf90f4602984412472240a1d8c05b05fe145c1ac438b871625d45b889488717350404c8cf7238225421acc053088248e47f683c30b860d64208893686b3014c24384c1022248e44be898085ff016c23b893280db121c02984a100d904be16585d880b70bfc02d83d100a6396c7f68441078604bc1468a2b06b201a44c68a2f0b860fd2097c05308823fb41e182ff00b6396c515812f06b3188c4c6823b895628ba097c0531cb60f4402d82ff1fda0f0c2208a2b00d211440978053090e130408885c3094209f42ba823b07160464500826d0de901b61e1836d06ea130c20a81110d0e2cd202dc2ff07a20fe41d8862300a63fb41e1827d00da1de420c8359143e016c506406d80a63fb41e1805904fa145c4c9898b104a01844c492d3248e094c2c9806d1305145e02985608763014c7f683c30b8609f428b828d0a5e1de41d383b08a5f0ec44c589932396196c401451780a63fb41e1844104fa145c20c852f0822297450b85558c4e12aa297ca711a82296a28bc0531fda0f0c4cd841113390fe61e882ff07f2014c72d827d0a2e1de42b08a1a8a2f014c72d898e87f3014c7f683c31cb609f41fc828d0ee6145c3bc8d411549145e4e0880f13550fe60298e5b1fda0f0c4c783f9148e104613e89f687f32bbc6a08aea8717014c25087bd223a10e4088811510a20e2c1fc43d187a2104417f80531fda0f0c31184411cb6290c4cc8a5909571c2c75686be8833035c14d8c1687a3014c20883d11cce106455a84459d220a421acc09913d20d62208c47714de11dc17f8411135a28d413e89b31d99104623b82ff04fa0a3451a886714d90dbe3158a8486b31bf496642ff80a64bc20f9c38d0d0d018612280d9052a304a02bc0571cf5014e02981f30dae249a02ac0c31a0628aa029c0530da60bfc33881f30dae28b451a85730b1a2a4c2c6841080a70bfc338848b0dae018425083590d86110422283e10f8a0c7c25580771fee006400d805500a63bac31986270c420dbc774811310a2157c5dd8dc70bed1116361806106b21b4c0f986d714621b5c0f982ff131a122c1ef8481146a28e428b844514320f0c375451784fa1b5c0f982ff0ce2273411d44ab829e04543e544519376) (ReplayFast.packedGroup 6 0xc16334862306090e86094839789520dfe0a691468553040c51a82a904a20a242a6837f0cc625ec24b86cd04ee145c032863705150dfe51a89330a9a0a2423c842d14da441c183c7ab0e0e0c1c184c1f513c50c1e03385af018604740328a4f012202ca182d30b25922962116c0152086188c35c865d1d86409425a8ec5227e2c9a0f7c1cb1ac105d600a8695105212242208520815b0bcc178864480ef0a0c15a4059850a130a012c1ef1f61008635582fb0ddd006e07e81490ee5005600a8885004a0ee402c4015804a0e84012854b004202b445f880700d205d423e84a9002a006c03b8059060a05344198b95172e16bc1e280c3231a4612056c22d004212a400a801b004a152c03b880709ba02b41d0814d246e20da056c807086a05d4116910709ba1eac38380250a9600841d0805906120c1c2ed80930952005400d8077060a053441b80690ece3c140568b95107217841bf8b98845b05d411680250a96201c02c8309060e236c89e87ab0e0e0e5c2b785da872f008411680250a96236c40384a9002a006c03b85ad246d08b60ba847d0952005400d80250a9601dc403802100b2139427484d50d82307c2d286690d6627ec0498293045a39043cf8e8925de138491b8837115e04fc5f0889a82eb05d42548025072e005400d854b00ee201c02c8305076e450c80e86c92306208c46d43b7802a006c012854b00ee201c01084e509d2135447f88d90d82169491b86b3045a27ea1cbc059060a0c1c4bc83f111fd05d600a801b004a152c03b8059060a05d44bc83c50fde0edc2e8839682eb4b5443c8175004a163c1d0883a8b1f201c2548015003600942a5807700420c142c78069061a2e542d6c3a10299163e01288750a97016418287da89c30e844194175900e10d4012802109ba232c8c788c122261e7c744901b02ea22b226ec435053e150c5a087f90d4a164c3598093109a12ca1dcc48b2619089e32a85ac804b0084438822700a62214444880709ca089c02984d509c2008401291ff04fa005400d8e450f421eac399876326d60b8416e8241048a2204424886108f2189c1dc8589052218544468ebd0aea04bc84e8077242a164c4488ed902990ee614981751e6221a414c8890844f138426a82270b12162c01280210ede47fc420422789aa00542a5411b8fa20532012c021060a005427084d5228616248c6910b0682194427084d50b120164251830900a60a4408d8669030209b436c91b50de90086113802105e2163a010c01b004a008400a862922e6089c27084d509ba0ee42f4858903ea05a434e44dd8036009401080150c5245cc113805909460c1427084e509aa1374337863302360bb4179918d0c2a1922319c01509c213540fa81690dde07e42c44629844e0a242c7c305002a0c2427084d503ea05a4328858f0b1212542f283988a970d0432844dd95720162113c175092e0a3c366830522860054012802109aa006c80c877523fe0d0478982e71e6213740fa80750c6622444408869100e212415282271031137602c83050612138426e84d5000a177c31483c103ea152a3bac305228647fc08e477380a64052328c65102bd0ee61dc81e7076d1dbe02c830506124d0a3b5c2851ba51d9e02c83c50b660eda105c2530415133624882258cba1ae47f14155886a13320a8c15102aa08921d7c593075d165e0a380fd21ce01643b744198b2e44ea105c20b23d610623aac249085a11e425787ab0ec60a7416f47478952053224fc42d08f2127a3a0c48b00a6440a396c655040d037606e841106791c1618286cd18862f8a379cce10ce6337a375c6bf05c11b8e47b82e08db7091416f43f980d20fe489d43b582c238fc1da46d78372182a35fc7590ec203cc7638d828d574a743558d91038e359a355c1bf039a375a350c4bb10a517ce47885eb0be51a4e13f89d48d1f2d7c5a146878d0e2fbc0e88cae8d0f07340e58bf68cfb19f40e681cb182919f660181d11a0119b668891270fd919460ed81d90d6519166828d4f039e306a319c825104e009a315c45d252d17d62fa8eff041d188652c92651485145e3668649119e3bf48598516818f031c06286e28a0b29c450a83ed1335127e2b9850522250efe24f8af516cd0d5629e92f886770d54213833b0f510d5673283bf08e20d521b5c625088645da18ec07924320dac18e45f988f6292a2fbc43500ce3e522e5d1311bc108be829822e86730cd419c83d68b8f32643398c9c8b8347bc2e545af886a035c7848e408b2f348c3d145958bf60ba22b3c98b13120ec44ce455f94de3c545094555909e3e74355452f85da3492083c2b7020d086e6968d270436342a293cb7f18c6065c64a451788861b6a104c0671179041610481048a230a5c95c4425884a2c32261c0531bbd08361f3820c8983188447343a189d20e8225ac65f0b5d123e0298f8288ff128c5d24451883e2eea21dc5110f5d10be364848e884b463c46e416d82da344a1b1c363206d106681d864c8823029c02c9048881319b483a43f990ae1e8a1fac29f07150df614f837c87632e147ac43ad812642d21d3cc53039e359a1c5c2dd06fb1d6421d8e89161e112422391a086f719dc2fd8f3a86d309148b8408382b6020c3d442ff88f215d43b58e4a85d311f43a042b588fa0ad2097d3091c950466097811900b10ad677287928497)) (q (ReplayFast.packedGroup 6 0xac640282b102fe035c6a0887b078e21cc7a0824126660af443282cb84fe1de2158c48b08ee0ee47e083d310ee21ec402878710e50a8e42e822d104a3abc402422d900a3c0c42e82070caa4bd4445421b911e056c0ae888300a60a4c138816b043622ac15182a5112e3c0c418421b82b60574029829304e20a7c14e8299105a3c0c449416b845a0bcc00a84e3004608b41768013003e135c27382e302d62174178815902ba086a132c663258108b63ea886504ca209411682b90562223c42e861d22ae2012116c265104a1f5443281f909c6056c0ab84d702ba08b416582a504ba09844478d691e62070c2c48dac8597099441287d510ca07e40bf84e309ae0b2c44585890aea47ca165d097111e24743938882845b099441287d510ca07e40bf815b045a222c84b888f054a247444186d11b95099615b87d510ca056c0ae8147069508b6271815b09ae19c48c3417f82fe0c1c4cc417f926608b41828a3504ca05fa116c305146a08b4533848b059629bc14f82d91486499472d8a5907a2293a16cc309045a299c2208305146a035c1658a6f053e10dc16c8a4f06ea112c52c42d980d20b64536822d14ce035c0298887061a1c6438d878d1eca3bb43be8f0f14c2090442785fb02e90c3616c8a6d060a28d41658a6f053e04a44d28f6b1dce422c78f844908a617ec5308569061a3ee4427430985b229b41828a35045a299c220817f02520b2c53786170802103430e83311426290c2558a5906ea293c18480690ee21c44777877d14c10b661828a35045a299c220817f059629bc14f865505b2185c200840d080e18745098331148601a42558a5906ea0af45278a250906343c14091a3077e1ccc712877106910cc61828a3501ae08b4533848b059629bc14f92651cb629648ee8a4e85b30b2c5378305146a05fc1168a6709160a7c7d991570ff2289426382bd25de284c04c8f010c410b2e1168a670d8611043939239126628d44cc801502fe08b45338887058a0b2c5128a13048a479c5369025091d09961168a6704ca1b2c5364265845a299c16c893304ca28d2184ce89057a2692132c69f0caa099415e8fab144909965378207142508be081848b00a604920bfc30914de05fc536829f04c905fe1168a670d9600541848a6f053e08b4533893301ae04a42458053110e08bc34c8f1f0d2a194c3308a25134a1c6c39087fb0882183c30684cb14c205fc1ef84311a120cc44f1422f861229bc14f822d14ce014c11785850a16293c773809107422892117c015061229bc14f822d14ce24cc06b812900a6221c0bf834d0d0a1104303860f14c210c41f6810304ea3f9c275822f0e223e8452c837524b908be1168a670882128447589e306aa0904129822f1e1e0cd452143ed802a08b453389330252035c1848a6f02fe0d343078a6108620f7c3038441053e014c4438a25134a196c684871b0e42278c3fd83311c9e293c04883a184fe3192198c3550a7a09041298a130c3a0cc4209434d802a24cc1168a670916014c4438ee70d2e26947b3871b1dda11043258647048214ec7878a4282ff185c0bf8ee722ae28920bfc015083e0a7c1168a6700a6128444386271dd618d4509817f048a289413f8de4861300541168a6700a6221c34f83090d7a123c6df8f9b1e9a39a2184c30914da09961329286861308b45338297260a2892132c22d14ce014c1328293060a28d41848a6f069a05244cc829b052e284c512926b03b6487a1a6c265060a28d41848a6f052608b43f48a66861308b4533829d053e284c7818998860b08b43938a6684cb08b4533848b04ca014c3ac8e890582266449990791ed50b062458053029243da132c22d14ce09944998015045a299c061875d1dda1d645878e89110e0c14120824514260c1c4cc80d716ce3dac9778a2508aa0b0453786a70d46164c20080ed012608b453380690132290c7308a58860f08b400d8a66860b030c1168a67060a2894183930514dd0c1e512822d14ce0c244cc92f7060d0c263ae8eed0eb22c3c7448f6b1fca391a183c69f0eb22c3c1168a671426157c81e899925ea29b2182c22d14ce1d647448ec100362662157c4a50cba125c1f0860f0fea4d2414383f6845b08b453782af13320c1451a8933060e289414c865b040e284c07187d10592341c8918a5913c6024c12486bf05bd0c1e1828a35045a29bc157899901fa24cc21a82c3060e284c14e84f701b2081c30e824504fa111c32984af04ea3b7c3cf4307845a29bc1578999126610d46838f2313c6024c154c0670d8d08b6499822d13320b3c7d78a6d13da1eac38382a91426038c6839123075a278a154c22d13323ebc5368305146a27b43d587631266091496e422d860a28d449988870552035c512872f052e3a2499b879f14da392c7988a6105960fec21e822c860b0c144cc8307206629b2183c305133222944998435220e0c1c3d1430592660c141548a25142640c438d83079dda2f64184430592660aa45128435055e29bc7908a6d220e1e7c744879115722962157c2a9144a0abc4098a34855f0aa45128667055e0aa4512834d22a90abe1548a2522b229b2154c305060e0abc53782a907da284a154c2d323a60aa45304307860a0a24536847d074224cc1838e4087db0fb449943a18a9a0c1651a83a114da11f41db830514dd0ede1be829f250d) (ReplayFast.packedGroup 6 0xda4134854d0b4a16b63b589228b4b0da4134828d0a9a195413e84f722e20bfc50982490acf07dc4e9454d84fa24d427b8a1486d30a3413e812f126a0da450a426984fa24dc1b48a16825f0b1c311905d1fe61b04097425184fa283c144828d1462298c2b3892e82e301dc13e82bf04a20a241468a3114c624bc97687ab0ec64b749b5824102e2277a128c0771e46024c0718251051209a4493412f82fe164c09742699c961eac383902b216a275a128c0770c4e392c3d5876304fa0b841208f7504d2038c15f823d1e46024c14682510a9a07c47fe454d8c4e1d8c13e82e10482038c15f823d126e4dac0bc89e684a3392c3d5876304fa0b8412087a10e6611e43138171087609442a68913095a24a22a6c7070ec609f49b592cd13b110ee4f282491269094623c827d0caa10ec17f817e82e3038c7cc407780ee014c0a685ad133626344cb890325da1e943e687ab0ec61e84399843508fa153413e829126d64b74830898304820a4c0b8899d213a1f9c133802882e349dc2d2926a80ef153402989970b5a09443138903086a0a244c5899b08fa4b94257807702fe1e8c2fd909f0daa3d94776898f02e2192403488e9132917460fc817e8b5b0a3c2d645b588f241822d6c9030a9a16b43d3899c8b5b263413e85ad0f561d8c14691cb05b916b60298997086a392c257899508f6264404a913b131d1536029899704fa262448184350a9a263412285ad13360a34264871317ba030c1fd89948b5b262413e8053132e240c2a6898d0acf091479f92ec8a9b014c4cb828f0a9a266c23e8903086a159a2a6c28f1336014c4cb8903086a15344c588fb25ca05fa2d2c93b02fd159e14485668b1f3dbc14845358cc60a34462418f89de146c0c785348213042416190f08b0b014c1938a328a0b141449a456f81fa46da2afc4952031157686288e2890b1b2c3de848500a60fec307914302b21a54022866107220fdc837454b80a6310c30991ac8a830d9c2378f55070d14fe0fa83e284531d3414e82288a7b09fc3bb453b857a4842292c4d70c99148613f8b708a3f052c45d43e38dda0f8a28bc91500d62512275cbd1176a07145bf44e9a44623821f1c28f0466447c27483e305f61c32274d11f1139082e2198928802b005410544e7802a1b5a272c0150c15029600a80a48677005419d4107802a041a041c0150105131600a84c489c700545924451802a114223fc01508fd138600a88ee89bb005446644d7802a3baa26ac015113100de00a8036899700542ec44c7802a16d2261c0151eb9123e00a853e891b00545f6444b802a3032209c0151d55101e00a8fb4880700549a943f3802a14920c5c01503150fc600a85d687db00547e943bf802a15021d3c01524490e8600a8f7a871300547cb434d802a1eea1a5c0152075042e00a810a824f00540934349802a4092198c0151ecd0c3600a84ca861300545d54307802a39ba182c0151c9d0be600a84ea804f005401341c38dea4bac0e183a685eb0be489242f185062752177c4d725290b06160851e85db382c0e88c8485830b040e681d118550b960ed815e85c709f484e884b1451021604281a183ea447a042c1a109be433c17980850ab609ae7658648834308b424681a1241220f42c48e730ab602120d0c22d091a0bcc91781a1087a4a7c50085890ab61a3a0d0d22f04d6021617982f1183634140e080848013068400442d99aca072c6284243848635fc61981d11b21090e16c82431c390b660e682d885b7021c8db42d983963262160cd8b0396321a158c67d16b1099669981d1182108fe00a82f5051e0bbc17280130d6227ec2ae866507e62254468422d87120a3c0bf9109118d086e6e48aaf0aea2ac20b5c1f507c505660298eb8804700548a1860f087a004c21480e31e7602f4278864704ae12d429e8b511ff1004e0b5886d100a086c0ac88650046223c14c8013045a20941be80fb0be2222c16f8241210e11e443f91570c2e1b247c4422d82b2219411f802382b221941168265104a008c42e8805052a091413f82da84cb0564432801304ca115c44542659eb6086a116c15910ca09944128297045909960ac88650436004c011885d100a2f8479e888a845b004c3b08543100905660818159045a223a0acc01302b2222c13283b7104909ee13e88a684cb0564445801302b6057413d888f100a195421a91070f3e1eac58787631616217415f933304824b7210dc21b050a099210dc17f04362194132801305b22094160888f053e0ac216cc21b10ca0994009815b02ba09ec4478805086a13dc883885d0f560af4999876304820b82158c47d05610b06081847d02b605744548293056304b42019060845b056c0ae89868437086c44582b1002620145f0822c8563004c412829704ca0abe23e828109610996445821b8436099439f8013111e2474412426584361cfc11fc88f047e08b6116885c847f201432d8206845b038c31382c9254d089679f84b2843705644324113892e1ae41fd822502260aba0acc28d04c9004e0098882804718bc0ac815d059a038c11f401384361cfc10d86c30436014c011822d100a222c00988251f562192011c6692581004e01180130582052445a421b82d6086c43642a38bca057a116c16b10d9086e441821b111e08b44128053054620141588fbf11163eac43282bd2209))) (q (q (ReplayFast.packedGroup 6 0x17440088a19051e289c00a847d0aea0b8c3f58ec71c822492011c01300ee165c0974015802228641478a2708fa09f415c86c511f61ac4492817f0ca610d42ba92de8023008c008807704fa005422b8779126900560118029144e0054008807704fa0b741be8a710c464c2c4d38a5a8053005413e88f705b900560088077052e008c13e80150992289c0148253017d00a60088077002a4ab42648293005216fc226866500460a5c513862704fa037c0bc80bf93aa24949768bb926d500a60088015099201dc9568023052e289c313829304fa27b43d58763017e00a4226866501be05e44ea936b124902fe0118a2704fa09043714029802a004403b8297075e287a00ac01100ee0a7c14d8023002a285c50a86231ede4bfc985817f0b2607a45064015802201dc14f8293002a24dc0118a7105a609f497687a10f561ccc3b1936b13ce40ac129802903ee05fa014c05304fa170c2ba86d906f500563138023002201dc13e8f6f25fe4c2c0bf85930b6e005449a8a5b086a0ffc8eb84b30b9229443d5821f0ec600a417081eb04ce1b3a00ac627002609f423e857503d224b472087a10f561ccc3b1867726d617ec00a89dc80470a34008807700460a4c79892ac8047008c008807704fa0b743b08ec70a86392c497402380460a34008807704fa044c95682dd0ec20df42a1893680470b4c01180b3802612342478627012b07dc12b4023892e008c965801100ee0a3433882730046407413e80bf002201dc011901d0bf2421c532842d14a6024488985b304961eac049870703ee3ca405989e700d6291a011cf5b004617e40088671051a09cc03b827d012a02fe1c58a28812b0044338828d04e601dc13e80fb256d008e00880770046025453289b114a902560088671051a09cc0f8402380261aea008c129025e10f4008862309220b4c00982cf1f5e049c08a8ed50c22182437c8290802304a40978023126e02fc492829904f60042011c43d00224bb43d0873300460fa405f827d09ee4ba42fd818b10be216c11b8a048047004421a80bf01fa09f451482b517c217ec50b813d1d410046094827d002224dc538812f086a183c8a183fb0616030c20c8b2f148e10bc50b8ebd1a35004605f8011126a249414c8129025e02fc49292b90ec23b1c89d8e87125202544954011825204bc05f827d09ee10d4011847b095e1eac3b180dd020a289c2a680111a0e10ea082c01307f6045406780d1020903760718b4f1409008e13e84f7017e03f425382d3002609b424880dd0836038c070854d1416100c0b8837100461a0c428426d825204ba06ec43d04fa13dc07e80dd14a2282c1fd813d822a403a06ec1710026037408a80cf020b104409e40dd892210d425383fb2316053c2a6830b148a189c89d80690b361e8c1969008817f03f4253812900260a3416680dd126a29c4528812f0a9a125418f83e1087a038c31382bf08fe22848c5814f0616291405f8fd507f1037616680fd094e04a400980dd126e294c097843525da125418f83e1087a1e8c228826d02e23d94329847506e2101c262832d1c9a04548c5814f06163a5452340dd82521954097843d04da24ac0b880fd00260b0c2d680dd09aa0454082426d88fa004c13e843525da0ba43d085fb0e663a8433d8115019e0344014826d09cd0b36146823b126a29c421a854d1e46024c125427380ee0a7c14b84c914523f7c51342698026165c493843504fa11f432a91070f420ba439985fb213a09a450390f90526049c2bd81150b7a28b2134c5fb0317124407e900f022a10f476a417181a2126a097c077025e09440b88269124e24bc492828f056611e449a892325ca062a134c17101fa09a413980e3056628e416681450126082498789d684e709a40b8827314720aee1678f31052109ce128826900260a3c0a3827314520aec36286230b3a0ea48758edb00de136c89f830884e70adc0a3828f04fa0ea47248029017a4b8c88b86c514e109a60b88269144228c414782b326960bfc507426982e209441348273056603f416480e3028a024c1048d0713ad09a623c817104fa0bfc50c828f028e392c51387a10e6609a484e42ff84a20ec2139c27d140e28141478147142a4b8c134c3a9005105c6128827d02e209a413984f7140a283c14c85b484e709a40b8825101fa014c13e82ff08f2392c3d187ab1eca1d8c1b48a17140a188c7d7807b04e628540bf8a0d25c60ad42918ae926d615a42fd8a0b0482274c24a8ebb14120e6c034832f21dd0da623c827d048a2ba217fc26902e2283c5108a6517c23ebc531426982e2248c4928295125e07c623c827d0961062e1d8817f00f624da0b8c1710c4e038c12880fd002609f4134892f08f2392c68382c90f56244c0a287630126418417084ad053209044948937047a110c44f81f1126a062c32c82fe84d305c412880fd04d2392c3d5870708f2038c13e906122e20a4c14c8249028a024c96680e30c4e090411e801304fa341c0f889e713b23ff444f84430316194c21d82ff8b2a1f72134c0e304fa1f4468382c914aa277c0a2824901261baa128c42d086a24ba0b8c0fd1442392c3d58707124a038c68382c913aa0eb40a2412f80ee05c41288269051a0a2451b82ff025e28e217fc28d051228dc32a8a07124e10b413e8e4b05fe1e8c0bf8eed048e07dc4eb4269851a) (ReplayFast.packedGroup 6 0x9fc4824105844604144c186d30446122c3a4810501ba164403c824917822e741dc8be5096e17a42f28be71336122c3a4807916220b4c02984a104ae08c40be81f3174d041614f83b9020a02649778e890eb2047c12482de823f0a7c1dc81050da6122c3a48441023e2762082c2231326277406b829f04920b7c78e87590eba11545878eed0d46100447540dd8caa03740828115853e267a082c0530da6088c24587490229037624586d30e92041422083b90caa11dc029812b053e0374093896901263e8458486fd127a428c2a389188257088c23b8990824f195414f80dd12d202646668b0919a60a0449e82bd128d037614f80691e02047c545854701b9047e21b80d709560cbc04c86170265045614281f70cf1044e1e585b30165041611184770772263c494829f01ae28f404c81310e3a1c843c487fb14763e8c2068fb280bb017401340dd850a2a22063cbd117d619cc5f440bd9f860492059c3bd0776105c856407f8aa601fc0db40af83523022042c28526d502066998c11039633fa02bc487067e0db41e18f05073a014402b407781c602f2030c3930fc101260248306804707640eb833c802b02447a840118c464172003c01100a624c4011817f0022014c0038997002a28cc03b8a110536161406b827d0442288c146812d14d1008e0088053000e265c00a8a3300ee161413e8023051a0182011c01100a6001c4cb8015146601dc508829b0b0a29a40408a6b0caa008a040c0150b1d01de0088053000e265c06b8015146609f43bc8a23051a29a403b8a6b053e195468a82dd025a164c3ac875b02fe3a2439992ef21be024c5268f110132295a03bc0530022001c4cb8015146609f43bc8a23051a29a493b817f24d6164c2df8a5712e21ff2030c2211445001e0298011000e4d640298011002a28cc0408a6904fa01840bf80771446203c7d78a6a8103005403b8671052101de029801100c205fc003809304fa0a34534857500de29ac33482c70c461adc2c9916f075641143e3406f823e29ea030c07b0022014c00a8a3300c228442c28a6b053a01bc511865b004501be0088053002a28cc146876b14d1018600880531a0e278400a8a331262019c1248007012609f459e82e080ab077c11e40078022014c00a8a331262001c2c2824916ad001e0088053000e3e3450840238022014c00a8a3304fa1d2c5354007802a008c14880071e7a09f40088053002a28cc498802314460a5416b875f0e061d64587806114820a4406c800714d6127430e865b07921aa452b80b30b26297c2f683df086229343168091074a02ba011c0070022014c00a8a3304fa0a347918a691422374c53585b11655001e0088053002a28cc498817f1f1a284406c858504fa001c0118a23052a0b5c3ad875d0e663bb403740238022014c00a8a3302fe3e34508858504fa0a340118a68800f0044029893100aa288c7c68a1101b2001a02ac01100a60054519817f04fa0a347918a691422008e6e992dd14d61d7c59587cd1275001e02980111f1a28440088053002a28cc498806713c201a45208063052a01dc003801100a60054519893100d229040bf809100aa2932003c01100a60054519893100ce27840348a410a9209f414a82d70ebe1c0c057802318be004402980151262019c4f080691482152403184a70046068c0cd8c2d187a001c62381e51921001e27d84ff191e324c0b68006804709f40088053002a28cc14a82d70eb61d0c3ac8ecf004613d427781d280470044029801514660a54040893100ce01a429b85511eae008a040c61f0a3608aa03bc0770a9202140558c790346066c61380811871021666881a3033632ac65a808189ea46f428d823480ef32f40558c5a80df014c0088015146624c47878a4101d603c4061843114be0fec0a78a690fae293202ace6314ae0d1c011c2cf14d50056029801103f20a3c0118a6880230154008806f1472020451b801500ee09a4097401580aa00440408a3708fa02fc00a801100aa040c0408a3708fa01bc51c827d0f3e1e8478a8733140e4274101857b0aea17ec516817f043e12543f889d7124e019c7c785ae81030a3400a406f802a3dbc0bf801100aa188c00a828d146e4bfc985859303d228ba02ac2890029008e147827d02fe15d42978085118d005600a802300de01540088a39054a004406f892680ab01bc0118015002209f406e86c10d7205fc51b8055146210b42918a2d092a249c008827d085a148c51683df08fa21ac43780fb01ae3904971879f0ad215ac744906b02560d9c040839f06163edc9078097018e0c0a02ac47d002209f421e8927086a035c7208523056a1e8c51685fb1dda3b4402a8ea081bb01bc011812900a605340378023002203747988abb0526269c51740df886a253206ec0dd02fe188c0378023002a0044009827d146e11f44938435266e390429192e305261e8451685690d62132c3c684950e9e4744278830b01860fbc51840dd8c461114037c1f900dd02b655c8a5a80df08b4147827d01ba01bc297808480df1b1424a80ad047e01ba06ec28f0046037404282f3045a1254032806e81bb09f4297406f815a01bc014ce731d2e0e7a011c077002a00440118291057600a451c40bf9c82249a014c01100ee249c07e8013025e39141fd80d10f3e033c26a8b0f1eb2281a00ac0111432)) (q (ReplayFast.packedGroup 6 0x28600a8085131a027451b847d210e2864081869f13da1e843bd80a3145a02848e483672641028e03283c51a91028600a8a2b146e11f44c680070e8e02842488121124e030c03485ae8143001c51883251b6a351204ec015000e004c24b83a1147202144c684a90f2e28c48558479013a281c8438a19029a2ce415e8b3702ed027623c842d002a001c0098425145a024488987a10ef61e342a091c9145636d42aa4085802a015602a8a3708fa01ee05f803781fa00da02ac0fd002a001c00987971462392c01bc7ab0e0e1e8c7768015124e10d40fb89d700ce091c5038f8b012602c200ac2d301b612a403d80070026015400a8037010a1e5c5328e4b0f561d8c288837f1451021606d803706fa0a7c00a80550a220fd416f81f7010a1a4c1248924810b036c25482d306fd00de02a80db00f6267401b89911d0e1eac3b1808523964ae44c5408585a6036c02a8397002900de00a80070b061b24796873b0d29005602a80151336036c48192ed0f561d8c04281f71305005606d807b002a29c401b823b14a500de03d80db013a1eac383879f01e63a2401b80a3148e03041e28a5d01421eb404c92ad01aa428c81589e68183036c03d809d0f561d8c0038285250e34cc10f92ac8147036c1e792db000e207c1428d32813b4bb449b4015806e189c06d80131362027452d84a3002a3a1c89d8e4b14a2291453183cf074d005606d89b1013a296c3cf87ab15221c1c04981f71f7a0f244f28a51002a291204ec3b701b5015604e8241006e189c07180fd059201547c5409d806e1f4401b80e301fa129c06d800700263e2c051809d0c4e341c06e8433086a0944494891309221e5c1c4831b02c20ed418e8545126a05a406085f30502249206ec07b01b600dc07e8f8b0126341c06e80ed125a0aa44ee40ed806e03f47c5809301b6001c35f80ed05be0a64492824b25ba24ac842893481db036c25987ab0e0e00dc07e8f8b01261afc6838007216a0b7c14c89d504964b744ed908513c9037649b820913cd034614e82df0eb21d845878ec721a22c2a01bc0d101b6037401b8923141e392c3d58763031a2852068c07b01b6037401b934b04a203440a78a7081a3037406d8037269601ec12884af0f463bb43cf8b0f225a24dc12381f713cd00de06e80db006e03b406184a909220342076c0db00f603b45388935040e10d40778447218d03b606d807b01da24dc896914f0ff103b621a86fb25d900de07680c3006d03b624880db0952034616980cf800e1f0201bc0dd142a036c49192ed0f463bb442f83e910b601ec50b8237140a10d40688161019e00dc076805f174605b201bc013006d03461f48007002606a40c9885b10be28545048923086644ec03482370f46281477681d30186033c06880ed006f035401b90ec83a7124425482d30f81064e0c98a45126a091406c88108353285c5388a47126e11f41228b2883270a7430e90f92626082a0a7c4af0f561d8c0a7418d810a159a0b6c23b050a294c6e98a0a829f0a7487c86db1269037600380130d92037426784d10b02138206ec6c9000e125c009814f0bea12d406e85390c4a1e5c03d82d302da38640fb823304ae35fc4f88deb0326276448989e715da274a0b6c07b01b64ad413f8a05144224943aa81f713a9053e3648007092e040c773860711fa042647181d721e1036e03d80070026053c5358109132e0a7c0b68a1101b61dac29e8a691446125c3cb86c90206198c8428f1f1dce297c52685690b0217ec30383d10122037447e8a570f1e16ac0f68f29148105b60a780070212265c49880d70a7a288c169814d00f629ac14f82bd1a5e0a148a38a68821307dc0a7893100f629ac169800713c20924033810914d21954042806d0eba2934776849502da03aa084c14f12622784033824900f629ac00380130f2e297c2188109031a284406c861d053a2bf4123827f0e223b8c511418d8d92129c03d814f14d6001c16487d102ee288c14c827f1bfd05de84288c306ee14d2084c6c9092e053c16980070026105420f841d07ca11ac5b586990d2e09fc2c0857d0986288c2d384dd19f204240bb852882db030c3e0414f844601ec03c899d091611041dc8fc10da624dc52e83d3148e1c2c25582450c4e285a04ac051017901ee0a78007002601ec0b68a69091612e41119249012a24d452d899b148a0904385407b80f6004c1208095029e3bd419340958d82188c24584411f820fc4327407b9dea1b040a782d3002601ec2d8856107e606342208095208d0636498899723ce288a0c5c28504fe289a0a7c07b029d05f61228f1682f31bf483b86fe82eb15cc2a7857923c216820a7cf5b029e3bd47b784c913da1eac3b1928682db125c1d0414f93363dbc77a8a27142a036c29e413d8d86410209cd34705bd04ce03c817e8263035c14f82df1e3a1d643ae8455161e3bb49ab86a2825f004c292412d8d9605d2095c7052285049e0d1859e81cb039429d411f831a04e201fc0af007d044e142812c820b248497740dd89860cc434c407983ee0414489811f053e041406e847700f225ac1dc83d112e501e608286d309161d2403c806b125101e608f829f020a1b4c245874900f2014c5e88bd703c62e1c04c811312be10142f2827f1e3e252208fc1050da6122c3a4807901ba088c029890f0b2219e45f285e51e3e) (ReplayFast.packedGroup 6 0x8ac19a828e805b00242ad802d1f7e0d9400a8485009218342c5838d0912014c25081eb021e436499481092445012600486cb002a121402984a1009100b600486cb002a121402984a1005a1a54024c159046e43640f5402d80261b2c24484410e4e014c02486990cc200b404a40498026005400486cb08821c9c2ad802d03f500fe46187d8805b094c14840098d96014c004866324d223140818ee7057a1572004d2f5002a1c9c04a81830d96014c3d980cb00120dbc107820305a2053c739803f245e4c5c0d18199009231fc0e2802c809331946fc8bc31bf603ec6cc400986ca1c9c04a80150d96014c3d98013090a122422084a10c4e094c9ad92a3022204ac09683550522180c0af8685060a15640048287105605ec087804883e71b2c0f942a18a16071a14bc069076507ce029848903e50a461aa830c851f057c34c823711721d3a0e3c55b0b1103ce3dc80f303a2071c625428d834e443a144ca19050628da090ce97024109f64bb8e9684f70a4c90940fb89e603ea139d2450cb62a7a136cc87190a1714644426988ba12544c24267886a3bc2131c1ad0129095e1ed908f07b9094600a817e8497001c63940fb868a146c07d8536848f155c33741cd9b860704638414f829e205a052cd2f1a76073467e4027814a480c013423f858a487a11bc663205d08ce2f585e3058108c60a6866c845b36340e58c8c8447001c2f5824284070b44101420b9bea0744631420386de44ca0b0c161040607440e68c268407174c6b841f39e3e13a2051c0a31a6d063e44e90dd24d1060632382630c9104f624883fc8137051404d807682331ce43cc87310ed20d146728577031d03ee3db876901223392065c7270916004c3618623019613c411680150d86110407d835503f503ee0f980cb0026104c361801503e603ec0cd863d09b2014c2668fed0c4604f4115846f08e6060476940fb84ae16ec92340cb840607cc06584cf25a1032e11186c3088248e43118119260a08c4120820b088228dc51880cb131a286451783df0902396c32c80fb0f0a28b2118c6c30026116c116c3090815082e22086c32472132411181f30bf6188c10590ed05be1d643ad8733045a266c4c58e8f132908b64f491db143d0466361844103e6004c3118053248e04640ed913f0a26057a111c6c31fda11040f98013002a188c0298375044616fc35a813d03c61ab419c84e30a26075c355412b834604aa088c1b1022108ae19c852883ef07dc28b42238d861104311913f03e6004c00a83751406181c2634221805e311a10fc2811435082e49289351206249c38b8922819726340658926840707cc009834883ef161c4f741f38d86110400a88010816117c25e81f308de07dc28385090c4644fc029839f07ae16fc35a81d702bd07de8318801035e004c3618c05089507ce40080130d860efc20541f1800e34e20f7c0db05f905be003816e824b001c0924177800e048a095c1a70c9d03a60958689016e15fc0bb81bd2249028e05181c501d107b60df8b1282ef02dc095868502020dc42d490d910a204ac3448b1e829f053c6ae81cb02ed04ae06d912501b6004c41f92230256436205bc0b70ab6036c00281f90b1a08b491a88bb05ee19220f5d093092e49a4092846d0fb1074e15588c4816f001c05b419381ba072c653414f902e07140bb40b781b607e40fa8192805b053c6768db3176236ac05b8709005906a60d481c1038a33a20d4cceb0396339a0c9c58d07c644920c6c0db005505de40b8c49037e309a0b6cd6f05b207140df8c308147028c62c41619b0a31ec0e58dfc829f36640e28d9481b707d417d82f3029e036c0a781f905f60bcc0b0866d09a222ec2c68495236e440c080922282c3053c0fc82fb05e605842ad88bb0b11058617d82f30cd9053e0a781f505f60bcc954811c829f0bec17982b0824340bc23a405d884210741f3805c820b087439e824c81e7321c0e28dd081df246c06e40db81b60472076c6811715036e287804302d1021640d8085038a036a074cd59188a072c6d840e787ae0b0206ecbf117de06fc5f940db837e30b2060c58d0ab225bc285858a817f014c15840b3838e3262051cc45037e308a050c1a700a9027633687d90561025600a81fa810b07bc626407b800e19b2032c6870bb900560fc801480ab001c158403785e2279200ac0650206005401b8a2d08ee28cc24a800700aa263410f812280ab005401b8a2d08ee01545194065802a00dc51684771466021451b847d00ca01ec4c64065802a286401b8a2d08ee28cc0428a3708fa019484386c1147100de00a8065006e1b4c5194037802a3a1c04a80371319025600a8095013a024c1e48a2b1d0e1eac38381f701223d444eb409d80ca1b2400a8a37013a005422988b1124d027674387a10ef64c8204ace870f421dec00a8a2f010a203451b40858d92019600a80070026019451984770446122c516898d0e92249c51580d700d210dc0428a2f0132402c385832f10122e04082852b0482477c07380c314620a4c260844119f203d450c83eb08120be2042c48b0e920f2c2d984bd000602cc20b8f870129019600a8085131a019451c90a524a62864503903105423a244d3879f145e3a1c0748a2c80cb005404e8a3708fa02144c680070d3e421c50c8103014228bc4f687a10ef620345168065236d)))) (q (q (q (ReplayFast.packedGroup 6 0xe060038380814b001c05241cd800e0732118c007046108fe003823e810b001c042409d800e0272040c0070101031e00380c680cb001c0324161800e0582073c00701cd0fd600389008183001c06043f3800e147a1f8c00722810fbe0038ed287db001c3a843eb800e13aa1f4c0070c010bb600382ec84cb001c13243e7800e42fa1f2c0070c550616003818487c7001c204414f800e053a1efc0070de10f5600387b287a7001c40e43d1800e22ea1e7c00708550f2e00389768793001c3ea43c5800e13821dfc00723610eee00391028773001c45943b7800e14ca1dac007105d0ece00391b6875f001c1f643ad800e4c6a1d5c00722290ea60039092874f001c96b43a5800e3ce21d0c00716290e760038d5e8287001c0a1439b800e1e721cbc007186d0e2e0038d528713001c59f437f800e2c6a1bec00718d50dee0038d9e86eb001c6384371800e319a1b7c00719850da60038de686cf001c6fc4355800e2f121a4c0071b710cf60038d308673001c7014335800e366a197c0071c010cb6003869a864f001c34a4325800e1a6218ec00719890c6e0038e06861b001c7074303800e2f3217fc0071c290bf60038c6e85f7001c70f42f9800e332a17ac0071b450bce0038d6885e3001c6bf42e9800e35ea173c0071ab50b960038c2485c7001c6b942db800e33ea16cc007173d0b5e0038bfc85a7001c67742cd800e2d32165c00716c90b260038b62858f001c5c442c5800e2eda160c00716090afe0038b06823b001c08e4277800e09da13ac00704e90aee0038bc28573001c70542b7800e2f2215ac0071c2d0ace0038de88563001c5e742a9800e35f2148c0071b390a3e0038c6884f3001c5bb4271800e302a135c0071ae909560038bc6849f001c6784243800e32ca115c0071751083e0038b908417001c6634203800e32a20fdc007198107d60038bf283e7001c13c41ef800e09c20f6c0071b25065e0038dbc831b001c6e1416b800e2eba0afc0071705051e0038cba8247001c5de405b800e07ba01bc0071b4900ae0038bd08047001c6664021800e008c06d8021005614fc0744021800e008c01080e903190086003803701b63c4c00380b70afe16a40de8020806f036c0888037004602dc083802100b603a6511828314d1016e003818c806f005400382e705ee008c01b814f02be063407484df24564834610403785ee036c01b805b015b156c150826a80b7036c0884037800e02b2011c0070046125c01b805b09d205ac0438123015b0bdc074819680b7001c011803700b6047c05b86aa80b714fc01140378d9a008e06d8007004600dc141802a806f016c4c5802300b602b40a3847d0566046401b8a050b7224920a3c0071316095415b81ee815b016c0a3898a80b7008c02d80ad124a27542b6806703d62872056c02300b604a423e801504a2249412a81ed086a39042b687a1143a17347b8910080b709442ba8d4f016e041c0f94023926a036c0118129144e016c0568a711a7e1412056c0070046289c02d811901ae0ae40f781f5048217dc01b405b84a215b448e8a5114e2016c0564107800e0b6c9114023800e004c011899b028e19ac0834023933607ec0a3800700461bba0fdc0b7000e157c4cd41f3800e4d8433641ed843605fc2ba89af0ada253a0f5ce4301221d920e9c2690d19065e00380db03ea0f8c12141939c52074463f40dd800e037407781c5000e064a0c4c371247905ee00388c4824f001c699411f800e008407280091abe057c340866d023e000600380010de207140f6411f800e057c3df915d00c100860038021023e11cc3318007024e46da08fc11f000e036c795411f800e047c08182f501d1047e00391b7023e049e17b80e8823f001c0e94119800e00aa072c0072249022e080808a817b001c2b7406d80da0754072406d800e049c10580bd0a4e07440368be8817b02f40e88c83192a2dfc620804d0232306c08f82e718fd03260038c370392364a019c007032e00ca062c0c5049d00ce00380331c3602540648bcb034a0b92064c00718da00cc70d80ab03ce3322019c007031200cc0bd81a5034e06645e58e131b4203248a587390f3207ac70284f3068a14da0f5ce73006506260c1817b83d60252019c03302b307640a2c00702bd00ce0038cc918da056401980ab179500ce227800702be35e4709803303120512019c00702be07540038d791c2613d4636803302f507ae003819781b638720bdcc471b4105660038e0c828b07546d0412d8aea094208ac0071a6904460038242821331040e88da681f7001c01580b301cb375c0e88c528167071405940bf8baa01848fa40bd97d238c471d8c9901f6369a036c1971c75016625380fd07aa0512029c10900a6032c0048a7104a215cc02c405380123c0c029824900ce04c44cd865500d9014e12880530ae6002402cc01506f2163402c40538012189c7818251002a266c4f2829f04a6014c05e82bd0596289a05ec3790aee163471040539e06266c1288d4114b60a7c2458053078e291403482cb144e0af408180e5017a02fc5eb4109801224d406589370caa3c0c08a8902817f12ec5c94049800e0b02016c053005a090c25d80be805b014c1604009802a1c9c00980530912121436587b31f7e0024016869903e61a54330800f0c1a0c3447284d703b602540ea834b0a52) (ReplayFast.packedGroup 6 0x18e431d81b281ff005419e8169001a0f842868e73023e03fc2c5828701fa0394118839d097601ea0b4c0150a1a07648e183910151003600a850d001a39c41948323001e01141c8839d0ab61052054c0a904a904d63208118815303b418e401983da07041cb400d802a143400c839106a2163437392290b16470c19590d5206e0cf4198855907be0fd4006800f01fe11d40b482e50156037416d813501520f1c0a64169a38607740b482d7238602141fa81950b1615642c681dd031a077c1cb879b0e620394392868923fa07320c6c985079e12ec072416982da021428c83f50b1a0cfc0d481c102d2063434480e482d3065427a823523f903fe1bf82cd03820e22076c0ab051d0176235846508e603b200cc015085e046418c80ff0d02006402e8e73023d01760ad830705960b2437440198d0215fc18c838f072a005c00c8169023e07640de810303aa01746b191cc82d30cdc18c850d268205a207fc319071e0e54286831105de071c1f1855703d210cc08080ff1c7e0d8c1ce44339ce60f7c374442f802a14348e19037073910ae1b08052884b15dc128433d8d16046218dc66902060182107c5c506060bd45c7831a822b083c08a83450679107e3118404883b178413e441991ea09f220bc30306360d1417f43fd84560cd41a2837a85130d7c1fe80528317062c144429f85a20a0c14f4415838e49a40de4413868a014a206c2cf03b2076c846407180e2014a205c0c30249102631c8118880b005413e44038cae17f424f440184fa04621ffc33300a505c62ba817084c710fc02940218042098a139c02104e50a26010828884630084118411b8042046a067c021019d0fe60108e2287e7008456943eb804249121f1c02122d102560108094829b00840a643d780422a0a1eac02114590f260108a2e878b008454c43a780422b5a1cdc02115350dae0108ada86bb008456f42f78042275a170c02113e90b46010895a855f008450c42ab804229ca151c021152d0a7e0108942853b008451b428b804228c2140c021124d09f601086d884ef00844d44227804226ea10fc0211319081e01082d083fb008451c41f980422a820fbc021153d07c61d38e3883d3110c98e409d88da119c23981030139070e0ed81d711e90686884825082fb0a8c1ce4171850a00ca099c35f00a5044e2c682850385014e128817100a604cc089932f1435044e13b811302fa0914494417d80a6032c520827702fa259423e828515d105f613b8053019629040be8285148905f613b8435044905c6029813302e2190c520417582fa39120b8c13300a63ebc522827702260a541574133931e014c09980cb148104ce029862304ee044c14d89a7147a04cc0b8930b143505c613b8457148904ce13b81130536269c51e8abb00a5044e504811300a7014c52341138266032c0894133819604cc31782771482115c50d926b0b264c2c0f48a3c82671e9c5224113931e0844049827714820d7451e86bf01fa0e6c0898faf051607da089c2e10482077c596405380a6044c0998365148104ce4948e450266286c3cf80530226468c1e9898e8267014c089914680a704cc089874100a504ce0108a45002a1a7c36c811304ee0a140f84053802a044c0b8848b0e5209dc52281a1026607e41eb83a300a6234c46a8aa7138a2b9c8d18281044e455c3f1861b0c3205d47124053826607e413b8053135626fc14c91e480a7195413b8fab040e014c53a41f984ee25149a8890882671104089827724f628f44c78d410265068600d8171948a09dc10f8021002a1a7c36c81f1022724a40fc827702e20a7c089825080a709dc0298a3a8227035c13b8113034107e60108171025205320b8c27d03f205c45208929131e3c8c6838093041227620fcc92904ee05c40818a091d5e081c0fc898f0ca607f41fc41a1801229120b8c27703420a640b8814914820a7449482511c8a1f443cf8e5714790a7649482770342196c1038a08834309dc0b88149148203f44a2843503ee068453a41f7928a29047c58d07012607dc45e428b84ee0a045224171802a008413b814d02e22a9c4d58945053e035c0898009155105c613b8521004209dc13f8299029a110424584a1106a27145a7880f0eb628f43998009138e2c0c8fd8575090226fc01989c302e2419c1838a0084fb05244c74227a0360a941134277804228aa114c54b0f7a10e492d8327072221f20fcc29d048a036411441c38af600ca0d0c24501a1060625d802a829700840c040e7804228ca06dc021140d02de06b8f0e815b11c4092406d88be11cc0bb405b81860472010c0db00b60bdc03686450e4e008408183b3016d016e07380ad00da070c0a5805a815b01b407380b70342039423b80ac834302dc073806d0afe0fcc08f40e783f2008403680db0556040c1f180e703260442073c1f900da008406d82ab020606840ed81d907c60f2433183d501ce02dc1828d0d06d60f6c116c22d023106861f182770cc6070c0c9c8290b11039e010806d05160f1422e849306d64514073405b83ae016a084c3eb16fe1d140e88be88167064c10e810880db068406d912102324c5c73980b300d9001e003827c87fb001c48b42a3800e0a8a1fdc0070c6103be00380ee82db001c0b643f9800e45ea11cc007047106a600381a88467001c11940a3800e028a079c00701e5)) (q (ReplayFast.packedGroup 6 0x3c00a8985060a4bec99380d2805b00a40138237003a003c00b81d7002a076c0ec83a900da056c024802d022219fc0a6808306764c9c91d402d83560122014c027002a076c0ec83a900da437401480411ce600b2020c3270976011c0e94029804e48bc1d44027804e156c1e881d90012125c0eb80590299009e04a8009092e0c941968029074208cc024820d009e076c0ea81d703b20164013814d02ed009e1cf815b020206540208353004e0f6a014c497034e06940c780151ce600a4814802c809b38ec5f483451c6100b604a81a7011a0694006805d009a014c0e8802c811b0bb4719407f801a01fc02681c5176501fe03f82b880fb01f415c407f990a07146e7407d9b12072c642406b84fe0032032c1db1645017604a81a5034e0d7a027c5eb07b207640ed9144809b32045bd8c8506be104a025c3c700a500fe2c68110806b032c1034031820607ca016c8211c5900ae073828101be087a00cc4a506350036016802b003200d400680ab04050036018804b007e0064016802b001a00d43fb805d015607540eb81db0a02090c0a381fb05f245d47494031807e0064016802b001a025402e80ab012206bc0cd82430062082a025c03f006a07540c28135047100fe016802b003200d405580ee803300b4015800d006a1fdc0ec81df03ce078c0b6814f012a060c01f81c100320d248a5850122e900fe0c1808d1aa21fdc17182e707160c042a9804d0a3a452c39882010dbe06dc05a825904c20bcc01f87950bde084a01fc4fd1d3e0aa2016c02d03ea077c015803505ca0e5c0c3804d005a07d400683710a021fdc0f382fd0a3a05ca016c00d06e200d41728501005a00fc01587f7012a060c0258053068a0df42818b45072e311c17e81db2046047c086404b812a060c015800d06e200d41728501005a1fdc19f804b033e0e5c90e830f06f2173c62382fc809702540c1802b001a0dc401a82e50a021fdc752802d0056003401a87f7007e0dc4172809506fa012c1ba850b01da024c391872b0c0a1db43cd8ce5072e0de40ea81e10b1615640c6404b83061404752872b0eda33941bc858d0ce217fa016c035009200d4015802d028a02ac0ec8064805b012c0068035006601ac01f802b005a013c19f82e5028a00cc04a8183033e076c0ec839701fe019402681a9036a452a027c03f005a00d40a2800d108a076c0ec8268805b00d4016404b806a05140278169001a00d40158033028a00fc025404f806a00ac006803300d6013c0a2404b83aa012a027c1d5018900fe01a803f0446013a035c371039e0b8a027c035007e003414485e7022100fe006804e806b003401a803f009f17942ef8288807f013c015803f072e00341b880950306069c1be879b068a146c2798ba0809f00ac01f803500fa4c5c006807f07fa00340358069011a02440648339009e082c0cb81e703c6105c2a9914b0e6208040db8259070248bc372824f019a0ad2064c00d022a02540d1808d00d60cfc14483450a361e6c02e836f06d21cc439a87390692079c0f182010ea61d5c20b83670aa608740db83ab09760f6c1d185a30532093203fc095034602540c1809100fe0cd4121837b09e6079c67282f50eda14645ea407f812a060c026807f04160acc0f382ff22961cdc37b8691245e093a03fc04d012a060c048879b00621cdc1b486f70d2248bc169407d815600aa01ac02b007e003498b8033006a0a2400a807f009701f404a81db03b2031417e81f506fa0e5c2e2804b035103160ec804f01562e3c121407f801a4c5c01a803f005607640b4804f015602441b78031048501f61b8805d815607641b7404f815607641054035a62e0034019804f007e03240158b8f0069013e1b881c9069100fe0cc8094806b065c0e4837c805709e4015816b00fa0fd41fd800d06aa02540488183034e06640d182b70456048c28d803502be079c0f183030576154c10e870f0e6208043b481b704b200fc1f4403580560fd404a81a7056e0664115851b001a0d5427981a30246060c13c809102d601f40a983fb060200d4746804f0e621cd43b486df0ea60c4c02e830303ca0aec10e922f018a0b1a02ec7690402054c00683550602154c03f879504b207fc162803fa45e1b941638715056100ae006835504f200d40ec815f0056076c0ea8303045602540c181a711be0b62015c095030600341aa82b709e6059c13c81d9006a02441e781d5045603ec3988769061e0cfc015800d0512179415b818303aa08ac0ec815f06aa076c18184f3057e0b043508393071a00fc62382d8807f143c3a2805d007d059e13c800d006607541158167056e02540c181db03b2083c0af804f1bb1059e0e7931705b103ee0ec914902bd0036006816701f60fec0ec83cf030202a207dc16701f60a3c12584bb04e105a60ec83cf015212ec12540fb815605a407d41ab897604420b4c16703b20f3c05484bb004503ee00680330392059c0d580f3097603ea0b3c00d02ce39cc0a24167802a02540c1800d006607540ed81d90152059c0b480ab00960bf41cb81a90ae217141be81a704420b920d4c54f030621541d183db0a9237641be4169801a39cc0324167801a00cc13c81cf1ce60b62023c167008e14540d181a718aa0cb433081e9025d03fe17e81cf05d100360b4800d002a143407f858d07220c841a0839c832b) (ReplayFast.packedGroup 6 0x26408b8ef701fa129c00a80d100fe07640a2806500f1034689181d9073902c600680991dee448c00a81e7000a09f43118ed90181000e1ec80028143005401f4097812e172a04cc0990086448c0ec80e48133448c050800b0126076404c81ee814302840ec809301320eda050c093014207646e5825f01323782050c1d904b609740498daf013302ec208409382ba056c1d2800b076e024c04bc25d04b636ba049c15d02b60e9400585cb076d02266fa8df30b8a37da042ccdb19ae171466c40818c4619348ca807a80f300142f5827d081e188c046807b0c99019600280a300ca433a037c25900c5016e28780ce80af015c68b8127038a304202bc08104a2170c00282650e8a351a02ac015017d014e2458263097d00be0f7800a80531164017400b924a00a40058d3c8053002c4ea8925055e09240298a231c8a1e8c0148eed029a016c0754053924a0abc124801b0196262c0988a28805310d41248e4502aa1e8c3d582931dda1c1c47590b501aa1262012c0930411002e00a80d104a6189c0028925004a288c72287ab0e0e01bc02b800b04fa0d3c3258059267a0744204400b924a0094511806f0052024c2b480050016014c55880d100f2084402a814d014100a645b88bd03a200a203cc69f012608440444055804a0014068862704a6015c327827d00de15a44928a231c8a1eac383806901624cf404981d1042200340d2814d00a9015e0378005124a00945118e450f561c1c03d8057267a0744200406f800a002c0298ab1124a05fc0128a231c8a1e943e687ab0e0e10d406882530b9a1724295859300de09f4562834f1fd6166403d8ab700d202c41b691f680df00940bf8925144639143d287cd0b92164c21a85cd0a56034412980570fba341c6519255029a1b848e8405781a2094c9494053924a05fc0128a231c8a1e943e687ab0ec61e84399843501a2094c002857508fa45bc82c85930a5601bc02981f900ae0304970406f82fe15d40028285250e19dc33d82930bf6194c324844d04f9015e51189250ca611347fe8293168209da029c69f01ba09f477c8674804b05fc0688253000a002c49280cb088200940fb82a307d615d403783c500ae0f0c02c83ff00a61f7418580850bf60e6c218809680df00140fb80cb03f201bc04c801b04ed0096002800b004a01e455880c1000a03b40bf892508820b743ac8e57156e015c93d83c307fe05247d68b73135d03b61fc801b135d0096220817f01a2094c31382850aea00cc051802504f60b72012c57504a61d6c3af87330f9a19dc2fd87dd0a564162005c00b000a03b41558a7f047603cc0128a2281db24940768a2301ea07aa076c3791e6e03b405f80c1006503460058a0480f3032c0028ac4804b01e40658a808017005449282af004a032c005872d1451002e005898b055e0094065817f124a4bd40a48ac51f4e0d1c576804b156d002e0058025055d002e492800b055d02b622e80ac811326bc04c8ab70112034207ac05f00c5025e240878280c7030400640358ae60942012c92514460054012400b8536091416f87591d124bbc04b8ecf02a21d74776875b0ef61f4c07c80f708a6112407a8fe91d5e04a410b81131c8e04e421880630156002c086804f006a31da005c387070613e4180800a8227122c205410d81962aca068cab7158a16fc1ff83bc8053017c006402581b2091413380c3095200a40ba8295048a036413380c301fa0fbc10b8435044a034408682930752049424b817f11ea164c51380251439043686b810d050a2b12086c0fd092e0492082c483200d00fe002803e820300140c9409d88c2027207fc5c7049503ee002829e81e70de408940ef892a0622076c005043503a600280e881bf00140d040dd8d3e09ca069c0050541033e00281c6819b00141f940c9800a3b2a062c0050b110306002818a817f00142c640b5800a0bba051c00509bd023619f83da80a70d6c02940898782014a042c31500a501ce039805281070c5c029407f86ae014a03dc44300a501960028a0080bb00148dd40598a92014a027c3cd00a5011e6678c7701562f4a020c429084e0192017c4670249009e24b83b880430d140014009857a30a2002c005004e01ec0028027073a002408f817d07ba0f6419984a3067e02540c1814501ca1a0400084970462046c07e80a7050e11d42a480dd0b1602fc886808509da14340b683610a320674010853701461ed4302914d005e024460e8c35037e0e5a017ca0b03220f52013c009092e009c0674029829a0472013c015000a125c86e802700da48bc0798327224212ec04a804703463ddc4224027892e0fc200ec35f00fe014a002c497003a11bc238812507e2125c00e8471024a075c74b83cb017607541f2808908de056c0028325065a012425d809500820652002c497003a11c409281d71d2e0f2c05d81d903aa076c00a83e50aca0224237846308d2056c013868900120104014825700c20fb400290d521f63f740a6402988de0f2c05d80410052000c6158c3b17ea3224645802f043100a61e580bb08de010400680290005010601e84e5029900b662e8c77185630ec16a81048053072c0558cac804f007400a80c1071a08b200ec027005200b4340822d004e00b43428681046e007400783a9002a19840ed81d90cbe056c02080d3092e0fdc1144041803a))) (q (q (ReplayFast.packedGroup 6 0x4fc017821080731dec01a810500720e1200cc0190036087a00cc0cb03fa195400b8483009a036c153903d0fe61dec6958453003101361298094809300f4024812d005a04440d18e73005a02bc0268e31001e005c71e804f255204f40738cf5051600fc01c404f8882052a024c12d007a00b401981af040a05640f8834300a100f631d86350c7e00f4289812b02c900f631d803c808b010402b4001800201ac128404184a20004032403f8806094201ec001014100ee00080de805b000402a402985d60942011d00d04a100861568250803f09440008044803b4c541284019a49a094200bc00107a9004e000800514a1003e000825100ba05c2003cf5900b50006128801d009e001c04a801300e201cc0d2800500020e7401481d703b6143447c801f002e0064116800f00c602ec01e401f80020074128809500260694014850d073a3f4400f401d812a004c0d280010091004e12880070002004c09980830042018400e8048804301b400ec001000e004c7398132800f094404a8013000200840d28163003a07640ed8007007d007604a8021034a004c0008e7300390086009800100fa00041ce80950002008c010819d04a214b40c181d903b600b41358291063a00ec186402d812a00040118021033a06b40eb81d9012a060c000802d039632b46b68d551b02452410e82d50db9008e036802303b609440098001065e01041d6402384a201b40008023009201062ad8040804700046c381cb1901004e04a81b100de094403a8001012a069c0098023009101d604a81a700db00041ce40298b8600a2035c5c30f6101962e183d880c7170c20c40418b860102030c5c3019d002e11f800a80bb170c05f405b9a3a002a027c5c30169011e985800a808b170c06640438ac2002a018c3bb0015008e2e180c8803f09649114019875e002a00bc10b001500568a3800a802706ec00540118cd2002a007c27500150036081800a80130b0c005400180220054000800900b6075c0ed81d92242003404a81a7034605fc0028495001e0f0c00d8013077608bc25d90dd0212011c044805100d20b541684013801a0014005806b0506089c07d829706d5003e00a80010012075c0ed800e80230054000800903ae076c027800f801e125404a800502060044092827d21ba0a32004c00122420024031400f800244840314009892a00040818125008648bc1a084950206049426985150e9e05ec00480308003001400780170726004c0658001003e0eea000c013002e032c250800f000200540518005048e018400c811d003f01940724019821e0272009c00f002e00041c9800501ca107400c801f01fa0b3c0098124803f003c1184017828a003e00b800b000a008c0eb81db002a003c0658419003e01b2007c495002e3a5c0078005004607540eb815b002a025413e84bb003601741cf81610766047486b8087008a0d34129823c80bb189c86b80a4802f001401181d703b6005424a801104fa12ec1dd400f804600542ad80c901a60e4c0eb81db012a001402e800b020e488c01b8065002e003c00681ad010101761dd801100c900de12c80c0804707540ed81d9002a008c08880cf09da030404a818300e9008e08881bb03aa076c0ec8095030600541c880cf09da01dc047805d05f6008c1788c47006d017604a81cb00ba06b408040778306326c6208bf9190600ec619407584960bec01182f10a6200da032c4bb083900a6067839c803f053400f8028807f0214055826c807b08bc0054029805202b41d4816f01fa11d424b803d007d01766588ba7015630ca028c0c701fe02ac37940479c4e38ac2e28e28807f0ea40928497083100be09b802e807b0b3c13e402f827602c2003c01500b5000e02884270006006c00f800b005e00f40028007076a0f2c2ed827c800f001401e80070036014407180b9042a00540ed8418807b007c005800702b6014421484270842106c01e80430372131201ec007005e00540018051084e076c81c803e805f029c001401f8006029c00381db04b2000c0288427084203f40a0811706e6001c73281bc8027001c0018051084e029c0ed8e652445001e003805101c603f40a1400780060144009809f00fd000e00a800700360f6400f805101c2038c07e802f000600f40548047123e09740a1800a807b006c07e813703ce0efc03684191a91007e0ec8051084203f40038377094e050408b84750ac6006c214841b002a0f6404a801f034e068c86e8da9025d00be00a803d00ea069400fc0bf0091001e02880e30172108407e84a7000e057400d80bd026e007c203804300ee001404d814304de134c0178015081a09f2017c015019e044200fc0ef042a022a003c01f00a2106c91c8421084e10a40718093023200bc24a80d501fa129c061801503aa076c35a8065080e0114021803d000e04441cc805d011a10aa032c4a701de06e400280e9001648b413f8283019e03ec1eb80b304cd00be04b802e80831434062401f81fa01940a08051012a00140a484950842129c00a827d07ce01e4007801f01de022c2b1866506960104184831f247501e621080fd094e048403c807f880e00f4031407982ae02d40a2406580a204dc05e4051a24602c43578065224602c4028803d232a016490c406580ca02c4891803d034a4862032d1230162014401e91951c92) (ReplayFast.packedGroup 4 0x7f2001c04700810006140869f0012000c0008005005a007c2028e3480070044004869f0006001c0028405004a0b82003c011000e019c0f540078012039a001c00700220024001814d01fa1a7c33880350906195400c840500f60164017864f0bf610a430b86750fc61fac58780231d8e1a8c4f68293207e0e9a004c003002a12ec0048010802b00440168020802700840084009804a001e002829c8007000c00d8014800700548088007002a000c0738011090610d41d880da80070024001811c800f0044009801506ba10d488980170f3e015c1eb8b0f000e010200bd011002b005400b848b00520f2400e80108053004c113836b005200c200bc045002b087c009869f002e00542028038802f005c0154039805a007c6a7402b8002015a00bc0d7091604740618d030e22468c01840158096014a009c3d3002a004c152821e80270d941e9802b00290046009800f002d002e00881c3001500be326841f0c9100960168358803319c40078049007a00642028241002e039c241802f051600fc2168e4b0f421e8c7768025043e0a0402680390f9d009600b848301ce0904140804d007203c406c80db04a6084401282f68073005c03480910071013600b824111da1c7c03380db04a60bda017c0171a960a04061871f0b8223b406d821f00be)) (q (ReplayFast.packedGroup 2 0x5e4008400185aa000200ac0910021000e0018934801f0054025800980121014005c011005a109492c4009802200040168425006609fc00540079336000e0078001800200b400f80370065000600080070196039a000c02d0002010c0034001802200842548001080a188c00140018002009c0fe40078002) (q (ReplayFast.packedGroup 1 0x2c00a933d0dfa1c047448eed016e000421180108017003c005802d002d002e016803b006600dc006848b02ee00b400984bb0015005e02080128023) (ReplayFast.packedGroup 0 0x500060004004801b000d0006016803b0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28509 : (runProg 6 (evenMask 217) (s28509,get4 s28509 0) p28509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h40 h64 h70 h76 h78 h87 h88 h90 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4056 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1275 u26 26),Z5389,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2213 43),(R Z6913 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7776 u40 40),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4448 u26 26) u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1523,Z5662,Z1523,Z1523⟩,⟨(R u45 Z2335 45),(R (R Z7016 u40 40) u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3186⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4921 u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5871,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7303 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3394⟩,⟨⟨Z986,(R Z5056 u76 76),Z986,Z986⟩,⟨(R Z1964 u40 40),(R Z6732 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2771,(R Z7462 u40 40),Z2771,Z2771⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1369,(R (R Z5602 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u107 Z2234 107),(R Z6935 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7804 u40 40),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u87 Z342 87),Z4496,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1584,Z5716,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7059 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z720 78),(R Z4951 u76 76),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1775,(R (R Z6098 u64 64) u70 70),Z1775,Z1775⟩,⟨(R u113 Z2603 113),(R Z7344 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3467⟩,⟨⟨Z1025,Z5248,Z1025,Z1025⟩,⟨(R Z1995 u70 70),Z6785,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2810 u23 23),Z7535,(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4240,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1413,(R (R Z5620 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6958 u64 64) u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u124 Z3096 124)⟩,⟨⟨Z455,Z4560,Z455,Z455⟩,⟨Z1611,Z5748,Z1611,Z1611⟩,⟨Z2484,Z7137,Z2484,Z2484⟩,(R u124 Z3295 124)⟩,⟨⟨Z774,(R Z5000 u76 76),Z774,Z774⟩,⟨Z1840,Z6336,Z1840,Z1840⟩,⟨(R u124 Z2668 124),(R Z7379 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3522⟩,⟨⟨(R u22 Z1101 22),Z5278,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2076,(R Z6847 u64 64),Z2076,Z2076⟩,⟨Z2834,Z7602,Z2834,Z2834⟩,Z3821⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4424 u26 26) u90 90),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1477,(R (R Z5639 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u109 Z2317 109),(R Z6997 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z556 107),Z4636,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5784,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7172 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3320⟩,⟨⟨(R Z907 u26 26),(R Z5023 u76 76),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1887,(R Z6546 u40 40),Z1887,Z1887⟩,⟨(R u113 Z2720 113),Z7418,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3618⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5347 u26 26) u90 90),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6871 u40 40),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2880,(R Z7711 u64 64),Z2880,Z2880⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4076 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1292,(R (R Z5589 u26 26) u90 90),Z1292,Z1292⟩,⟨(R u43 Z2218 43),(R (R Z6922 u16 16) u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2975 124),(R Z7781 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4456 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u78 Z1548 78),Z5679,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2358 109),(R (R Z7024 u40 40) u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3195⟩,⟨⟨(R u109 Z660 109),(R Z4928 u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6005 u40 40),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7316 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3412⟩,⟨⟨Z993,(R (R Z5235 u26 26) u90 90),Z993,Z993⟩,⟨(R Z1969 u40 40),Z6755,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R Z2782 u86 86),(R Z7474 u40 40),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3684⟩⟩,⟨⟨⟨Z35,Z4206,Z35,Z35⟩,⟨Z1383,(R (R Z5607 u26 26) u90 90),Z1383,Z1383⟩,⟨(R u107 Z2240 107),(R Z6939 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3037 107),(R Z7814 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z348 u72 72),Z4512,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1599,Z5723,Z1599,Z1599⟩,⟨Z2435,Z7073,Z2435,Z2435⟩,Z3237⟩,⟨⟨Z724,(R (R (R Z4982 u26 26) u76 76) u90 90),Z724,Z724⟩,⟨Z1781,(R Z6148 u40 40),Z1781,Z1781⟩,⟨Z2626,(R Z7354 u16 16),Z2626,Z2626⟩,Z3493⟩,⟨⟨Z1029,Z5258,Z1029,Z1029⟩,⟨(R Z2018 u40 40),Z6797,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2818,Z7579,Z2818,Z2818⟩,Z3763⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4264 u26 26) u90 90),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1430,(R (R Z5625 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u45 Z2301 45),(R Z6963 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3100 124)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4582,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u87 Z1615 87),Z5757,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2496 49),Z7141,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u78 Z807 78),(R Z5005 u76 76),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1859 u40 40),Z6410,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u124 Z2674 124),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3557⟩,⟨⟨(R u22 Z1105 22),Z5284,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2081,Z6851,Z2081,Z2081⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z7608,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,Z3827⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4428 u26 26) u90 90),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1499,(R (R Z5645 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u109 Z2322 109),(R (R Z7003 u40 40) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z579,Z4668,Z579,Z579⟩,⟨(R u88 Z1660 88),Z5798,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2520 113),Z7193,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3326⟩,⟨⟨(R Z933 u90 90),(R Z5029 u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u45 Z1892 45),(R Z6597 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,Z7435,Z2734,Z2734⟩,Z3633⟩,⟨⟨(R u87 Z1186 87),Z5352,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2155,(R Z6880 u64 64),Z2155,Z2155⟩,⟨(R u88 Z2885 88),Z7736,(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4088 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1304 u90 90),(R (R Z5593 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2224 43),(R (R (R Z6926 u16 16) u40 40) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2986 124),(R (R Z7786 u40 40) u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (R Z4468 u26 26) u90 90),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R (R Z1567 u86 86) u90 90),Z5692,(R (R Z1567 u86 86) u90 90),(R (R Z1567 u86 86) u90 90)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7028 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3204⟩,⟨⟨(R u78 Z700 78),(R Z4936 u76 76),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1755,(R Z6026 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z7323 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3432⟩,⟨⟨Z1003,(R (R Z5239 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1981,(R Z6770 u16 16),Z1981,Z1981⟩,⟨(R Z2786 u86 86),(R Z7485 u64 64),(R Z2786 u86 86),(R Z2786 u86 86)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4214,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,(R (R Z5611 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u43 Z2246 43),(R Z6943 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3045 107),(R Z7829 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4524,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u87 Z1603 87),Z5730,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7081 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3260⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4986 u26 26) u76 76) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1792 43),(R Z6254 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2649 u60 60),(R Z7363 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3500⟩,⟨⟨(R u88 Z1034 88),Z5267,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2025,Z6810,Z2025,Z2025⟩,⟨(R u87 Z2822 87),Z7588,(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4284,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u124 Z1446 124),(R (R Z5630 u26 26) u90 90),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2309 45),(R Z6968 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u78 Z503 78),Z4604,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1621,Z5764,Z1621,Z1621⟩,⟨(R u113 Z2507 113),Z7147,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3306⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,Z6422,Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z7398,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3581⟩,⟨⟨(R u22 Z1115 22),Z5309,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2089,(R Z6855 u64 64),Z2089,Z2089⟩,⟨Z2868,(R Z7619 u40 40),Z2868,Z2868⟩,Z3831⟩⟩,⟨⟨⟨Z177,(R (R Z4432 u26 26) u90 90),Z177,Z177⟩,⟨Z1513,(R (R Z5652 u26 26) u90 90),Z1513,Z1513⟩,⟨(R u109 Z2326 109),(R Z7007 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3158⟩,⟨⟨(R Z590 u16 16),Z4692,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u88 Z1665 88),Z5821,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2524 49),Z7260,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3339⟩,⟨⟨(R Z958 u23 23),(R Z5038 u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1925 109),(R Z6632 u40 40),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u22 Z2747 22),Z7453,(R u22 Z2747 22),(R u22 Z2747 22)⟩,Z3652⟩,⟨⟨(R u87 Z1193 87),Z5369,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2178,(R Z6888 u70 70),Z2178,Z2178⟩,⟨(R u49 Z2898 49),(R (R Z7758 u40 40) u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4104 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1361,(R (R Z5598 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u107 Z2229 107),(R (R Z6930 u16 16) u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3011 43),(R Z7790 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u8 Z309 8),Z4476,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1576,Z5710,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7033 u64 64) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3208⟩,⟨⟨(R u78 Z713 78),(R Z4944 u76 76),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1770,(R Z6066 u70 70),Z1770,Z1770⟩,⟨(R u49 Z2576 49),(R Z7327 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3462⟩,⟨⟨(R u88 Z1016 88),(R (R Z5243 u26 26) u90 90),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1991 u70 70),(R Z6775 u16 16),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2795,Z7531,Z2795,Z2795⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4224,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1409,(R (R Z5616 u26 26) u90 90),Z1409,Z1409⟩,⟨(R u107 Z2269 107),(R Z6951 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3089 124),(R (R Z7842 u40 40) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4546,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1607 87),Z5737,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2480,(R Z7101 u40 40),Z2480,Z2480⟩,(R u124 Z3291 124)⟩,⟨⟨Z756,(R Z4992 u76 76),Z756,Z756⟩,⟨(R u107 Z1827 107),(R (R Z6292 u16 16) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2659 124),(R (R Z7369 u16 16) u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3506⟩,⟨⟨(R u87 Z1082 87),Z5273,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2044,(R Z6833 u40 40),Z2044,Z2044⟩,⟨Z2830,Z7598,Z2830,Z2830⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4312,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1466,(R (R Z5634 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u109 Z2313 109),(R Z6992 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u43 Z522 43),Z4616,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5770,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7159 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3314⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5017 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1882,Z6438,Z1882,Z1882⟩,⟨(R u113 Z2713 113),Z7413,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3614⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5343 u26 26) u90 90),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R Z2099 u72 72),(R Z6863 u40 40),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u88 Z2873 88),Z7700,(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4440 u26 26) u90 90),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1517,Z5656,Z1517,Z1517⟩,⟨(R u45 Z2330 45),(R Z7011 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u45 Z633 45),Z4716,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u88 Z1669 88),Z5837,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u49 Z2528 49),(R Z7294 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3359⟩,⟨⟨(R u87 Z967 87),(R Z5045 u76 76),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1943,(R Z6724 u70 70),Z1943,Z1943⟩,⟨Z2751,Z7457,Z2751,Z2751⟩,Z3671⟩,⟨⟨(R u88 (R u87 Z1236 87) 88),Z5383,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2203,(R (R Z6900 u64 64) u70 70),Z2203,Z2203⟩,⟨Z2942,Z7769,Z2942,Z2942⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4060 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1276 u26 26),Z5407,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2214 43),(R (R Z6917 u16 16) u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2971 u26 26),Z7777,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4450 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1528 22),Z5670,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2337 45),(R (R Z7021 u64 64) u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3188⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4924 u26 26) u76 76) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5978,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7304 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3395⟩,⟨⟨Z989,(R (R Z5195 u26 26) u90 90),Z989,Z989⟩,⟨(R Z1965 u40 40),Z6739,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2774,Z7463,Z2774,Z2774⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4192,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1371,(R (R Z5603 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u107 Z2237 107),(R Z6936 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7805 u40 40),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u87 Z343 87),Z4498,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1585,Z5717,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7062 u16 16) u40 40),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R (R Z4979 u26 26) u76 76) u90 90),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1778,(R (R Z6100 u64 64) u70 70),Z1778,Z1778⟩,⟨(R u113 Z2605 113),(R Z7345 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3488⟩,⟨⟨(R u88 Z1026 88),Z5250,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1996,Z6786,Z1996,Z1996⟩,⟨(R Z2813 u23 23),Z7536,(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4246,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1418,(R (R Z5621 u26 26) u90 90),Z1418,Z1418⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6960 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u124 Z3097 124)⟩,⟨⟨Z459,Z4568,Z459,Z459⟩,⟨(R u87 Z1612 87),Z5749,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2485,Z7138,Z2485,Z2485⟩,(R u124 Z3296 124)⟩,⟨⟨Z775,(R Z5002 u76 76),Z775,Z775⟩,⟨Z1851,(R Z6348 u64 64),Z1851,Z1851⟩,⟨(R u124 Z2669 124),(R Z7380 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3528⟩,⟨⟨(R u22 Z1102 22),Z5279,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2077,Z6848,Z2077,Z2077⟩,⟨Z2840,Z7603,Z2840,Z2840⟩,Z3823⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4425 u26 26) u90 90),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1493,(R (R Z5641 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u109 Z2319 109),(R (R Z7000 u64 64) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z557 107),Z4644,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u88 Z1653 88),Z5785,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2517 113),(R Z7175 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3321⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z5024 u76 76),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1888,(R Z6578 u40 40),Z1888,Z1888⟩,⟨(R u113 Z2725 113),Z7419,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3619⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5348 u26 26) u90 90),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6872 u40 40),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u88 Z2881 88),(R (R Z7722 u40 40) u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4078 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1293,(R (R Z5590 u26 26) u90 90),Z1293,Z1293⟩,⟨(R u43 Z2221 43),(R (R Z6923 u16 16) u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2978,(R Z7782 u40 40),Z2978,Z2978⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4462 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1549,Z5680,Z1549,Z1549⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7025 u40 40) u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3198⟩,⟨⟨(R u109 Z663 109),(R Z4929 u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1731,(R Z6006 u40 40),Z1731,Z1731⟩,⟨(R u113 Z2553 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3413⟩,⟨⟨Z997,(R (R Z5236 u26 26) u90 90),Z997,Z997⟩,⟨Z1970,(R Z6758 u40 40),Z1970,Z1970⟩,⟨(R Z2783 u86 86),(R Z7475 u40 40),(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4208,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1385,(R (R Z5608 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u107 Z2241 107),(R (R Z6940 u40 40) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),(R Z7816 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u8 Z354 8),Z4514,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u87 Z1600 87),Z5724,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7074,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3238⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4983 u26 26) u76 76) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,(R Z6168 u64 64),Z1782,Z1782⟩,⟨Z2628,(R Z7358 u16 16),Z2628,Z2628⟩,Z3495⟩,⟨⟨Z1031,Z5259,Z1031,Z1031⟩,⟨(R Z2020 u40 40),(R Z6800 u40 40),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2819,Z7580,Z2819,Z2819⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4270,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1434 u26 26),(R (R Z5626 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2306 45),(R (R Z6965 u40 40) u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3101 124)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4584,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u87 Z1616 87),Z5759,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2499 49),Z7142,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u78 Z819 78),(R Z5006 u76 76),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1862 u40 40),Z6414,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2677,(R Z7388 u16 16),Z2677,Z2677⟩,Z3559⟩,⟨⟨(R u22 Z1112 22),Z5290,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2083,Z6852,Z2083,Z2083⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7611 u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,Z3828⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4429 u26 26) u90 90),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1500,(R (R Z5646 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R Z7004 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z586 u16 16),Z4676,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1661,Z5800,Z1661,Z1661⟩,⟨(R u113 Z2521 113),Z7218,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3327⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z5034 u76 76),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1913,(R Z6598 u64 64),Z1913,Z1913⟩,⟨Z2736,Z7444,Z2736,Z2736⟩,Z3637⟩,⟨⟨(R u87 Z1187 87),Z5364,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2175,(R Z6883 u64 64),Z2175,Z2175⟩,⟨(R u88 Z2886 88),(R Z7740 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4092 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1305 u90 90),(R (R Z5594 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2225 43),(R (R Z6927 u16 16) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,Z7787,Z2989,Z2989⟩⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨Z1572,Z5701,Z1572,Z1572⟩,⟨(R u109 Z2363 109),(R Z7029 u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3205⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4939 u26 26) u76 76) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1756,(R Z6042 u70 70),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R Z7324 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3434⟩,⟨⟨Z1004,(R (R Z5240 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1983,(R Z6771 u16 16),Z1983,Z1983⟩,⟨Z2787,Z7492,Z2787,Z2787⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4216,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1395,(R (R Z5612 u26 26) u90 90),Z1395,Z1395⟩,⟨(R u43 Z2247 43),(R (R Z6945 u64 64) u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3079 124),(R Z7833 u40 40),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4532,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1604,Z5731,Z1604,Z1604⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7086,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3261⟩,⟨⟨Z750,(R (R (R Z4987 u26 26) u76 76) u90 90),Z750,Z750⟩,⟨(R u107 Z1815 107),(R Z6278 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2650 u60 60),(R (R Z7364 u16 16) u40 40),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3501⟩,⟨⟨Z1039,Z5268,Z1039,Z1039⟩,⟨Z2026,(R Z6812 u40 40),Z2026,Z2026⟩,⟨(R u87 Z2823 87),Z7589,(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4292,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u124 Z1448 124),(R (R Z5631 u26 26) u90 90),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2310 45),(R (R Z6970 u64 64) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3105⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4605,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1625,Z5766,Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z7151 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5012 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R Z6426 u40 40),Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z7402,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3585⟩,⟨⟨(R (R u22 Z1121 22) u24 24),(R (R Z5340 u26 26) u90 90),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z2092,(R Z6857 u40 40),Z2092,Z2092⟩,⟨Z2869,(R (R Z7622 u40 40) u64 64),Z2869,Z2869⟩,Z3842⟩⟩,⟨⟨⟨Z183,(R (R Z4434 u26 26) u90 90),Z183,Z183⟩,⟨Z1514,Z5653,Z1514,Z1514⟩,⟨(R u109 Z2327 109),(R (R Z7008 u64 64) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3176⟩,⟨⟨(R Z591 u16 16),Z4696,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u88 Z1666 88),Z5828,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u49 Z2525 49),(R Z7264 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3351⟩,⟨⟨(R Z959 u23 23),(R Z5040 u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1930 109),(R Z6708 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2748,Z7454,Z2748,Z2748⟩,Z3653⟩,⟨⟨(R u87 Z1200 87),Z5373,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2195,(R Z6892 u70 70),Z2195,Z2195⟩,⟨(R u49 Z2902 49),(R Z7762 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4106 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1362,(R (R Z5599 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u107 Z2230 107),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3016 43),Z7791,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z326 u23 23),Z4480,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1578,Z5711,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7035 u64 64) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3209⟩,⟨⟨(R u78 Z716 78),(R Z4945 u76 76),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1771,(R Z6068 u70 70),Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R Z7328 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3463⟩,⟨⟨(R u88 Z1020 88),(R (R Z5245 u26 26) u90 90),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1992 u70 70),(R Z6776 u16 16),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2801,Z7532,Z2801,Z2801⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4232,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1410,(R (R Z5617 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u107 Z2270 107),(R (R Z6953 u40 40) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3091 124),(R Z7845 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4548,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1608,Z5739,Z1608,Z1608⟩,⟨Z2481,Z7128,Z2481,Z2481⟩,Z3292⟩,⟨⟨Z758,(R Z4993 u76 76),Z758,Z758⟩,⟨(R u107 Z1828 107),Z6298,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2662 124),(R Z7373 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3517⟩,⟨⟨(R u87 Z1083 87),Z5275,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2046,(R Z6838 u64 64),Z2046,Z2046⟩,⟨(R u87 Z2831 87),(R Z7599 u40 40),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4421 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1467,(R (R Z5636 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u109 Z2314 109),(R Z6993 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u43 Z531 43),Z4620,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5772,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7160 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5019 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1884,Z6442,Z1884,Z1884⟩,⟨(R u113 Z2714 113),Z7414,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3615⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5344 u26 26) u90 90),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R Z2100 u72 72),(R Z6868 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2874,Z7701,Z2874,Z2874⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4442 u26 26) u90 90),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1518,Z5658,Z1518,Z1518⟩,⟨(R u45 Z2331 45),(R Z7012 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u45 Z634 45),Z4729,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u88 Z1671 88),Z5842,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u49 Z2529 49),(R Z7298 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3388⟩,⟨⟨Z970,(R Z5046 u76 76),Z970,Z970⟩,⟨Z1949,(R (R Z6725 u40 40) u70 70),Z1949,Z1949⟩,⟨(R u22 Z2754 22),Z7458,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3672⟩,⟨⟨(R u88 (R (R Z1253 u72 72) u86 86) 88),Z5384,(R u88 (R (R Z1253 u72 72) u86 86) 88),(R u88 (R (R Z1253 u72 72) u86 86) 88)⟩,⟨Z2204,(R (R Z6901 u16 16) u70 70),Z2204,Z2204⟩,⟨Z2946,Z7771,Z2946,Z2946⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4070 u26 26) u76 76) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1278 u26 26),(R (R Z5587 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2216 43),(R (R Z6918 u16 16) u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2972 u26 26) u60 60),Z7778,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4452 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1534 22),Z5671,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2356 109),(R (R Z7022 u40 40) u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3189⟩,⟨⟨(R u109 Z657 109),(R Z4926 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5994,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3397⟩,⟨⟨Z991,Z5198,Z991,Z991⟩,⟨(R Z1966 u40 40),(R Z6742 u40 40),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2777,Z7464,Z2777,Z2777⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4202 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1381,(R (R Z5604 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u107 Z2238 107),(R Z6937 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7807 u40 40) u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u87 Z345 87),Z4500,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1588,Z5718,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7064 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (R Z4980 u26 26) u76 76) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1779,(R Z6108 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2616 113),(R Z7349 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3489⟩,⟨⟨(R u88 Z1027 88),Z5256,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2015,(R Z6787 u40 40),Z2015,Z2015⟩,⟨Z2815,(R Z7538 u64 64),Z2815,Z2815⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1419,(R (R Z5623 u26 26) u90 90),Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R Z6961 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3098 124)⟩,⟨⟨Z463,Z4572,Z463,Z463⟩,⟨(R u87 Z1613 87),Z5752,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2490 49),(R Z7139 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3297 124)⟩,⟨⟨Z776,(R Z5003 u76 76),Z776,Z776⟩,⟨Z1853,Z6350,Z1853,Z1853⟩,⟨(R u124 Z2671 124),(R (R Z7382 u16 16) u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3553⟩,⟨⟨(R u22 Z1103 22),Z5281,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2078,Z6849,Z2078,Z2078⟩,⟨Z2841,(R Z7604 u64 64),Z2841,Z2841⟩,Z3825⟩⟩,⟨⟨⟨Z156,(R (R Z4426 u26 26) u90 90),Z156,Z156⟩,⟨Z1496,(R (R Z5642 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u109 Z2320 109),(R Z7001 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z558 107),Z4648,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1654,Z5788,Z1654,Z1654⟩,⟨(R u113 Z2518 113),(R Z7184 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3322⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z5027 u76 76),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1889,(R Z6580 u40 40),Z1889,Z1889⟩,⟨(R u113 Z2726 113),Z7420,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3620⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5350 u26 26) u90 90),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6873 u40 40) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2882 88),Z7733,(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4080 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1301 u90 90),(R (R Z5591 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2222 43),(R (R Z6924 u16 16) u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2983 124),(R Z7783 u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),(R (R Z4464 u26 26) u90 90),(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨(R u78 Z1555 78),Z5689,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2360 109),(R (R (R Z7026 u40 40) u64 64) u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3199⟩,⟨⟨(R u109 Z664 109),(R Z4930 u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1742,(R Z6007 u40 40),Z1742,Z1742⟩,⟨(R u113 Z2554 113),(R Z7321 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3417⟩,⟨⟨Z998,(R (R Z5237 u26 26) u90 90),Z998,Z998⟩,⟨Z1972,(R Z6764 u16 16),Z1972,Z1972⟩,⟨(R Z2784 u86 86),(R (R Z7478 u40 40) u64 64),(R Z2784 u86 86),(R Z2784 u86 86)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4210,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1388,(R (R Z5609 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u43 Z2243 43),(R Z6941 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3042 107),(R Z7819 u40 40),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4516,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1601,Z5725,Z1601,Z1601⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7076 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3252⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4984 u26 26) u76 76) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,Z6182,Z1784,Z1784⟩,⟨Z2640,(R (R Z7361 u16 16) u64 64),Z2640,Z2640⟩,Z3496⟩,⟨⟨(R u88 Z1032 88),Z5264,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z2021 u40 40),(R Z6805 u64 64),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u87 Z2820 87),Z7584,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4272,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1435 u26 26) u60 60),(R (R Z5627 u26 26) u90 90),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u45 Z2307 45),(R Z6966 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u124 Z3102 124)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4588,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1617,Z5760,Z1617,Z1617⟩,⟨(R u49 Z2505 49),(R Z7144 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u124 Z3303 124)⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z5008 u76 76),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R Z1863 u40 40),Z6416,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2681,(R Z7392 u16 16),Z2681,Z2681⟩,Z3572⟩,⟨⟨(R u22 Z1113 22),Z5291,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2086,Z6853,Z2086,Z2086⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7612 u40 40),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,Z3829⟩⟩,⟨⟨⟨Z161,(R (R Z4430 u26 26) u90 90),Z161,Z161⟩,⟨Z1501,(R (R Z5648 u26 26) u90 90),Z1501,Z1501⟩,⟨(R u109 Z2324 109),(R Z7005 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z587 u16 16),Z4680,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u88 Z1662 88),Z5801,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨Z2522,Z7219,Z2522,Z2522⟩,Z3328⟩,⟨⟨Z936,(R Z5035 u76 76),Z936,Z936⟩,⟨(R u109 Z1918 109),(R Z6599 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u22 Z2738 22),(R Z7447 u40 40),(R u22 Z2738 22),(R u22 Z2738 22)⟩,Z3639⟩,⟨⟨(R u87 Z1188 87),Z5366,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2176,(R (R Z6885 u16 16) u70 70),Z2176,Z2176⟩,⟨Z2887,(R Z7742 u40 40),Z2887,Z2887⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4094 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1306,(R (R Z5596 u26 26) u90 90),Z1306,Z1306⟩,⟨(R u107 Z2226 107),(R (R Z6928 u16 16) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2997 u90 90),Z7788,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u8 Z302 8),Z4472,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1573,Z5707,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7030 u64 64) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3206⟩,⟨⟨(R u78 Z709 78),(R Z4941 u76 76),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1768,(R Z6044 u70 70),Z1768,Z1768⟩,⟨(R u113 Z2558 113),(R Z7325 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3439⟩,⟨⟨Z1005,(R (R Z5241 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1986,(R Z6772 u16 16),Z1986,Z1986⟩,⟨Z2789,Z7493,Z2789,Z2789⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4218,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1407,(R (R Z5613 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2249 43),(R Z6946 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3082 124),(R (R Z7839 u40 40) u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z406,Z4536,Z406,Z406⟩,⟨Z1605,Z5734,Z1605,Z1605⟩,⟨Z2478,Z7087,Z2478,Z2478⟩,Z3262⟩,⟨⟨Z752,(R (R (R Z4989 u26 26) u76 76) u90 90),Z752,Z752⟩,⟨(R u107 Z1818 107),(R Z6284 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2651,(R Z7365 u16 16),Z2651,Z2651⟩,Z3503⟩,⟨⟨(R u22 Z1050 22),Z5269,(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z2038,(R Z6817 u64 64),Z2038,Z2038⟩,⟨Z2827,Z7593,Z2827,Z2827⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4296,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u124 Z1457 124),(R (R Z5632 u26 26) u90 90),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2311 45),(R Z6983 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z512,Z4607,Z512,Z512⟩,⟨Z1626,Z5768,Z1626,Z1626⟩,⟨(R u113 Z2509 113),(R Z7152 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5013 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,Z6430,Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7405 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3598⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),(R (R Z5341 u26 26) u90 90),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R Z2097 u72 72),Z6858,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u88 Z2870 88),Z7627,(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3843⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4436 u26 26) u90 90),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1515,Z5654,Z1515,Z1515⟩,⟨(R u109 Z2328 109),(R Z7009 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨Z1667,Z5830,Z1667,Z1667⟩,⟨(R u49 Z2526 49),(R Z7289 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3352⟩,⟨⟨Z960,(R Z5041 u76 76),Z960,Z960⟩,⟨(R u109 Z1931 109),(R (R Z6715 u16 16) u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u22 Z2749 22),(R Z7455 u40 40),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3654⟩,⟨⟨(R u88 (R u87 Z1232 87) 88),Z5380,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2201,(R (R Z6895 u40 40) u70 70),Z2201,Z2201⟩,⟨(R u113 Z2928 113),(R Z7765 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4108 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1365,(R (R Z5600 u26 26) u90 90),Z1365,Z1365⟩,⟨(R u107 Z2232 107),(R Z6932 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3018 43),(R Z7793 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u87 Z340 87),Z4484,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1579,Z5713,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7036 u64 64) u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3210⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R Z4946 u76 76),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1772,(R Z6070 u70 70),Z1772,Z1772⟩,⟨(R u49 Z2588 49),(R Z7330 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3464⟩,⟨⟨(R u88 Z1021 88),(R (R Z5246 u26 26) u90 90),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1993 u70 70),(R (R Z6778 u16 16) u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2804,(R Z7533 u40 40),Z2804,Z2804⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4236,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1411,(R (R Z5618 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6954 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3093 124),(R Z7851 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4552,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1609 87),Z5745,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2482,Z7129,Z2482,Z2482⟩,Z3293⟩,⟨⟨Z772,(R Z4994 u76 76),Z772,Z772⟩,⟨Z1833,Z6314,Z1833,Z1833⟩,⟨(R u124 Z2663 124),(R Z7374 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3519⟩,⟨⟨(R Z1093 u86 86),Z5276,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2047,Z6839,Z2047,Z2047⟩,⟨(R u87 Z2832 87),Z7600,(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3818⟩⟩,⟨⟨⟨Z139,(R (R Z4422 u26 26) u90 90),Z139,Z139⟩,⟨Z1468,(R (R Z5637 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u109 Z2315 109),(R (R Z6995 u40 40) u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z551 107),Z4628,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5773,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7162 u40 40) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5020 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1885,(R Z6446 u64 64),Z1885,Z1885⟩,⟨(R u113 Z2718 113),Z7415,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3616⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5345 u26 26) u90 90),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R Z2101 u72 72),(R Z6869 u40 40),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u88 Z2876 88),(R Z7704 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4444 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1519,Z5659,Z1519,Z1519⟩,⟨(R u45 Z2332 45),(R Z7014 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4731,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1674,Z5862,Z1674,Z1674⟩,⟨(R u49 Z2530 49),(R Z7299 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3392⟩,⟨⟨(R u87 Z979 87),(R Z5052 u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1950,(R Z6727 u70 70),Z1950,Z1950⟩,⟨Z2762,Z7459,Z2762,Z2762⟩,Z3675⟩,⟨⟨Z1254,Z5385,Z1254,Z1254⟩,⟨Z2206,(R Z6908 u70 70),Z2206,Z2206⟩,⟨Z2952,Z7772,Z2952,Z2952⟩,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4072 u26 26) u76 76) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1279 u26 26),(R (R Z5588 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2217 43),(R (R Z6919 u16 16) u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2973 124),Z7779,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4454 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5678,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2357 109),(R (R Z7023 u40 40) u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3193⟩,⟨⟨(R u109 Z659 109),(R Z4927 u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5996,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7307 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3399⟩,⟨⟨Z992,Z5199,Z992,Z992⟩,⟨(R Z1967 u40 40),(R Z6747 u64 64),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2781,(R Z7468 u40 40),Z2781,Z2781⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4204 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1382,(R (R Z5606 u26 26) u90 90),Z1382,Z1382⟩,⟨(R u107 Z2239 107),(R Z6938 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7811 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u87 Z346 87),Z4508,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1591,Z5721,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7069,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R (R (R Z4981 u26 26) u76 76) u90 90),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1780,Z6118,Z1780,Z1780⟩,⟨(R u113 Z2617 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3491⟩,⟨⟨(R u88 Z1028 88),Z5257,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z2017 u40 40),(R Z6792 u64 64),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u87 Z2817 87),(R Z7563 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1421,(R (R Z5624 u26 26) u90 90),Z1421,Z1421⟩,⟨(R u45 Z2300 45),(R Z6962 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3099 124)⟩,⟨⟨Z474,Z4576,Z474,Z474⟩,⟨Z1614,Z5753,Z1614,Z1614⟩,⟨(R u49 Z2495 49),Z7140,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3298⟩,⟨⟨(R u78 Z806 78),(R Z5004 u76 76),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1858 u40 40),Z6406,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u124 Z2672 124),(R (R Z7384 u16 16) u40 40),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3555⟩,⟨⟨(R u22 Z1104 22),Z5283,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2080,(R Z6850 u40 40),Z2080,Z2080⟩,⟨(R (R Z2863 u24 24) u40 40),Z7607,(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩,Z3826⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4427 u26 26) u90 90),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1497,(R (R Z5643 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u109 Z2321 109),(R Z7002 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z559 u76 76),Z4666,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u88 Z1659 88),Z5792,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2519 113),Z7189,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3324⟩,⟨⟨(R Z932 u86 86),(R Z5028 u76 76),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1890,Z6588,Z1890,Z1890⟩,⟨Z2731,(R Z7422 u64 64),Z2731,Z2731⟩,Z3632⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5351 u26 26) u90 90),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6877 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2884 88),Z7734,(R u88 Z2884 88),(R u88 Z2884 88)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1302 u90 90),(R (R Z5592 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2223 43),(R (R Z6925 u16 16) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2984 124),(R Z7784 u40 40),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u22 (R u8 Z259 8) 22),(R (R Z4466 u26 26) u90 90),(R u22 (R u8 Z259 8) 22),(R u22 (R u8 Z259 8) 22)⟩,⟨(R u78 Z1561 78),Z5691,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2361 109),(R Z7027 u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3202⟩,⟨⟨(R u78 Z698 78),(R Z4935 u76 76),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1754,(R Z6008 u40 40),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z7322 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3418⟩,⟨⟨Z999,(R (R Z5238 u26 26) u90 90),Z999,Z999⟩,⟨Z1975,(R Z6766 u16 16),Z1975,Z1975⟩,⟨(R Z2785 u86 86),Z7483,(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1389,(R (R Z5610 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u43 Z2244 43),(R Z6942 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3044 107),(R (R Z7822 u40 40) u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4520,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1602,Z5728,Z1602,Z1602⟩,⟨(R (R Z2458 u16 16) u64 64),Z7078,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3258⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4985 u26 26) u76 76) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R Z6242 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,(R Z7362 u16 16),Z2647,Z2647⟩,Z3498⟩,⟨⟨(R u88 Z1033 88),Z5266,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2022,Z6809,Z2022,Z2022⟩,⟨Z2821,(R Z7587 u64 64),Z2821,Z2821⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4280,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1437 u26 26) u60 60),(R (R Z5628 u26 26) u90 90),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u45 Z2308 45),(R Z6967 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u78 Z492 78),Z4600,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u87 Z1618 87),Z5763,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2506 113),(R Z7146 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3304⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5010 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1870,Z6418,Z1870,Z1870⟩,⟨(R u49 Z2682 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3575⟩,⟨⟨(R u22 Z1114 22),Z5302,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2087,Z6854,Z2087,Z2087⟩,⟨Z2867,(R Z7618 u40 40),Z2867,Z2867⟩,Z3830⟩⟩,⟨⟨⟨Z165,(R (R Z4431 u26 26) u90 90),Z165,Z165⟩,⟨Z1510,(R (R Z5649 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u109 Z2325 109),(R Z7006 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3153⟩,⟨⟨(R Z588 u16 16),Z4688,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1663,Z5816,Z1663,Z1663⟩,⟨(R u49 Z2523 49),Z7258,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3333⟩,⟨⟨(R Z957 u23 23),(R Z5036 u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1924 109),(R Z6600 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2745,Z7449,Z2745,Z2745⟩,Z3641⟩,⟨⟨(R u87 Z1190 87),Z5367,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2177,(R Z6886 u70 70),Z2177,Z2177⟩,⟨Z2893,(R Z7755 u40 40),Z2893,Z2893⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4100 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1360,(R (R Z5597 u26 26) u90 90),Z1360,Z1360⟩,⟨(R u107 Z2228 107),(R (R Z6929 u16 16) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,Z7789,Z2999,Z2999⟩⟩,⟨⟨(R u8 Z305 8),Z4474,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1575,Z5709,Z1575,Z1575⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7031 u70 70),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3207⟩,⟨⟨(R u78 Z710 78),(R Z4942 u76 76),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1769,(R Z6050 u70 70),Z1769,Z1769⟩,⟨Z2575,(R (R Z7326 u16 16) u40 40),Z2575,Z2575⟩,Z3460⟩,⟨⟨Z1009,(R (R Z5242 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1990,(R (R Z6773 u16 16) u40 40),Z1990,Z1990⟩,⟨Z2792,Z7522,Z2792,Z2792⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4220,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1408,(R (R Z5615 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u43 Z2251 43),(R Z6950 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3087 124),(R (R Z7841 u40 40) u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4540,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1606 87),Z5736,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2479,Z7098,Z2479,Z2479⟩,Z3263⟩,⟨⟨Z755,(R (R (R Z4990 u26 26) u76 76) u90 90),Z755,Z755⟩,⟨(R u107 Z1819 107),(R (R Z6290 u16 16) u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2652 u60 60),(R Z7366 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3505⟩,⟨⟨(R Z1068 u23 23),Z5270,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2043,Z6830,Z2043,Z2043⟩,⟨(R u87 Z2828 87),Z7597,(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4308,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z5633 u26 26) u90 90),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2312 45),(R Z6984 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u43 Z519 43),Z4608,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5769,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2510 113),(R Z7158 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5014 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1881,Z6434,Z1881,Z1881⟩,⟨(R u113 Z2712 113),Z7412,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3613⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),(R (R Z5342 u26 26) u90 90),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R Z2098 u72 72),(R Z6862 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2872,(R Z7629 u64 64),Z2872,Z2872⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4438 u26 26) u90 90),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1516,Z5655,Z1516,Z1516⟩,⟨Z2329,(R (R Z7010 u40 40) u70 70),Z2329,Z2329⟩,(R Z3180 u64 64)⟩,⟨⟨(R u45 Z631 45),Z4708,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u88 Z1668 88),Z5834,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u49 Z2527 49),(R Z7293 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3357⟩,⟨⟨(R Z962 u23 23),(R Z5043 u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1939,(R Z6722 u70 70),Z1939,Z1939⟩,⟨(R u22 Z2750 22),Z7456,(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3665⟩,⟨⟨(R u88 (R u87 Z1234 87) 88),Z5382,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2202,(R Z6897 u70 70),Z2202,Z2202⟩,⟨(R u113 Z2937 113),(R Z7767 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4114 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1368,(R (R Z5601 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u107 Z2233 107),(R Z6933 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3019 43),(R Z7795 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z341,Z4492,Z341,Z341⟩,⟨Z1582,Z5715,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7053 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3211⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4947 u76 76),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1774,(R Z6088 u70 70),Z1774,Z1774⟩,⟨(R u113 Z2602 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3465⟩,⟨⟨(R u88 Z1022 88),Z5247,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1994 u70 70),Z6784,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2809 u23 23),Z7534,(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4238,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1412,(R (R Z5619 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u107 Z2273 107),(R Z6955 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z449 65),Z4556,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1610,Z5746,Z1610,Z1610⟩,⟨Z2483,(R Z7131 u40 40),Z2483,Z2483⟩,Z3294⟩,⟨⟨Z773,(R Z4998 u76 76),Z773,Z773⟩,⟨Z1837,Z6316,Z1837,Z1837⟩,⟨(R u124 Z2665 124),(R (R Z7376 u16 16) u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3521⟩,⟨⟨(R u22 Z1100 22),Z5277,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2048,(R Z6842 u40 40),Z2048,Z2048⟩,⟨(R u87 Z2833 87),Z7601,(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3820⟩⟩,⟨⟨⟨Z141,(R (R Z4423 u26 26) u90 90),Z141,Z141⟩,⟨Z1471,(R (R Z5638 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u109 Z2316 109),(R Z6996 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z554 107),Z4632,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5781,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7169 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3319⟩,⟨⟨Z883,(R Z5022 u76 76),Z883,Z883⟩,⟨Z1886,(R Z6448 u64 64),Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R Z7417 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3617⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5346 u26 26) u90 90),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6870 u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2879 88),Z7708,(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4446 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1521 22),Z5661,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2334 45),(R (R Z7015 u64 64) u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3185⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4732,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1678,Z5864,Z1678,Z1678⟩,⟨(R u49 Z2531 49),(R (R Z7301 u16 16) u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3393⟩,⟨⟨Z982,(R Z5053 u76 76),Z982,Z982⟩,⟨Z1962,(R (R Z6730 u64 64) u70 70),Z1962,Z1962⟩,⟨Z2768,(R Z7460 u64 64),Z2768,Z2768⟩,Z3677⟩,⟨⟨Z1273,Z5388,Z1273,Z1273⟩,⟨(R u43 Z2212 43),(R Z6909 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7775 u64 64),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩,(R Z4054 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28509 ok28509)
