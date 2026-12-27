import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36958 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020102023849020457020) (lf 129750962896908) (lf 57349)) (node (lf 1400995) (lf 1144008874291871788) (lf 8707709980683172020280) (lf 1400995)) (node (lf 94905178124558541550665770) (lf 819742001653530654) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827015) (lf 139651802185806) (lf 1827015) (lf 1827015))) (node (node (lf 92918464454791) (lf 3244321) (lf 855765301651292180) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 684626312090026000) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12953567420) (lf 7822338313941447966760) (lf 12953567420) (lf 12953567420)) (node (lf 1843423) (lf 122607894986800) (lf 1843423) (lf 1843423))) (node (node (lf 6420178585566483398790) (lf 3473749) (lf 6567806593440074252326) (lf 6420178585566483398790)) (node (lf 61027123585039) (lf 8265006115321614434320) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560226109437932765320) (lf 109962840309806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 8560036922513145774088) (lf 16577847527) (lf 16577847527))) (node (node (lf 12282159239) (lf 819744752043212816) (lf 1044928580629102634) (lf 12282159239)) (node (lf 1499191) (lf 864774695634288664) (lf 1499191) (lf 1499191)) (node (lf 53331750412305) (lf 116556286296122) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144045712696787118) (lf 846766893925957644) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 1597579) (lf 1148553160883421374) (lf 801718807587864590) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 109962102112314) (lf 7674701321951836094524) (lf 88858040197222780681601030)) (node (lf 35738356244527) (lf 864777997927317534) (lf 35738356244527) (lf 35738356244527)) (node (lf 8120901657) (lf 122604674351112) (lf 8120901657) (lf 8120901657))) (node (node (lf 7379454313395251101828) (lf 3522863) (lf 765702099828031524) (lf 7379454313395251101828)) (node (lf 1417261) (lf 7379409277394614468624) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 7600878308063751618604) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 101163660369976) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140957193) (lf 3514795) (lf 7010591501604692099110) (lf 1140957193)) (node (lf 1071961176664227982) (lf 927820696129224720) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 42336231399437) (lf 12214288438) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541542600) (lf 8707664918298619166728) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 972878684850667668) (lf 878307490654584856) (lf 1062950674377408560) (lf 972878684850667668)) (node (lf 105015642841255) (lf 7600959361861928157208) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085524113) (lf 918839885153534016) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121131093) (lf 801734195516096524) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13221568645) (lf 3227907) (lf 6789140490831622602772) (lf 13221568645)) (node (lf 26940786663461) (lf 1144019869408149568) (lf 1044938476233752636) (lf 26940786663461)) (node (lf 69823216672815) (lf 116558836432926) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827037) (lf 1098959680724262932) (lf 1827037) (lf 1827037))) (node (node (lf 9887652990688889487364) (lf 3522871) (lf 1062939679261065252) (lf 9887652990688889487364)) (node (lf 59926672416781) (lf 774698304637599760) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503843527) (lf 109962706092076) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 1099008059235991635) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403094675) (lf 3162479) (lf 801734195516145706) (lf 10403094675)) (node (lf 7717969971) (lf 7526983234382605828120) (lf 7717969971) (lf 7717969971)) (node (lf 990906280989769924) (lf 9371864823832450269238) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846282987) (lf 7674701293364533772296) (lf 16846282987) (lf 16846282987))) (node (node (lf 120958896783508) (lf 878294296917508126) (lf 1062977062656868400) (lf 120958896783508)) (node (lf 35737953558569) (lf 1008889887468552216) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632900) (lf 9371864833728054919240) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 130849266073612) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 1062930883168043028) (lf 13355835527)) (node (lf 31339370061833) (lf 13826023502) (lf 9003074065242245660740) (lf 31339370061833)) (node (lf 1144019871287591070) (lf 9371765736944066543656) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6510321749) (lf 91268055818278) (lf 6510321749) (lf 6510321749))) (node (node (lf 87420906365067) (lf 3162439) (lf 8707709969688055742500) (lf 87420906365067)) (node (lf 34637904994347) (lf 7527091316375616405520) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485877768) (lf 1008900882584829996) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 639585917098639368) (lf 16443613413) (lf 16443613413))) (node (node (lf 954846693886673028) (lf 3391869) (lf 8707691958588081111082) (lf 954846693886673028)) (node (lf 3422855189) (lf 94568200896536) (lf 3422855189) (lf 3422855189)) (node (lf 114912858300559) (lf 1144019866924613690) (lf 114912858300559) (lf 114912858300559)) (node (lf 1067481769849749676) (lf 936826793187459084) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6509813785) (lf 1008898686447255592) (lf 855781794325708850) (lf 6509813785)) (node (lf 101717107875993) (lf 8264916051025648255006) (lf 101717107875993) (lf 101717107875993)) (node (lf 974937) (lf 9371873843126332932172) (lf 974937) (lf 974937)) (node (lf 113643749955258445950812216) (lf 101163660148748) (lf 113643749955258445950812216) (lf 113643749955258445950812216))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975227967) (lf 738668407435853838) (lf 77978150488493595035746308)) (node (lf 2751766533) (lf 13087653934) (lf 855785092860592184) (lf 2751766533)) (node (lf 4362575931) (lf 918821190502924318) (lf 4362575931) (lf 4362575931)) (node (lf 2023575) (lf 14228062292) (lf 2023575) (lf 2023575))) (node (node (lf 84122371432581) (lf 3309861) (lf 9003074038853966594068) (lf 84122371432581)) (node (lf 25841543503883) (lf 7600743184681767469072) (lf 25841543503883) (lf 25841543503883)) (node (lf 581699) (lf 123156577386536) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 129757338239024) (lf 1843297) (lf 1843297))) (node (node (lf 7600842271574581174406) (lf 3424599) (lf 801731996492890150) (lf 7600842271574581174406)) (node (lf 131403384971431) (lf 7527172381168909221904) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 116559910174766) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 7674611221371986198536) (lf 15503777959) (lf 15503777959))) (node (node (lf 3825410069) (lf 918841536031588368) (lf 1098971776157646890) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 1008889885857628184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750363153) (lf 1144037459110920250) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 1044925280483049484) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1089541) (lf 8658083905) (lf 8560136005003482988558) (lf 1089541)) (node (lf 100617059377319) (lf 123156241842234) (lf 855787291883847740) (lf 100617059377319)) (node (lf 35738356211743) (lf 7822320294045380313118) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 14160363532) (lf 15101272265) (lf 15101272265))) (node (node (lf 1138699) (lf 3309873) (lf 7010528450110397169700) (lf 1138699)) (node (lf 59926672416811) (lf 8264852992934283558928) (lf 59926672416811) (lf 59926672416811)) (node (lf 125908377182341) (lf 9371765739143089799212) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 855787288863948860) (lf 1876163) (lf 1876163))) (node (node (lf 5435957261) (lf 3309923) (lf 8560136018197622521894) (lf 5435957261)) (node (lf 26941189333009) (lf 954842293893496848) (lf 26941189333009) (lf 26941189333009)) (node (lf 59928820162573) (lf 105565330604086) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108541313192) (lf 7231952413996934955016) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1269787) (lf 954852741401444376) (lf 936852081955274800) (lf 1269787)) (node (lf 135802505322663) (lf 900803496411463704) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008921229322190992) (lf 116561118134336) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443654356) (lf 882798990016725004) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 882795696851320965) (lf 3350935) (lf 9002749779680795328532) (lf 882795696851320965)) (node (lf 31339370061863) (lf 1008916278633300040) (lf 9003083068043453907004) (lf 31339370061863)) (node (lf 106115691372703) (lf 1008893186003435550) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810587) (lf 122606552743972) (lf 1810587) (lf 1810587))) (node (node (lf 9887797121270128132100) (lf 3391803) (lf 6789203550022498926628) (lf 9887797121270128132100)) (node (lf 59927477723149) (lf 94567664025616) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120453701) (lf 8265060173910305767468) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 134154579607668) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 882798990016774186) (lf 7748434236364146507923)) (node (lf 100067571941522) (lf 711652312061558808) (lf 100067571941522) (lf 100067571941522)) (node (lf 1062970472298815684) (lf 954863184614424630) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15772246187) (lf 8560226073697495678984) (lf 15772246187) (lf 15772246187))) (node (node (lf 1302559) (lf 864780749256523806) (lf 1099008059235991600) (lf 1302559)) (node (lf 66524279136281) (lf 1143997876692516888) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704738771141) (lf 927851482454802504) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783927) (lf 846774590507466764) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1122313) (lf 3211535) (lf 6936777493816350752788) (lf 1122313)) (node (lf 101716168335525) (lf 116561319755860) (lf 1044949471350030416) (lf 101716168335525)) (node (lf 4362592305) (lf 954855485616898088) (lf 4362592305) (lf 4362592305)) (node (lf 761941) (lf 950360687853895722) (lf 761941) (lf 761941))) (node (node (lf 96216999387271) (lf 3457353) (lf 9002866882067200196644) (lf 96216999387271)) (node (lf 26941189316623) (lf 819734305072136208) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 1144008871808794668) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 7674512142180183867400) (lf 16443547813) (lf 16443547813))) (node (node (lf 3691192343) (lf 3539325) (lf 8707709972986590625834) (lf 3691192343)) (node (lf 4094107669) (lf 95667712540696) (lf 4094107669) (lf 4094107669)) (node (lf 131405532684431) (lf 1008916274136809530) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584176538450182190) (lf 81367081844748) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 4362280977) (lf 819749701120606252) (lf 8707800049377184710706) (lf 4362280977)) (node (lf 105565532897432) (lf 6715398556030482104350) (lf 105565532897432) (lf 105565532897432)) (node (lf 974919) (lf 9371900864724097204300) (lf 974919) (lf 974919)) (node (lf 2056315) (lf 1071960072789655564) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 115457138711701987074490430) (lf 738668412804562958) (lf 1335429)) (node (lf 125905692598437) (lf 954870335600754742) (lf 936849886153408568) (lf 125905692598437)) (node (lf 4094124077) (lf 10603675678) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 139653010145376) (lf 5973385289) (lf 5973385289))) (node (node (lf 110511187370117) (lf 3227943) (lf 747687701318516772) (lf 110511187370117)) (node (lf 90068884532266470469812234) (lf 684626316250775568) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1613893) (lf 6715398563727063498796) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 950360688390766642) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1140973581) (lf 3391835) (lf 1062940778772693030) (lf 1140973581)) (node (lf 105015105872015) (lf 900799098364952592) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302214667) (lf 9371954891426951331886) (lf 5302214667) (lf 5302214667)) (node (lf 66527500509225) (lf 846751500763267080) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 101715094462613) (lf 13087408144) (lf 882803388063301680) (lf 101715094462613)) (node (lf 101717107957927) (lf 7379562404179991855128) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 7600959383852160712768) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846348531) (lf 90168543707148) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 4630585349) (lf 8658034785) (lf 846754803861651470) (lf 4630585349)) (node (lf 127005875314855) (lf 10939727930) (lf 882808889648119868) (lf 127005875314855)) (node (lf 69823350956063) (lf 9371846796239801221150) (lf 69823350956063) (lf 69823350956063)) (node (lf 778333) (lf 8590614540) (lf 778333) (lf 778333))) (node (node (lf 5033287691) (lf 3391797) (lf 765702105196740644) (lf 5033287691)) (node (lf 33538124898317) (lf 756683906128085008) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412670170696942895236) (lf 11543199788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 103362683723836) (lf 1892547) (lf 1892547))) (node (node (lf 5436219409) (lf 3228009) (lf 846767998001184806) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 9664659472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100344827939109294114947084) (lf 7600959378354602573878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742795) (lf 828737106817253384) (lf 7315742795) (lf 7315742795))) (node (node (lf 1269907) (lf 10939990040) (lf 1098981670956531760) (lf 1269907)) (node (lf 9076626847213796245654) (lf 918817894920978456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696403) (lf 1008911877701107776) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 97859890708492) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 765693303735009300) (lf 2617368583)) (node (lf 57728185999399) (lf 927853686511222860) (lf 9002947961154144174142) (lf 57728185999399)) (node (lf 140200686117023) (lf 1144001175227400222) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 1062972118612672548) (lf 1728715) (lf 1728715))) (node (node (lf 43432789811215) (lf 3350935) (lf 9002812838871671652388) (lf 43432789811215)) (node (lf 130304812884133) (lf 783705503892357136) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 8265069181109560524844) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 738665108095467528) (lf 7315693605) (lf 7315693605))) (node (node (lf 5704425477) (lf 3424633) (lf 6789203553321033809962) (lf 5704425477)) (node (lf 1089971177395601554) (lf 92369177608216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523106831) (lf 9371954895824997842998) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 1044909888931430408) (lf 7315497005) (lf 7315497005))) (node (node (lf 105014032031887) (lf 918841536971112478) (lf 8707691962986127622194) (lf 105014032031887)) (node (lf 8120639529) (lf 8264898036627138740254) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 9371900862525073948744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440295481) (lf 1062947375842476044) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 40133852274697) (lf 3408153) (lf 801722106122747924) (lf 40133852274697)) (node (lf 128105521160359) (lf 123158389522528) (lf 9003074085033454960744) (lf 128105521160359)) (node (lf 4362543153) (lf 8265006128515753967656) (lf 4362543153) (lf 4362543153)) (node (lf 1843421) (lf 1044951123436044330) (lf 1843421) (lf 1843421))) (node (node (lf 113811198713999) (lf 3359055) (lf 8707908128071660404772) (lf 113811198713999)) (node (lf 61026184060943) (lf 918813493921529872) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455598217) (lf 864786790262194222) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 738665108900970504) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268893331) (lf 3441023) (lf 8707718980185845383210) (lf 10268893331)) (node (lf 7852204053) (lf 7084369463003828371480) (lf 7852204053) (lf 7852204053)) (node (lf 8781650092566125265038) (lf 1008918473160097850) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485231) (lf 1062930883167813644) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1297071879068254224) (lf 900814494413422636) (lf 1044932978675613746) (lf 1297071879068254224)) (node (lf 34638710399027) (lf 95668115193886) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 13691191372) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 104462195081228) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1335431) (lf 140204310388927) (lf 846754799298150414) (lf 1335431)) (node (lf 8412490009117514285188) (lf 13087719478) (lf 1062950675720011832) (lf 8412490009117514285188)) (node (lf 12953559213) (lf 7527136360068471586846) (lf 12953559213) (lf 12953559213)) (node (lf 8120967257) (lf 846751502306869256) (lf 8120967257) (lf 8120967257))) (node (node (lf 110512261177481) (lf 3195179) (lf 8560036937906308562980) (lf 110512261177481)) (node (lf 1053937981860438178) (lf 6420178585559972954128) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 97926681115941660810297348) (lf 9371729710346070769708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 116010423156786) (lf 843877) (lf 843877))) (node (node (lf 26939175854089) (lf 3375457) (lf 8560090982201348735014) (lf 26939175854089)) (node (lf 855780147877691534) (lf 918813496874467344) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8634004080183119200394) (lf 900819985864540214) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196222757367775272) (lf 1098953083654111240) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 119309428007061) (lf 878296495538143256) (lf 97865125216304) (lf 119309428007061)) (node (lf 105015777091735) (lf 105563317338136) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573265) (lf 900825486644019264) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 846767993437601804) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 1098956382994857998) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 12886237248) (lf 936852085176664124) (lf 8486285992611741450374)) (node (lf 34638576082975) (lf 9371864810638310735902) (lf 34638576082975) (lf 34638576082975)) (node (lf 680011) (lf 122605076348942) (lf 680011) (lf 680011))) (node (node (lf 11476885643) (lf 3359031) (lf 855774093315014692) (lf 11476885643)) (node (lf 26941055082509) (lf 92368640737296) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 7527172396562072010796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 122608700883012) (lf 1925283) (lf 1925283))) (node (node (lf 13959831694) (lf 3195245) (lf 9003056034351061729318) (lf 13959831694)) (node (lf 11215908654132681310224) (lf 6715326495137909162008) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 130306155323589) (lf 7822338321638029361206) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 8707709954294892953608) (lf 16040960235) (lf 16040960235))) (node (node (lf 12684845205) (lf 89620399194136) (lf 1062957271447273520) (lf 12684845205)) (node (lf 4362543159) (lf 116558433779736) (lf 4362543159) (lf 4362543159)) (node (lf 1990867) (lf 1144019866925072448) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 107756703318028) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 9002776801278559600660) (lf 10134560903)) (node (lf 57727649128485) (lf 13691805772) (lf 1098982771273924670) (lf 57727649128485)) (node (lf 140200551768223) (lf 783718702192640040) (lf 140200551768223) (lf 140200551768223)) (node (lf 1663131) (lf 950352991003951142) (lf 1663131) (lf 1663131))) (node (node (lf 81604190059559036492267526) (lf 3178821) (lf 8707691955289546227748) (lf 81604190059559036492267526)) (node (lf 129754989961386) (lf 783705508053106704) (lf 129754989961386) (lf 129754989961386)) (node (lf 57729259970569) (lf 116559775957036) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 882780298318807048) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268876933) (lf 3539321) (lf 9002812842170206535722) (lf 10268876933)) (node (lf 7852204083) (lf 774702702684110872) (lf 7852204083) (lf 7852204083)) (node (lf 100948774286038799349235726) (lf 954868679756480570) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307833233612) (lf 738668406630367244) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 999903581552427150) (lf 89620801847326) (lf 8707709977384637136946) (lf 999903581552427150)) (node (lf 66524816023577) (lf 774706001218994206) (lf 66524816023577) (lf 66524816023577)) (node (lf 9003002017000365523092) (lf 13422755912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926621024313) (lf 936849882931986444) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 79791760605864921497911300) (lf 3359007) (lf 8707709960891962720276) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 139648916504696) (lf 1099008060041363564) (lf 128104447385737)) (node (lf 106115691421881) (lf 7527172394363048755240) (lf 106115691421881) (lf 106115691421881)) (node (lf 794719) (lf 93467078975530) (lf 794719) (lf 794719))) (node (node (lf 96217938911367) (lf 3293521) (lf 1062939680603734052) (lf 96217938911367)) (node (lf 61027123585067) (lf 9664151568) (lf 61027123585067) (lf 61027123585067)) (node (lf 119311039013001) (lf 1144009971319914542) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 738665114269679624) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671546515) (lf 878285499884830736) (lf 882798994043469866) (lf 10671546515)) (node (lf 7852040213) (lf 8264961083723387158552) (lf 7852040213) (lf 7852040213)) (node (lf 53331750412365) (lf 954876376337989690) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773255855) (lf 765702099425329164) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 352291) (lf 11544059948) (lf 1098976174204158002) (lf 352291)) (node (lf 34638576050203) (lf 7379517371482252951582) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777815) (lf 116562057658446) (lf 1777815) (lf 1777815)) (node (lf 7852630077) (lf 1099005860212703244) (lf 7852630077) (lf 7852630077)))))) (node (node (node (node (node (lf 90117) (lf 14020074998952721350716) (lf 130850474541068) (lf 90117)) (node (lf 1466531) (lf 1144021519279570988) (lf 8781496956978144444472) (lf 1466531)) (node (lf 94905178124558541550665754) (lf 9371765731446508404766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 123159530176596) (lf 1826967) (lf 1826967))) (node (node (lf 110510650499207) (lf 3178789) (lf 882786899415564308) (lf 110510650499207)) (node (lf 1044936279962468488) (lf 7084234350616960499728) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12953567416) (lf 112161460944936) (lf 12953567416) (lf 12953567416)) (node (lf 1827023) (lf 122608163455024) (lf 1827023) (lf 1827023))) (node (node (lf 7600770206283894702214) (lf 3490133) (lf 6936741474914936373286) (lf 7600770206283894702214)) (node (lf 91277957943850287122169870) (lf 105562780467216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262138234951729288) (lf 8265060175009817395246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 747672313524437000) (lf 16040911047) (lf 16040911047))) (node (node (lf 6715326495144419672198) (lf 864780748316999696) (lf 9003074050948594499626) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 900803493190123544) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395977) (lf 1144030862041055290) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712428351662) (lf 855774093314916364) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 828740405352136718) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 109964249595962) (lf 8707718990081450033212) (lf 88859811120685952419553314)) (node (lf 35738356244511) (lf 9371810767442782191646) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 116009482878988) (lf 15101272277) (lf 15101272277))) (node (node (lf 7379454317793297612932) (lf 3178801) (lf 6567806592340562624548) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 7526983229984559317008) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111478853765) (lf 8264961094718503436332) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 116010825809976) (lf 1892581) (lf 1892581))) (node (node (lf 26939175837705) (lf 3162467) (lf 8560118003799113007142) (lf 26939175837705)) (node (lf 35737416622125) (lf 9371873810140984098832) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551710733) (lf 100063611666486) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108541542568) (lf 9002812823478508863496) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7969822186296669536392) (lf 900809545872900120) (lf 1098979471933243440) (lf 7969822186296669536392)) (node (lf 135802505322675) (lf 7822320290746845429784) (lf 135802505322675) (lf 135802505322675)) (node (lf 1008921229322191048) (lf 9371864829330008408128) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958549) (lf 828755793682972684) (lf 958549) (lf 958549)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 6936714443421567451156) (lf 11074183301)) (node (lf 31338833174565) (lf 918844288233209928) (lf 8781713131959281877052) (lf 31338833174565)) (node (lf 69823216672799) (lf 954849990474891294) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810643) (lf 122605479657492) (lf 1810643) (lf 1810643))) (node (node (lf 9887797105876965343236) (lf 3227961) (lf 1071946878650023972) (lf 9887797105876965343236)) (node (lf 33538124849165) (lf 7379472327789397770256) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893165191) (lf 900814491527741484) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 1099008059235991647) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3211631) (lf 828755793683021866) (lf 12013707411)) (node (lf 3959840787) (lf 7822131139562495524888) (lf 3959840787) (lf 3959840787)) (node (lf 1062963875027697860) (lf 113261912113206) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943819) (lf 855758704581525512) (lf 16040943819) (lf 16040943819))) (node (node (lf 14765490330) (lf 774708756708950046) (lf 1099005860212703280) (lf 14765490330)) (node (lf 35737953558553) (lf 9371954879332323426328) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762089264516544363790356) (lf 7822347338732888768584) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783987) (lf 134148203610124) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208417415) (lf 3293453) (lf 1098959680723877908) (lf 11208417415)) (node (lf 57728186064937) (lf 14228414548) (lf 1062957272789778500) (lf 57728186064937)) (node (lf 1144019320927797406) (lf 864783491727310888) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321741) (lf 122606687617062) (lf 6510321741) (lf 6510321741))) (node (node (lf 96216999387275) (lf 3375433) (lf 9002857874867945439268) (lf 96216999387275)) (node (lf 26941189349391) (lf 7600878292670588829712) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135754527527676485861384) (lf 9371954890327439704108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 6936615357632695353352) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237015) (lf 3416479) (lf 9002839863767970807850) (lf 1237015)) (node (lf 7852154917) (lf 774702706844860440) (lf 7852154917) (lf 7852154917)) (node (lf 131405666967751) (lf 918844280247222330) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307430383788) (lf 78073915621388) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 4362330129) (lf 13087604776) (lf 8707746006181656166450) (lf 4362330129)) (node (lf 106115288604825) (lf 94568603549726) (lf 106115288604825) (lf 106115288604825)) (node (lf 729111) (lf 8265096220299510841420) (lf 729111) (lf 729111)) (node (lf 113643491687329514818043960) (lf 882808885621522444) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1106053) (lf 115457138711704186634747998) (lf 6567779558648170446862) (lf 1106053)) (node (lf 3020201989) (lf 95668451344430) (lf 9002893914660080746552) (lf 3020201989)) (node (lf 4362575931) (lf 927828389891883038) (lf 4362575931) (lf 4362575931)) (node (lf 9076798002143725928598) (lf 139652204838996) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 92918464454789) (lf 3326245) (lf 1062930884510711828) (lf 92918464454789)) (node (lf 90067113590792198824411146) (lf 7822104113566684741648) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1614019) (lf 9371954888128416448552) (lf 1614019) (lf 1614019)) (node (lf 8657838161) (lf 130856849883184) (lf 8657838161) (lf 8657838161))) (node (node (lf 7600842271574514024582) (lf 3490135) (lf 828753594659766310) (lf 7600842271574514024582)) (node (lf 105015105904783) (lf 7600959357463881646096) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302231115) (lf 954858786567913518) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 8707628889501600137224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 31337759285257) (lf 1008913528579162128) (lf 828760191729549360) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 10201022488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396644407632502259728) (lf 983098) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577896691) (lf 1062939679260966924) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 872488965) (lf 70927023808609) (lf 8707709957593427836942) (lf 872488965)) (node (lf 96218610196615) (lf 123158389325882) (lf 7674728343549600366652) (lf 96218610196615)) (node (lf 69823350956087) (lf 8265042151815214858270) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272217) (lf 14965669900) (lf 15101272217) (lf 15101272217))) (node (node (lf 1006739467) (lf 3326257) (lf 8560054952304818077732) (lf 1006739467)) (node (lf 33538124898341) (lf 86871082516496) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670172896167502018) (lf 900814488306401324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 1062965523153518652) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398541) (lf 3342691) (lf 8707709970787567370278) (lf 44533509398541)) (node (lf 35737416622097) (lf 123154966773776) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551661581) (lf 864791192066850870) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108407095464) (lf 7674674271766769500168) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3959676955) (lf 954870333587488792) (lf 1044938474622779440) (lf 3959676955)) (node (lf 7010591510958326464662) (lf 9371846792941266337816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322158224) (lf 954868682172563520) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 134706416615636) (lf 1062942977795899404) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1105927) (lf 3482023) (lf 738671711339446292) (lf 1105927)) (node (lf 26940786663433) (lf 13423370312) (lf 1071960073998024764) (lf 26940786663433)) (node (lf 140200686117047) (lf 9371954882630858309662) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827019) (lf 950357388916310052) (lf 1827019) (lf 1827019))) (node (node (lf 9887797121270329483268) (lf 3440955) (lf 6936777502612443775012) (lf 9887797121270329483268)) (node (lf 103915460059301) (lf 774698308798349328) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729259987013) (lf 112161729380396) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 134149009473631) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3252619) (lf 1062942977795948586) (lf 1220629)) (node (lf 133053122240674) (lf 9371657641756916432920) (lf 133053122240674) (lf 133053122240674)) (node (lf 1695823) (lf 9371900852629469298742) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 8707800026287440527368) (lf 1941613) (lf 1941613))) (node (node (lf 4228112407) (lf 878307491057238046) (lf 129750962896944) (lf 4228112407)) (node (lf 4362543145) (lf 756691602709479454) (lf 4362543145) (lf 4362543145)) (node (lf 134704738771093) (lf 9371873840927309676616) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 855781789896425484) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40133852209159) (lf 3293455) (lf 7010564470111323176980) (lf 40133852209159)) (node (lf 92919941079177) (lf 15033720928) (lf 1062963869859545168) (lf 92919941079177)) (node (lf 70922862583857) (lf 1008898681950650408) (lf 70922862583857) (lf 70922862583857)) (node (lf 761933) (lf 950363986388828202) (lf 761933) (lf 761933))) (node (node (lf 113809185431687) (lf 3375437) (lf 855774097744314404) (lf 113809185431687)) (node (lf 61026184060967) (lf 9371765723749927010320) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 819750793585803310) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 8707529810309797806088) (lf 15369543845) (lf 15369543845))) (node (node (lf 3691175955) (lf 3359103) (lf 8781496949281563050026) (lf 3691175955)) (node (lf 7852236857) (lf 783709906099617816) (lf 7852236857) (lf 7852236857)) (node (lf 8781650092566125297862) (lf 13422362682) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503516619794991923246) (lf 801722100888010764) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6509764625) (lf 878301994438541356) (lf 9002947954557074407474) (lf 6509764625)) (node (lf 101717040758936) (lf 783713200473751582) (lf 101717040758936) (lf 101717040758936)) (node (lf 581655) (lf 123158993305676) (lf 581655) (lf 581655)) (node (lf 1040507) (lf 1098981670956531724) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597573) (lf 115457101795695841518534718) (lf 6936723447322287325198) (lf 1597573)) (node (lf 125905424130181) (lf 1008906383028650038) (lf 9003056044246666379320) (lf 125905424130181)) (node (lf 532541) (lf 86869472133150) (lf 532541) (lf 532541)) (node (lf 8120901717) (lf 17046683768) (lf 8120901717) (lf 8120901717))) (node (node (lf 110512261111941) (lf 3309863) (lf 6567788577942053109796) (lf 110512261111941)) (node (lf 96218878664843) (lf 9371630615761105649680) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734412161093) (lf 783720897055146028) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095064) (lf 1062972119552196658) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 26939175854093) (lf 3440987) (lf 1098969576328527910) (lf 26939175854093)) (node (lf 131404458746023) (lf 9371846788543219826704) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893214411) (lf 11677925422) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757368004680) (lf 936823494652854280) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 101715094462601) (lf 1144021517400522768) (lf 936846584397054000) (lf 101715094462601)) (node (lf 101717107957911) (lf 7527136356769936703512) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858316945) (lf 7822320312737077985344) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577880243) (lf 765703198936973324) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 8658034753) (lf 882783600880680974) (lf 1409392645)) (node (lf 100617059360903) (lf 954868685058244672) (lf 8560226102284798001212) (lf 100617059360903)) (node (lf 34638576148527) (lf 8265060166213724373022) (lf 34638576148527) (lf 34638576148527)) (node (lf 761931) (lf 8590712844) (lf 761931) (lf 761931))) (node (node (lf 10403045515) (lf 3424565) (lf 801730896981262372) (lf 10403045515)) (node (lf 59927477723179) (lf 7084306408210998558736) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412670172895966150788) (lf 94566053527596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 122608164012092) (lf 1892515) (lf 1892515))) (node (node (lf 114908697059465) (lf 3309929) (lf 855775197255942182) (lf 114908697059465)) (node (lf 11215908654132681343016) (lf 139647641436176) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100344827939109294114897932) (lf 7822320307239519846454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 7231970428395444469768) (lf 7315742763) (lf 7315742763))) (node (node (lf 1269899) (lf 10201096216) (lf 103362683437104) (lf 1269899)) (node (lf 9076653869361651826838) (lf 9371864807339775852568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942163) (lf 9371954901322555981888) (lf 942163) (lf 942163)) (node (lf 8121147507) (lf 101158828245004) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 6567806583544469602324) (lf 4764852231)) (node (lf 57727112241161) (lf 954875284275494988) (lf 9003056047545201262654) (lf 57727112241161)) (node (lf 105015642808479) (lf 94569274638376) (lf 105015642808479) (lf 105015642808479)) (node (lf 2056403) (lf 1098994318561935396) (lf 2056403) (lf 2056403))) (node (node (lf 43433863553039) (lf 3440961) (lf 801730902215770148) (lf 43433863553039)) (node (lf 103365704237220) (lf 7084333429808762830864) (lf 103365704237220) (lf 103365704237220)) (node (lf 57729796874309) (lf 113261241024556) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 765686706262343688) (lf 7852564549) (lf 7852564549))) (node (node (lf 10182981044251920580612) (lf 3449251) (lf 7010564482205951082538) (lf 10182981044251920580612)) (node (lf 4094107699) (lf 756688308335345688) (lf 4094107699) (lf 4094107699)) (node (lf 61028331806735) (lf 12214796342) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429720636300764741676) (lf 9003074032256896827400) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 999886538786652302) (lf 1008913529518686238) (lf 9002839868166017318962) (lf 999886538786652302)) (node (lf 8120639513) (lf 92369580261406) (lf 8120639513) (lf 8120639513)) (node (lf 8117540287063797563540) (lf 123158724870216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926621122665) (lf 1098976173398310924) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 40134926016521) (lf 3473689) (lf 8707691946493453205524) (lf 40134926016521)) (node (lf 128104447402121) (lf 1144037461594194016) (lf 1062977063999078504) (lf 128104447402121)) (node (lf 70922862534705) (lf 105564391079976) (lf 70922862534705) (lf 70922862534705)) (node (lf 14832804045) (lf 1062965521945559082) (lf 14832804045) (lf 14832804045))) (node (node (lf 96217938911371) (lf 3440975) (lf 9003056033251550101540) (lf 96217938911371)) (node (lf 34637770743847) (lf 927820693310488592) (lf 34637770743847) (lf 34637770743847)) (node (lf 119310502109321) (lf 954858784151781422) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 7231862342004387381256) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671562903) (lf 3473791) (lf 9002866885365735079978) (lf 10671562903)) (node (lf 4093943829) (lf 7379517368183718068248) (lf 4093943829) (lf 4093943829)) (node (lf 8781650092016033906830) (lf 13690830906) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 1098959680723648524) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1297089471254298640) (lf 900827139401121836) (lf 9003074055346641010738) (lf 1297089471254298640)) (node (lf 34638710399019) (lf 9371729702649489375262) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 139651667968076) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 107760730013708) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1597575) (lf 1148555360443678942) (lf 936826793187737614) (lf 1597575)) (node (lf 1026913085091496068) (lf 100066497855542) (lf 1071957874974769208) (lf 1026913085091496068)) (node (lf 12886450348) (lf 7822284265248361283614) (lf 12886450348) (lf 12886450348)) (node (lf 6510288921) (lf 950373879711924232) (lf 6510288921) (lf 6510288921))) (node (node (lf 110512261243017) (lf 3244331) (lf 8707610890496253411364) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 6715326490739862650896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943859833552900) (lf 819749694074175532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 122607492923442) (lf 876645) (lf 876645))) (node (node (lf 44531361898505) (lf 3408225) (lf 8707664934791293583398) (lf 44531361898505)) (node (lf 1071961176664260774) (lf 9371864802941729341456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1679437) (lf 918834384642457654) (lf 1679437) (lf 1679437)) (node (lf 13282196222757233557544) (lf 74775381016584) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 119309428007049) (lf 783709901133471768) (lf 846777889042399280) (lf 119309428007049)) (node (lf 135802505339063) (lf 864774699392434200) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 9371846814931498893376) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528306159701) (lf 1062940778772611084) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 6125057704176870785044) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 13087801408) (lf 8707908141265799938108) (lf 8486322021408760414342)) (node (lf 69823216705583) (lf 113260301500446) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007691) (lf 1004407180038225934) (lf 1007691) (lf 1007691))) (node (node (lf 13624500363) (lf 3408183) (lf 882795691481890852) (lf 13624500363)) (node (lf 59926672416805) (lf 756683910288834576) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893181639) (lf 7600959372857044434988) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 116012436422736) (lf 1990851) (lf 1990851))) (node (node (lf 13959831688) (lf 3244397) (lf 1044926381605847078) (lf 13959831688)) (node (lf 11215908654132547092496) (lf 711652307900809240) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130306960662733) (lf 8265060179407863906358) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846266603) (lf 8781496930589865377800) (lf 16846266603) (lf 16846266603))) (node (node (lf 14832607381) (lf 83570937323544) (lf 107760730013744) (lf 14832607381)) (node (lf 3825655849) (lf 954846691940007960) (lf 3825655849) (lf 3825655849)) (node (lf 1728659) (lf 7600977402648716738632) (lf 1728659) (lf 1728659)) (node (lf 8523800691) (lf 114354578391052) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 765693309103718420) (lf 11208302727)) (node (lf 31338833158153) (lf 1144026466477916236) (lf 936856483223175236) (lf 31338833158153)) (node (lf 864796144030826654) (lf 7084369471799921393704) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2056347) (lf 122606686961702) (lf 2056347) (lf 2056347))) (node (node (lf 81605370651179753903570950) (lf 3227973) (lf 9002839860469435924516) (lf 81605370651179753903570950)) (node (lf 129754989961380) (lf 819734300911386640) (lf 129754989961380) (lf 129754989961380)) (node (lf 57729796874249) (lf 954857687056285740) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 936823494652559368) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295441557) (lf 3187075) (lf 801734200750653482) (lf 14295441557)) (node (lf 4094058533) (lf 7379472332187444281368) (lf 4094058533) (lf 4094058533)) (node (lf 100949364644900102929432590) (lf 1008911876090232890) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307833233580) (lf 78068546912268) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 8191210140077751713934) (lf 107212987891742) (lf 9002857882564526833714) (lf 8191210140077751713934)) (node (lf 94300641436780481776779288) (lf 7379472335485979164702) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 729171) (lf 139651399532616) (lf 729171) (lf 729171)) (node (lf 66527500640313) (lf 1044936275599491084) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 79791760605869320014209030) (lf 3408159) (lf 9002857866071852417044) (lf 79791760605869320014209030)) (node (lf 128105521160329) (lf 5829855753602429288464) (lf 1099009159552991342) (lf 128105521160329)) (node (lf 106115624304824) (lf 7822320299542938452008) (lf 106115624304824) (lf 106115624304824)) (node (lf 778319) (lf 93467079073834) (lf 778319) (lf 778319))) (node (node (lf 113810124955783) (lf 3375445) (lf 1071946879858491428) (lf 113810124955783)) (node (lf 61026049810447) (lf 79172890738704) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035209) (lf 8265006131814288850990) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 747672308155727880) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282159251) (lf 878288798419763216) (lf 936842189572014122) (lf 12282159251)) (node (lf 11363716799950966112292) (lf 100065759117336) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 44535523155985) (lf 13825065018) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144045712696983758) (lf 90163174998028) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 417827) (lf 13087637548) (lf 7231970454783723536440) (lf 417827)) (node (lf 32439015923739) (lf 7822239229252087496734) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728711) (lf 954876378753957966) (lf 1728711) (lf 1728711)) (node (lf 14020102023849557459036) (lf 127551939608588) (lf 14020102023849557459036) (lf 14020102023849557459036)))))) (node (node (node (node (node (lf 90119) (lf 14020102020550485573692) (lf 134149009473548) (lf 90119)) (node (lf 1351717) (lf 819750800632234030) (lf 9002857885863061717048) (lf 1351717)) (node (lf 94905178124558541550600218) (lf 864777994169171998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 1008922872817385556) (lf 2023623) (lf 2023623))) (node (node (lf 92919001325703) (lf 3195173) (lf 936830094944108564) (lf 92919001325703)) (node (lf 1400875) (lf 7379382255796850196496) (lf 1400875) (lf 1400875)) (node (lf 12953551032) (lf 8265096200508301541416) (lf 12953551032) (lf 12953551032)) (node (lf 2089183) (lf 122608297689136) (lf 2089183) (lf 2089183))) (node (node (lf 7600842263877932630150) (lf 3539285) (lf 8707628905994274553894) (lf 7600842263877932630150)) (node (lf 105015105904807) (lf 864770301345923088) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262142083443769480) (lf 112161863598126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 765686706665242632) (lf 16040911015) (lf 16040911015))) (node (node (lf 1253401) (lf 878307490117713936) (lf 1062942979138617386) (lf 1253401)) (node (lf 34638307680295) (lf 918817891968040984) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535388905489) (lf 15033172026) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372022478413690945710) (lf 882795691481792524) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1597587) (lf 8658083961) (lf 7231970431693979353102) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 112163272884282) (lf 8781505966376422457404) (lf 88859811084653856798556166)) (node (lf 69823350956091) (lf 7527172388865490616350) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 122606552645644) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379454317793767399558) (lf 3211569) (lf 6789167521225479897124) (lf 7379454317793767399558)) (node (lf 33538393350187) (lf 7600770206279531741200) (lf 33538393350187) (lf 33538393350187)) (node (lf 125908377247941) (lf 100067101294636) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 101163660468280) (lf 1925349) (lf 1925349))) (node (node (lf 44531361882121) (lf 3195235) (lf 828753599491670054) (lf 44531361882121)) (node (lf 26941189365777) (lf 8265096187314162008080) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928820162629) (lf 1144014369366425654) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 801715509052981256) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 972878684850667656) (lf 900827138058944536) (lf 101163660148784) (lf 972878684850667656)) (node (lf 100617327796375) (lf 8265042148516679974936) (lf 100617327796375) (lf 100617327796375)) (node (lf 8265082710607389065360) (lf 113262583201856) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 134706416615636) (lf 846770192460890124) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 8560027921910960783380) (lf 13221666949)) (node (lf 22542605918217) (lf 927851485340483656) (lf 9003074060844199149628) (lf 22542605918217)) (node (lf 69823216607263) (lf 9371900839435329765406) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810635) (lf 950352990869733412) (lf 1810635) (lf 1810635))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 1098968476816900132) (lf 81000834017446539126980612)) (node (lf 59927477723173) (lf 7527046280379342618640) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486430125394151096454) (lf 9371846803936382615596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 1099008066416705644) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013723795) (lf 3285391) (lf 846770192460939306) (lf 12013723795)) (node (lf 7718002739) (lf 8264852997332330070040) (lf 7718002739) (lf 7718002739)) (node (lf 1062970472298815690) (lf 8265096208204882935862) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040943787) (lf 7674728314962298044424) (lf 16040943787) (lf 16040943787))) (node (node (lf 120958896783508) (lf 878296495940796446) (lf 127551939608624) (lf 120958896783508)) (node (lf 66524816023607) (lf 10201530392) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762974726248130400632852) (lf 8265069196502723313736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 8590327820) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13356032135) (lf 3326221) (lf 81372450783252) (lf 13356032135)) (node (lf 57727649128457) (lf 14228676692) (lf 1071964472044535876) (lf 57727649128457)) (node (lf 1581121) (lf 900812289283145768) (lf 1581121) (lf 1581121)) (node (lf 794717) (lf 116009885630506) (lf 794717) (lf 794717))) (node (node (lf 113809185431691) (lf 3408201) (lf 846766898489557028) (lf 113809185431691)) (node (lf 61026184060971) (lf 8264961079325340647440) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455614661) (lf 11543707692) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 7674485120582419595272) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080579607) (lf 3441021) (lf 828755798514925610) (lf 2080579607)) (node (lf 7852154901) (lf 9371720692151699734552) (lf 7852154901) (lf 7852154901)) (node (lf 131405666967695) (lf 927851479636181050) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 738671705165299724) (lf 1957999) (lf 1957999))) (node (node (lf 6509813777) (lf 107213658980392) (lf 882803392089980978) (lf 6509813777)) (node (lf 864792845495894168) (lf 774706005379743774) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 680007) (lf 116561923440716) (lf 680007) (lf 680007)) (node (lf 113643749955258445145505848) (lf 936852081955274764) (lf 113643749955258445145505848) (lf 113643749955258445145505848))))) (node (node (node (node (lf 1138821) (lf 115457138711704186634616894) (lf 6936714440123032567822) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1144009973803499566) (lf 882806690624864312) (lf 88255274378863047984037892)) (node (lf 4094124077) (lf 954849988058759198) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 1144030862041350228) (lf 1777753) (lf 1777753))) (node (node (lf 110510650499205) (lf 3162407) (lf 1098959681529741332) (lf 110510650499205)) (node (lf 90068884532267570048622626) (lf 8264825971336519286800) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1630403) (lf 11275272232) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095537232) (lf 14161018928) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1187857) (lf 3539287) (lf 846767993437683750) (lf 1187857)) (node (lf 131404458746027) (lf 8265042144118633463824) (lf 131404458746027) (lf 131404458746027)) (node (lf 5167996939) (lf 123156980039726) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 765686712033951752) (lf 1908841) (lf 1908841))) (node (node (lf 3825410057) (lf 9663963152) (lf 846774590507466800) (lf 3825410057)) (node (lf 93696104730989123407757334) (lf 83570937249816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396644407632368042000) (lf 17046683706) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16846332147) (lf 1071946878649925644) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1409359877) (lf 70927023808577) (lf 8781496933888400261134) (lf 1409359877)) (node (lf 127005338443943) (lf 1335354) (lf 8707746011679214305340) (lf 127005338443943)) (node (lf 35738356146207) (lf 109961766567966) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564270233) (lf 129756532932620) (lf 14564270233) (lf 14564270233))) (node (node (lf 2885787659) (lf 3227955) (lf 8707628904894762926116) (lf 2885787659)) (node (lf 24741897609229) (lf 711647914015047696) (lf 24741897609229) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 918828887084318764) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 1062972120223285308) (lf 1925351) (lf 1925351))) (node (node (lf 3288473609) (lf 3178857) (lf 8781496947082539794470) (lf 3288473609)) (node (lf 35737416605713) (lf 1008885489422041104) (lf 35737416605713) (lf 35737416605713)) (node (lf 59929625468941) (lf 9371810780636921724982) (lf 59929625468941) (lf 59929625468941)) (node (lf 1925227) (lf 8707691939896383438856) (lf 1925227) (lf 1925227))) (node (node (lf 3959644171) (lf 1008913529116033048) (lf 1062952873400696880) (lf 3959644171)) (node (lf 9076653869361651925158) (lf 8265060162915189489688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008921229187940496) (lf 9371900858127027437632) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 134706416615636) (lf 1098971775351734284) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 8560036929110215540756) (lf 1006706695)) (node (lf 57727649128487) (lf 109964249989192) (lf 1098981671762296892) (lf 57727649128487)) (node (lf 106115691307167) (lf 10604183582) (lf 106115691307167) (lf 106115691307167)) (node (lf 2056415) (lf 950360687451242532) (lf 2056415) (lf 2056415))) (node (node (lf 1171471) (lf 3506491) (lf 8560090981101837107236) (lf 1171471)) (node (lf 130303739125925) (lf 9371720687753653223440) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 918828890037256236) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 134155384914036) (lf 7852630117) (lf 7852630117))) (node (node (lf 5704425491) (lf 3375481) (lf 1098971775351783466) (lf 5704425491)) (node (lf 1089971177395601554) (lf 6715371531134182948888) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523139655) (lf 123157516910646) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742797) (lf 8781587002582412951560) (lf 7315742797) (lf 7315742797))) (node (node (lf 4228112399) (lf 900809546275553310) (lf 130850474541104) (lf 4228112399)) (node (lf 4362543129) (lf 7084306415907579953182) (lf 4362543129) (lf 4362543129)) (node (lf 134705007206549) (lf 8265096218100487585864) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144050111280365750) (lf 936846584397053964) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 40133852209157) (lf 3227925) (lf 8707664924895688933396) (lf 40133852209157)) (node (lf 128104447402149) (lf 15033983072) (lf 1071971069114302544) (lf 128104447402149)) (node (lf 4362575929) (lf 11274764328) (lf 4362575929) (lf 4362575929)) (node (lf 15101305045) (lf 950367284923760682) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938927759) (lf 3391821) (lf 8560226089090658467876) (lf 96217938927759)) (node (lf 34637904994319) (lf 864770297587777552) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455614601) (lf 7084369475098456277038) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 666607520231620616) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3691241495) (lf 3383707) (lf 9002857878166480322602) (lf 3691241495)) (node (lf 3825508373) (lf 9371729699350954491928) (lf 3825508373) (lf 3825508373)) (node (lf 8191291231262545068174) (lf 1144024264971190330) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538449985582) (lf 828743699054886924) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6510092313) (lf 94568939208748) (lf 936846587618525234) (lf 6510092313)) (node (lf 864792845495894168) (lf 7084333437505344225310) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974871) (lf 1008918474770874444) (lf 974871) (lf 974871)) (node (lf 1007675) (lf 103362683437068) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1138823) (lf 140204578889967) (lf 747675612059320334) (lf 1138823)) (node (lf 774711505958748292) (lf 1008913531129298998) (lf 1044936277210497080) (lf 774711505958748292)) (node (lf 4362575917) (lf 1144001175226892318) (lf 4362575917) (lf 4362575917)) (node (lf 5973385241) (lf 116009886015530) (lf 5973385241) (lf 5973385241))) (node (node (lf 92919001391241) (lf 3326247) (lf 6789149506826970382372) (lf 92919001391241)) (node (lf 129204361732267) (lf 6198817656675055681552) (lf 129204361732267) (lf 129204361732267)) (node (lf 55531042054213) (lf 8264925065921484406828) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709958095056) (lf 1098976173398581298) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44531361898509) (lf 3490139) (lf 91268055433254) (lf 44531361898509)) (node (lf 131403384938639) (lf 8265060158517142978576) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 139649654702126) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757368004648) (lf 1044909887320358920) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 101715094446217) (lf 878288798956634136) (lf 1062947375842476080) (lf 101715094446217)) (node (lf 135802102669491) (lf 7822284261949826400280) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085573321) (lf 8265042170506912530496) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315699) (lf 91262686642188) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483134469) (lf 8657838145) (lf 8707800029585975410702) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 954870336271843392) (lf 8707800054874742849596) (lf 6715398561535624495238)) (node (lf 34638576148511) (lf 112160789856286) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007709) (lf 14966325260) (lf 1007709) (lf 1007709))) (node (node (lf 11476787339) (lf 3506485) (lf 828752495148138532) (lf 11476787339)) (node (lf 59926403964941) (lf 7600815242275805528080) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302198343) (lf 1144008871808286764) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 1071979319612260414) (lf 1990891) (lf 1990891))) (node (node (lf 9731948680) (lf 3342697) (lf 882796795020214310) (lf 9731948680)) (node (lf 11215841098488869093392) (lf 1143993478646005776) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130306155323595) (lf 8265042165009354391606) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 7674692286165279014920) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671579283) (lf 13087473688) (lf 1062953972912341040) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 113259898847256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 12885884992) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 103358119936012) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2617434119) (lf 3227913) (lf 6789167512429386874900) (lf 2617434119)) (node (lf 31339370061861) (lf 1008918477656555596) (lf 1044939575745380414) (lf 31339370061861)) (node (lf 140200551833775) (lf 8264925063722461151272) (lf 140200551833775) (lf 140200551833775)) (node (lf 1728667) (lf 116009483632676) (lf 1728667) (lf 1728667))) (node (node (lf 43432789794827) (lf 3522881) (lf 7674674287159932289060) (lf 43432789794827)) (node (lf 1062952877763674276) (lf 8264925050528321617936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535120437257) (lf 9371873825534146887724) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 74770012012552) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268876947) (lf 3473785) (lf 7674647268860702900266) (lf 10268876947)) (node (lf 3825623077) (lf 6420241640352802766872) (lf 3825623077) (lf 3825623077)) (node (lf 61028197556239) (lf 139650191573046) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307900154029) (lf 1062924287440945160) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 999903581552459926) (lf 10940039198) (lf 828760196561436722) (lf 999903581552459926)) (node (lf 35737953443865) (lf 9371702681051725103134) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406036) (lf 1008916275747618888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926621122617) (lf 97865125216268) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 40134926082057) (lf 3490073) (lf 9002839851673342902292) (lf 40134926082057)) (node (lf 101716168319113) (lf 1335416) (lf 1099005861018108008) (lf 101716168319113)) (node (lf 8657575985) (lf 864783495485456424) (lf 8657575985) (lf 8657575985)) (node (lf 1810645) (lf 1071972721200316458) (lf 1810645) (lf 1810645))) (node (node (lf 113810124955787) (lf 3457359) (lf 1044925282094219300) (lf 113810124955787)) (node (lf 25841409253391) (lf 954842291477364752) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 1008901980485533742) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 8560027915313891016712) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268893319) (lf 3506559) (lf 855777396279197738) (lf 10268893319)) (node (lf 7852236837) (lf 7527091320773662916632) (lf 7852236837) (lf 7852236837)) (node (lf 1712209) (lf 112158239719482) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 81372450553868) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 303139) (lf 954870334929666092) (lf 1062947377185128498) (lf 303139)) (node (lf 33539064487979) (lf 819741997492781086) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 1144026463994839116) (lf 1777863) (lf 1777863)) (node (lf 139654823035114) (lf 1062963868517138444) (lf 139654823035114) (lf 139654823035114))))) (node (node (node (node (lf 1204363) (lf 1148555360443547838) (lf 1062927584633159694) (lf 1204363)) (node (lf 1026915284114751620) (lf 1144014371850010678) (lf 1098979472739041336) (lf 1026915284114751620)) (node (lf 1564735) (lf 8265006123018195828766) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 1004417075240370184) (lf 8120901705) (lf 8120901705))) (node (node (lf 6198790635083801870468) (lf 3309867) (lf 9002758795676143108132) (lf 6198790635083801870468)) (node (lf 1053936882281627786) (lf 711647909854298128) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111747322053) (lf 7379517379178834346028) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 1062972119954849848) (lf 876647) (lf 876647))) (node (node (lf 3288473615) (lf 3440993) (lf 801732001727397926) (lf 3288473615)) (node (lf 1071952929991475342) (lf 8265069165716397735952) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388921925) (lf 954863182198292534) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608430249) (lf 7010564463514253410312) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 828746454143238280) (lf 819744752580083736) (lf 936849882931986480) (lf 828746454143238280)) (node (lf 101717107859607) (lf 9371810764144247308312) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912724066449) (lf 8265060184905422045248) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121131093) (lf 91268055351308) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 738671705970737172) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 105564055994432) (lf 8781695117560772362300) (lf 8486322024707295297670)) (node (lf 69823216705567) (lf 9371873817837565493278) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 1071979316391034894) (lf 1007643) (lf 1007643))) (node (node (lf 909820593553129611) (lf 3424567) (lf 936838887815643172) (lf 909820593553129611)) (node (lf 33538393350157) (lf 9371702673355143708688) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503794375) (lf 7822320301741961707564) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 122609506189392) (lf 1990819) (lf 1990819))) (node (node (lf 3422724115) (lf 3309933) (lf 1062940780115361830) (lf 3422724115)) (node (lf 1466419) (lf 7084261376612771282968) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 112162400469046) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 9002857859474782650376) (lf 15906726091) (lf 15906726091))) (node (node (lf 12617728148) (lf 107212585238552) (lf 1062963868517138480) (lf 12617728148)) (node (lf 3825655833) (lf 9371900836136794882072) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 8265060189303468556360) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 127550328537100) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 801722100888240148) (lf 13355786375)) (node (lf 57728185999397) (lf 1144026468625399884) (lf 9003056050843736145988) (lf 57728185999397)) (node (lf 1144019871287656622) (lf 7527091329569755938856) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9224371956932425629850) (lf 1004407181648838694) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81605370723237347941498886) (lf 3293509) (lf 828752499980042276) (lf 81605370723237347941498886)) (node (lf 1433647) (lf 7084369458605781860368) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485877828) (lf 9371900847131911159852) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 1062924286097981448) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108257235077) (lf 3219847) (lf 7010591503803715354666) (lf 117108257235077)) (node (lf 4094058517) (lf 7527046284777389129752) (lf 4094058517) (lf 4094058517)) (node (lf 100949364644899552838074382) (lf 12885426234) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1067481769849749676) (lf 801718802353078284) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080579601) (lf 878301994170105896) (lf 846774595070951474) (lf 2080579601)) (node (lf 106115288719529) (lf 7527046288075924013086) (lf 106115288719529) (lf 106115288719529)) (node (lf 778329) (lf 1144024264971583560) (lf 778329) (lf 778329)) (node (lf 113643749955258445950943320) (lf 1062950674377408524) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 79791760605869320014209028) (lf 3440927) (lf 846758102396534804) (lf 79791760605869320014209028)) (node (lf 828755251310133384) (lf 6346364587667236257808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 106115624304824) (lf 109962437656616) (lf 106115624304824) (lf 106115624304824)) (node (lf 1040479) (lf 122606956052522) (lf 1040479) (lf 1040479))) (node (node (lf 113811198697607) (lf 3391829) (lf 1098968477622763556) (lf 113811198697607)) (node (lf 61027123585063) (lf 1143993478645497872) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769540) (lf 105564793733166) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 6936723444023752441864) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671546503) (lf 774698303698001936) (lf 8707908131370195288106) (lf 10671546503)) (node (lf 11363716799950966112276) (lf 819738703118647320) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53331750412361) (lf 1008922871206674490) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983726) (lf 801730896981164044) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1351843) (lf 94568939716652) (lf 7674692312553558081592) (lf 1351843)) (node (lf 67623924949035) (lf 8264961087021922041886) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023635) (lf 123159127523406) (lf 2023635) (lf 2023635)) (node (lf 14020102023849557459004) (lf 1071986461069115404) (lf 14020102023849557459004) (lf 14020102023849557459004)))))) (node (node (node (node (node (lf 548871) (lf 2089087) (lf 666610818766503950) (lf 548871)) (node (lf 3020234789) (lf 1008901984982138926) (lf 846777893605834808) (lf 3020234789)) (node (lf 1548349) (lf 900806791725006878) (lf 1548349) (lf 1548349)) (node (lf 1630359) (lf 9371954912317672259668) (lf 1630359) (lf 1630359))) (node (node (lf 110511187370119) (lf 3227941) (lf 1044916486001197076) (lf 110511187370119)) (node (lf 32438747504683) (lf 7526956208386795044880) (lf 32438747504683) (lf 32438747504683)) (node (lf 565315) (lf 116559507521576) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 129756532932656) (lf 1826975) (lf 1826975))) (node (node (lf 7600842271574581174410) (lf 3359063) (lf 765703204708368422) (lf 7600842271574581174410)) (node (lf 96218744414351) (lf 9371810759746200797200) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443753096) (lf 8265096203806836424750) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 6936741458422261956616) (lf 16577781927) (lf 16577781927))) (node (node (lf 1677893641) (lf 900827137522073616) (lf 1071950178393374762) (lf 1677893641)) (node (lf 93694038668630720082395158) (lf 954846689523875864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395921) (lf 123153356161082) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 936838887815544844) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 8658083937) (lf 7674692289463813898254) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 116561319460922) (lf 9002866895261339729980) (lf 88859811120682653817520134)) (node (lf 35738356211759) (lf 7600959365160463040542) (lf 35738356211759) (lf 35738356211759)) (node (lf 14564368537) (lf 116009885581324) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454317793767399556) (lf 3244337) (lf 6936741473815424745508) (lf 7379454317793767399556)) (node (lf 26941055131661) (lf 7822131135164449013776) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111747289221) (lf 819749698234925100) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 122607895576632) (lf 1990885) (lf 1990885))) (node (node (lf 3288473613) (lf 3228003) (lf 7010609516003201613862) (lf 3288473613)) (node (lf 35737416622121) (lf 116557896908816) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535388872717) (lf 7822284278442500816950) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 6936804508817045258248) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 972878684850651272) (lf 918841536568459288) (lf 882808885621522480) (lf 972878684850651272)) (node (lf 105015642742935) (lf 109961363914776) (lf 105015642742935) (lf 105015642742935)) (node (lf 941365585509941392) (lf 8265096213702441074752) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443654372) (lf 855777391849848844) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 8707601874500905631764) (lf 13221798021)) (node (lf 57727112241189) (lf 927851487487967304) (lf 1062952874743267388) (lf 57727112241189)) (node (lf 106115691372719) (lf 123155906297886) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056413) (lf 116009482977316) (lf 2056413) (lf 2056413))) (node (node (lf 9887797121270329483274) (lf 3359035) (lf 90168543805476) (lf 9887797121270329483274)) (node (lf 59926403915789) (lf 7600833256674315042832) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 7600977387255553949740) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 134149009473619) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013756563) (lf 3342703) (lf 855777391849898026) (lf 12013756563)) (node (lf 92487031319406406267060242) (lf 86871619387416) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1062970472097464516) (lf 116560447045686) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846250155) (lf 882780302345797640) (lf 16846250155) (lf 16846250155))) (node (node (lf 14765490324) (lf 107212987383838) (lf 1071986461069115440) (lf 14765490324)) (node (lf 31339772715033) (lf 139648178307096) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974708232082422267924) (lf 113263120072776) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 828760191729549324) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7305658333200028598407) (lf 3162383) (lf 6789203541226405904404) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 116559172272212) (lf 1098986069808808004) (lf 57728185999369)) (node (lf 35738356228145) (lf 918826688061063208) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 950357389318963242) (lf 6241820749) (lf 6241820749))) (node (node (lf 87420906365063) (lf 3424585) (lf 8707718976887310499876) (lf 87420906365063)) (node (lf 34637904994343) (lf 100065222246416) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595147973) (lf 139649520484396) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 639585922467348488) (lf 16443547845) (lf 16443547845))) (node (node (lf 1677910023) (lf 3506557) (lf 7010609518202224869418) (lf 1677910023)) (node (lf 4094107685) (lf 7379481339386699038744) (lf 4094107685) (lf 4094107685)) (node (lf 113813078204559) (lf 954873077803057210) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 765693303332175884) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6510092319) (lf 783720904101576748) (lf 8560226096787239862322) (lf 6510092319)) (node (lf 105565532897448) (lf 9371720695450234617886) (lf 105565532897448) (lf 105565532897448)) (node (lf 974931) (lf 954875279242330188) (lf 974931) (lf 974931)) (node (lf 113643749955257345633878072) (lf 1062952873400696844) (lf 113643749955257345633878072) (lf 113643749955257345633878072))))) (node (node (node (node (lf 1204357) (lf 115457138711704186097745982) (lf 8707601871202370748430) (lf 1204357)) (node (lf 95119098552453) (lf 864791194952532022) (lf 8560226100085774745656) (lf 95119098552453)) (node (lf 499771) (lf 1008893184392511518) (lf 499771) (lf 499771)) (node (lf 6510288981) (lf 15033368672) (lf 6510288981) (lf 6510288981))) (node (node (lf 92919001325701) (lf 3211559) (lf 6272640672762163413028) (lf 92919001325701)) (node (lf 90068884478223274941366282) (lf 83572547584016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663171) (lf 139649252048936) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 14966325296) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9346855575561) (lf 3359067) (lf 1044926379994775590) (lf 9346855575561)) (node (lf 131403384971407) (lf 109960827043856) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181295691) (lf 1008901982096457774) (lf 7181295691) (lf 7181295691)) (node (lf 66527500755017) (lf 828737101985349640) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84628054252196339615170568) (lf 9664225296) (lf 855781789896425520) (lf 84628054252196339615170568)) (node (lf 105015777091763) (lf 1143997876692008984) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 139646433427514) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 1098968476816801804) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 70927023611969) (lf 9002857862773317533710) (lf 2483101701)) (node (lf 100616656707719) (lf 1597498) (lf 9002893916859104002108) (lf 100616656707719)) (node (lf 69823350956079) (lf 900806794946347038) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008925627771322520) (lf 129757338238988) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 2885804043) (lf 3375413) (lf 9002776810074652622884) (lf 2885804043)) (node (lf 59926403964965) (lf 9371657637358869921808) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 1008900880973905964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 103362683625532) (lf 1990887) (lf 1990887))) (node (node (lf 44533509398537) (lf 3211625) (lf 9002857875967457067046) (lf 44533509398537)) (node (lf 35737416572945) (lf 9371954874934276915216) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827939109294114947140) (lf 7527172402059630149686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 9002839845076273135624) (lf 7449976939) (lf 7449976939))) (node (node (lf 1302683) (lf 10200834072) (lf 1071960072789655600) (lf 1302683)) (node (lf 9076653869361651925142) (lf 112160387203096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728595) (lf 123158187999296) (lf 1728595) (lf 1728595)) (node (lf 16443539668) (lf 93467078639628) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 747678910594203668) (lf 2617319431)) (node (lf 31338833174537) (lf 1144024267454660680) (lf 882809989159747646) (lf 31338833174537)) (node (lf 140200686117039) (lf 139648580960286) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826971) (lf 1062965521542905892) (lf 1826971) (lf 1826971))) (node (node (lf 25840603766799) (lf 3522875) (lf 8707664933691781955620) (lf 25840603766799)) (node (lf 130304812884139) (lf 6715398548333900709904) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729796874311) (lf 9371864818334892130348) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 639585914816921608) (lf 7315693637) (lf 7315693637))) (node (node (lf 5704458261) (lf 3408249) (lf 93467078688810) (lf 5704458261)) (node (lf 133052920774802) (lf 7084306412609045069848) (lf 133052920774802) (lf 133052920774802)) (node (lf 44535523139599) (lf 1008906380142968886) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693645) (lf 9002947931467330224136) (lf 7315693645) (lf 7315693645))) (node (node (lf 86441664369572064459407374) (lf 900827138461597726) (lf 134149009473584) (lf 86441664369572064459407374)) (node (lf 8120705081) (lf 7822176178857304195102) (lf 8120705081) (lf 8120705081)) (node (lf 134704470204565) (lf 116561655005256) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621139049) (lf 1044932977064558604) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 22541666230281) (lf 3375385) (lf 9002812830075578630164) (lf 22541666230281)) (node (lf 101716168335497) (lf 123156242038880) (lf 1098992666878574672) (lf 101716168335497)) (node (lf 4362575921) (lf 7822284270745919422504) (lf 4362575921) (lf 4362575921)) (node (lf 15101305037) (lf 950373881993625642) (lf 15101305037) (lf 15101305037))) (node (node (lf 113810124972175) (lf 3457357) (lf 936838891037130788) (lf 113810124972175)) (node (lf 61027123601455) (lf 900799095143612432) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107132035269) (lf 100067235512366) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167))) (node (node (lf 3691175943) (lf 3408255) (lf 846770197024440362) (lf 3691175943)) (node (lf 7852204069) (lf 819738698957897752) (lf 7852204069) (lf 7852204069)) (node (lf 8781650092566125297806) (lf 954875276826345530) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584176538181550126) (lf 1044916484389896204) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 6510092305) (lf 107213926907948) (lf 8707908135768241799218) (lf 6510092305)) (node (lf 105565532782744) (lf 8264925058224903012382) (lf 105565532782744) (lf 105565532782744)) (node (lf 103367511432038938879508502) (lf 9371954907919625748556) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523833403) (lf 1062953972912341004) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1204359) (lf 140204578824383) (lf 6936741461720796839950) (lf 1204359)) (node (lf 1026915284316102818) (lf 12215148598) (lf 9003074058645175894072) (lf 1026915284316102818)) (node (lf 499757) (lf 7379562407478526738462) (lf 499757) (lf 499757)) (node (lf 6510288969) (lf 950352988990685192) (lf 6510288969) (lf 6510288969))) (node (node (lf 110511187435657) (lf 3162411) (lf 6936723459416915230756) (lf 110511187435657)) (node (lf 783720904639398026) (lf 6346391609265000529936) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 97926681079912863791333380) (lf 95669054717996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958062288) (lf 1098994319501459506) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1140973577) (lf 3318163) (lf 7010564480006927826982) (lf 1140973577)) (node (lf 131404458745999) (lf 112159850332176) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893197963) (lf 864791188308705334) (lf 13893197963) (lf 13893197963)) (node (lf 13282128667113555558440) (lf 1062924286098276360) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 119307280490633) (lf 774708756306296856) (lf 1098976173398310960) (lf 119307280490633)) (node (lf 105015777091751) (lf 8265006119719660945432) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858284177) (lf 109964048269376) (lf 114912858284177) (lf 114912858284177)) (node (lf 9224480056519836713138) (lf 801731996492808204) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 70926620958785) (lf 1062927585975828494) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 1008913531800387648) (lf 9002947960054632546364) (lf 8486322024707362447522)) (node (lf 69823216705591) (lf 918821193455861790) (lf 69823216705591) (lf 69823216705591)) (node (lf 761883) (lf 950352989393338382) (lf 761883) (lf 761883))) (node (node (lf 13624270987) (lf 3522869) (lf 846766893926055972) (lf 13624270987)) (node (lf 33538393350181) (lf 8264898028930557345808) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528711) (lf 105564659515436) (lf 4899528711) (lf 4899528711)) (node (lf 1925315) (lf 122608298229822) (lf 1925315) (lf 1925315))) (node (node (lf 114358941237384) (lf 3178861) (lf 936839990548758566) (lf 114358941237384)) (node (lf 11215908654132681342992) (lf 6346391613663047041048) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886871749) (lf 109963377180726) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255266859) (lf 8560136001704948105224) (lf 8255266859) (lf 8255266859))) (node (node (lf 10671579275) (lf 83570937061400) (lf 104462195081264) (lf 10671579275)) (node (lf 1515577) (lf 8265096191712208519192) (lf 1515577) (lf 1515577)) (node (lf 1728707) (lf 139650862661696) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 104457765781516) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 9597689991) (lf 3260681) (lf 8707628896098669903892) (lf 9597689991)) (node (lf 26940786647049) (lf 1008918479804039244) (lf 1062953974254895166) (lf 26940786647049)) (node (lf 140200551833759) (lf 95668786282536) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056395) (lf 122606553399332) (lf 2056395) (lf 2056395))) (node (node (lf 43433863667727) (lf 3547567) (lf 8560118002699601379364) (lf 43433863667727)) (node (lf 129753983303844) (lf 95667175669776) (lf 129753983303844) (lf 129753983303844)) (node (lf 48933166948361) (lf 8265096202707324796972) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 846751500762972168) (lf 6778560549) (lf 6778560549))) (node (node (lf 14295408787) (lf 3506553) (lf 8707664936990316838954) (lf 14295408787)) (node (lf 3825623061) (lf 6715389545532692463640) (lf 3825623061) (lf 3825623061)) (node (lf 100949364644900102929465414) (lf 918839882200645690) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 1098953084459974664) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 999903581552459918) (lf 13087522846) (lf 7010609522600271380530) (lf 999903581552459918)) (node (lf 66524816023593) (lf 6715389548831227346974) (lf 66524816023593) (lf 66524816023593)) (node (lf 9002984002601856041108) (lf 9371954905720602493000) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528306077753) (lf 846777889042399244) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 79790579942186610048679940) (lf 3522841) (lf 828743703887020052) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 1597560) (lf 1071986462277091436) (lf 128105521160357)) (node (lf 96718788228421268288241712) (lf 9371810772940340330536) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1810637) (lf 1098994318964588586) (lf 1810637) (lf 1810637))) (node (node (lf 113811198697611) (lf 3539279) (lf 9003074047650059616292) (lf 113811198697611)) (node (lf 61026049810471) (lf 1008885487811117072) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668971721) (lf 11677417518) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 8707601867903835865096) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282175639) (lf 3539327) (lf 8707746001783609655338) (lf 12282175639)) (node (lf 7852236821) (lf 7822239225953552613400) (lf 7852236821) (lf 7852236821)) (node (lf 44535523156041) (lf 1144026463994478650) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407143362735) (lf 747687700647411724) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 319523) (lf 1008913530458210348) (lf 1071954576439885874) (lf 319523)) (node (lf 34638576115755) (lf 7084369466302363254814) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023641) (lf 8265096221399022469198) (lf 2023641) (lf 2023641)) (node (lf 8658002029) (lf 114357799878668) (lf 8658002029) (lf 8658002029))))) (node (node (node (node (lf 1335435) (lf 1148555359906676926) (lf 78073915899918) (lf 1335435)) (node (lf 30239724216359) (lf 105564055535674) (lf 7231979464182001549372) (lf 30239724216359)) (node (lf 35738356244535) (lf 105563719991326) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973286937) (lf 1098953083654496264) (lf 5973286937) (lf 5973286937))) (node (node (lf 7379382255801213173892) (lf 3326251) (lf 747687706687225892) (lf 7379382255801213173892)) (node (lf 1053937981793255562) (lf 7084261372214724771856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 112713432342661) (lf 7527091331768779194412) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 1098994319904112696) (lf 876611) (lf 876611))) (node (node (lf 44533509398543) (lf 3490145) (lf 6936804525309719674918) (lf 44533509398543)) (node (lf 1071961176664260750) (lf 113259361976336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551710789) (lf 1008906378532044854) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 7674647250169005228040) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 972861642219094152) (lf 864780748853870616) (lf 1044936275599491120) (lf 972861642219094152)) (node (lf 135802102669479) (lf 7527172385566955733016) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556881) (lf 112163071557696) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 93461709930508) (lf 991349) (lf 991349)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 6567779561946705330196) (lf 11074084997)) (node (lf 1384489) (lf 107215269593152) (lf 9003056046445689634876) (lf 1384489)) (node (lf 34638307647519) (lf 8265096195010743402526) (lf 34638307647519) (lf 34638307647519)) (node (lf 104576584825608356753915930) (lf 950352989795991572) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217707533) (lf 3506487) (lf 1044925280483147812) (lf 42334217707533)) (node (lf 59927477755949) (lf 6715389541134645952528) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512007) (lf 8265042159511796252716) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 1099005860212703315) (lf 1597603) (lf 1597603))) (node (node (lf 10134659219) (lf 3342701) (lf 1098969577134391334) (lf 10134659219)) (node (lf 3959873587) (lf 7379409281792660979736) (lf 3959873587) (lf 3959873587)) (node (lf 8707854109071898132676) (lf 918834387595395126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 846751505326768136) (lf 15906726059) (lf 15906726059))) (node (node (lf 14765211796) (lf 1144003925751349272) (lf 114357799878704) (lf 14765211796)) (node (lf 8120639543) (lf 123155503644696) (lf 8120639543) (lf 8120639543)) (node (lf 64327135043605) (lf 112163608428616) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 129749620228108) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208351879) (lf 3195149) (lf 828743699055116308) (lf 11208351879)) (node (lf 57727112224777) (lf 13825761358) (lf 1044942874280263748) (lf 57727112224777)) (node (lf 1144019871287656606) (lf 819747499211669544) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810525) (lf 91268055719974) (lf 1810525) (lf 1810525))) (node (node (lf 81605370723245044590043146) (lf 3342661) (lf 8560136017098110894116) (lf 81605370723245044590043146)) (node (lf 26941189349415) (lf 7379517363785671557136) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135164195684672269221896) (lf 123156845821996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 74775380721672) (lf 15638241445) (lf 15638241445))) (node (node (lf 14295408773) (lf 3375485) (lf 7674674290458467172394) (lf 14295408773)) (node (lf 7852236851) (lf 7600833261072361553944) (lf 7852236851) (lf 7852236851)) (node (lf 131405666967755) (lf 105561169854522) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307833036972) (lf 846754799297871884) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 4362330137) (lf 107213658472488) (lf 9002866889763781591090) (lf 4362330137)) (node (lf 106115288719513) (lf 7600833264370896437278) (lf 106115288719513) (lf 106115288719513)) (node (lf 729159) (lf 113263388508236) (lf 729159) (lf 729159)) (node (lf 113643749955258445950943288) (lf 1098979471933243404) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 84122371432583) (lf 3490079) (lf 9002866873271107174420) (lf 84122371432583)) (node (lf 1044936279962468516) (lf 6715299469142098378768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 106115624304824) (lf 900812292504485928) (lf 106115624304824) (lf 106115624304824)) (node (lf 778271) (lf 122607492284464) (lf 778271) (lf 778271))) (node (node (lf 113811198828687) (lf 3424597) (lf 765703199339659302) (lf 113811198828687)) (node (lf 61026049777679) (lf 7527136352371890192400) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 9371810776238875213870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 7674593206973476683784) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282224791) (lf 774698305241579536) (lf 9003056036550084984874) (lf 12282224791)) (node (lf 11363716799950965997588) (lf 9371765728147973521432) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 44535523123217) (lf 14227767354) (lf 44535523123217) (lf 44535523123217)) (node (lf 1076488969238724782) (lf 828752495148040204) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1368227) (lf 107213927415852) (lf 8560136028093227171896) (lf 1368227)) (node (lf 94902964506261946789871642) (lf 100066161770526) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728663) (lf 13825409102) (lf 1728663) (lf 1728663)) (node (lf 14020102023849557327932) (lf 1099008059235991564) (lf 14020102023849557327932) (lf 14020102023849557327932)))))))
set_option maxRecDepth 524288 in
private def p36958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0444c883f111e089400389271e961b14495492784d23bfc13b8f490dea08fc97182131e124c8c44c883f111e089400380050002226c4218927112e20ec42e87f91e3e4c9c1a0820f04224c9478982d11e6a3b6c1ae835f1dd23d3c9748f45255e146c06452e990ba1b24350872d25d24c3e09380c4a5d3146c3ac4213a64a09dc7a482691dfe1bd497187f91e3e08fc78981fd26ae00340078029008e084c76d8f45090e1b249878f0926524c8497483411136146c29588431e96249c350872d0ec14c3e9879345a68a3d129abd32526a54d5645382231123210c448535383fa08743758f450dca4d167a5932f9db6150c2958cca92574d14399889f0d42212449553259e264cbc9928f08a65f4d441508f1303fa4cbc76d535185423c4c0fe800d043a4d3676d86e505823d2a971c7f91e3e3c4c0fe82dd269a0a849708f2b04d24b8c77f52e183fa0d5c1ac8ee925c23d3a9a6c7f91e3e07f49a68f09258a09a41368f2b1e920d4c1ab83591e6a3ba47a780430dd208741688edb1e9602b436287330522225c41d89370ea64d3e28d852b255e3d129a6c2dd1e2607f49a58f2b04d23bfc17582e91e9a3b943a280b5053d4d2e0fe835306ae0d6479a8ee91e9e0b2c970c0430dd208722b4c7af0b96173c3058501091a01842b4870309891fe60fe92e11dd2010c0a187f9269308749a3c6a7069d4d16399828ca68711bc19953418eb24cfe39d873d0cb94c8e9918f12a67b3c2499e8f128ff31fe478482a125c23ba40a18f1303fa4bbc1a48f4f07024c9c795836b1e6a0b4476d8f4b015a1ccc1488897113220ec41f88a3111e4cec99ed2c505c20e847a0533b9e56050c0fe834f0f2a1aec1a48043047e3c4c99d83a1263e3d0299dc3811c36387477f8221009601440138ee5267302dc059933783761972993d3271e111fe69708ee9028607f416582cd1e6a3d2c97787f91e9d4cd6446895b11454cae0c083b2a5c34b84784933305960844995533383fa4ccc35286a7069e007414e533383fa0874006800f069e1ad414e53319db6003478981fd265f0b049878f4aa5c33c4c9709325854e3b6a970d32507024cbc9988f4f06e23cac13b8f49050a09a49628eff047e4ccc37286eb25c23d2c7a2852b1db54cce37a81fd043a003c0148047069a3b6c7a286b525d2146c29587611e954cc60fe86e90f1e0874007834ca65f0a1411f82a104224cc4795826904ee3bfc9628f490dea4ccc7a587330d8a0a3444b883b125a1c543cf932ea6670b44995cf3506ee4cba992c285047e3c4c9959331264a3caa998c21106e24cbe7a7932d8f1e1e9a995d3291e560dc49768f4ea6530a14993c23f1e264c9613482771dfe4b147a486f50446223c41f889926473b6c990c0ad054e0a2a976c1fd25d94c7e2338332a63b223c98dc95d11314c660fe800d04394c5e0fe821ca62b152442e52dd83fa4b72989c48b008e1bac25753118916011c37584b0a61f1cfc14e530d83fa1b7c10b454992b6225a2a1c5490c8a150a985d2ab03894c260649307927a4c1648b8862a6071894980c6750ba94b9e9738896a5ff218497ec94b11b54b9e41d92e6a5f702b415a80c8a5f307f410a52f783fa011c3758218a5eb24ec443c94b110d4bce3a480bb05394bc60a192ef8f1e0d3a976c6e90f1e0d3c007821ca5d71cfc3b052e9815a4b9c41d888d112e088c1458381067e0d2478f52e790ba0322972c843124e1a82971d2c505d20bac7728f4d016a1d1414d52e18d861b947a58733051a4b7e3a9889712b624da96ec3490696003c353821ca5b73b6c772813702262b123b1c66d0c461a423afc75f0d4a1d8a96cc1f900a20bd4112487992da21e2084c6590a81041e083801502114b463c787aa969b2d349688b170aee2c7a5a6cb0f1b7e15ec6e343d787ae0f141ec8b4ca5af080c96ac1b1069d4b4e3d18b28a5a316142bf8ddea59f013c37a8224a59b080c9558027028606fa965c5f30be225560d980bb0cb923a62f985f1016602dc32e48d3816a1cfc14f484d92a2254c469472b8e5630b2425c95512ae212c42688e910ea13842f5818ea5932554963c94911d14b1677f8f1305be3c22961c6810c52168434852c181ce4ae2395cbd30e223132394c72b0d461ca295fc325196d4af634085b50c46182a95dc24d04823bd295cc1af03a54ade341929ea56b0c24959c7450efd4ac63a0877a8a0f06dc01345018a0e17d428052af8916173c37384b28e8707f4375821c8e831d0c3a0865ca55b1e2c3d352ab836206cc01352a98c5a0692953c91b0e37258c47e47198e361a6438c52a5836e02f2951c96312354a8634184bb0a26163c2b6529f897615c294ec6810b3619bc347529b8f2a0d3a3c1c745053d1e063c186ad0f01069e43f892112e906760d385f903394a6605c829ca52f0c5411e52958db61c82949c3b9083e4a4619f838aa51f0cfc204837ca51b18841e487e0a517056c944c19f034202541f35283a5064a2462481e316594a260f381ef15594a0e6108db103ca2c12318c631184236c40f08b9a8c634a0c62481df178117762d885dd0c621712943c1af03a94a1694283cd077a34aa942cb9b07722df2941c1ed03ce2d22940c6630cf2161c30d868ca4ff1ae4352927d808608727c2c14306993bce0fa820c9db33bcc01a802f1db13bce7c2802b1de5) (ReplayFast.packedGroup 6 0x2142383c7090e0e182a789c1ff0e123c4a032c1ff07ce0e7c305870900c94b5635a86b925a94d1e4ab8875924221d244cc89912ba229419b4f1f8dce3c7a9a2c6d90e454d0e150875aa67b1b843ad533b8db61c8a999c6af0f4d4cc635a87a6a65f1b843b05329817219727a4c2031e914c9e35a875aa5e3080c97853258e6a0bec057828ea647050c1a4c20306914c2605782f5051d4ba633685d480cb019411c52e782c24b8e33a81c2a5c3121c295849aa58b152444148dd922e2372957c6d90eb14a5e32281c2a4ff1b843d3527d8db61e9a7a7c4bf004d3d3605680c89e97121c2df84988d3f1b64138869e86a3080c35686b5047a005c1a84f49802a007411e86af06a13d16055811301813d0636d932c9e5718943054f1f8b9e1eba789c06504753c2602292ae9dff229c498c94b12613ba639c875a9dcb131c28d931290bf257442f4edb92da253270ec44b0ef9386e35a877c907320e4004493f860e017c14d86ad0479249e39f875a907b20f400448db8dca1d6a456c46507d1225e3a3865c90ef4cd419c484f890e1b4c2df849a8a7b07f493e45378a7a14dc32e4843909e21da41fc8ad1296226a10dc1fd0dbe086a41dc6e50ff307f410d469f8dfe1c8a259c48b096515a6032860a84271ccc0fc80ad0a56084a1b5c05f0471087642f895d1149085e374821583fa085a109d2df051d001e0fe8215000e08741b582a10ad2086c007869f1e9e084c97782cd05a23c7c78483f51e691a7e10e81fd0ad2086c0218ee91db600a4007836b0542218c7a2821506ca0ddc78f8f3506920b2c168933d1e123d2c3fc80ad0a564b9c14745699db60dac150821d0dca1a7c7848f4b0ff21b0c4318f4507e700dc056852b26121d4a1b5c21d1e2607f410b86e51e96249c421421d83fa0dac10e8f2b25c23c7c9768f4f06e2236a10ec36b042a001c0fe83f30dd20874007804325de3ba478f835d1e6a15a478483f71e8211e420d456983fa1ba410e8edb008e0034789829d0e7e3d2c160934487e70dac10a800703fa3d3c41f8f1f0ad23cd41f983771e1220ec774483f84ee3d2436382691dfe1bd41b5823f042a001c0fe8345067e0d947748043043a1b943758f4b1e8a121c41d8f09258a1ccc11186a1111e2574492483ba4fe010c0fe829d26a24d4a2b4c36b25ba0dac1ee841a86d708fc10a800703fa0a8449f8f090ad23c7c1b58f2b04d209dc77f92c51e921bd41f98f3505a23b6c7a580ad0e661b14974828f0702225c1a5883b0f1e24b47a7879f0e290fce1f98f41071e0d2c1a4878f02863d3c1bb8ee886d715a478f81fd06d63d2c16892e286d70edc2b48f1f127e3c24150821503fa1ccc1b58f351db602b470d8f4f06e23ba40a18349267a0a3c44b8899107620fc451888f2675386e2b48f1f04224cb22b4c93f1e120a8410a8007067e0fd479a82d11db63d2c056873325d23cac1ac8f4f06ae3ba410a82a1127e001c19f8f0907ea3cd476d80ad05a23d2c39983f71e82083c1088f1303fa386c70e934f264609b47a486c50ea624dc41d8897051e0b8c1728ee51e9a017c3829297074e0ea42b453239e121ccc11f8eff258a0a3c44b8899107620fc49b888f04461a643a952e99e1208fc13482771dfe4b147a486f504464c74147493f842a001c165840f1e692126424893e86d708540038409047e3c4c0fe836b02863ba41bb83691e9e3cac3c7826904ee0d2c77f8f4907020e3c974436b842a001c204823f1e2607f497783491e9e0e041b58f2b04d209dc1c78eff1e924ba67a086f505ce4d5419952db92b6223210ac1fd03ee07e40fd8eff1e123c7c10a82691e564b6c16592e39e6a0da41b58ee925e23d3a96dc1fb1e3e07e49998f0891b73ba40218143269108560fc8f0903fa085434f86e5059a085a10ac1f91e1207f4150933104291a7e10988430d3e3d3a003cf1303fa001c46d82a1269a085a493c2c11db5236e00381fd11b61b9410b821b05a2010c79a8ee906ee0d747a7932d1e3d236e00382131e9e210c34f8f090ff23d2c36688631e8a3b6c056852b25be0a42431c1fd008e1bac10d48478d9a121c01b852b0f46126a421cf4b25ee4cbc7a247f984263d3c7a58f1303fa1cb439787331e9a3c2434f92f7042a3d14006829b1db6150c187852b25b51a7e0fe82cb1e6a0d7c1bb8f1f1dd2010c0a193470435084e7a581fd0dd2085c10d800f0052011c0218edb1e8a3ba410987331e120b2c79a835d25de3c7a1a0c6f90e45084e7a586cf0a56121c3748753127624f4421884711b6218c24d85bd019202b478482cb1e6a0d749688f1e800f3c4c11f87f91e3e4b8c0038f2b06a60d5c1ac934b25c23cd47748f4f1e120a8410782d126463b6c7a5889711321ccc41d883f114624dc447934f06661d4c1dc86990d8a088c7a4826d1dfd001e97187f91e3e08fc789826904ee3bfc7a486f5264a084c107892705960b3479a8f4b06ba0d7c3628ee91e9e0d049938007090e1a7c1128f45111a4abc41d851b126e1d4a1a0c34125d14c9e78982771e923cd41348eff0dea08fc99392e98446223441d92e8a64f3c4c13b8f491e961b1479a82691dfe1bd411f83851e824ba441d888d12461a843969327044a0144772532783fa02d4185829ea5d3228c9a14927a64a09dc7a482691dfe1bd497187f91e3e08fc78493272646)) (q (ReplayFast.packedGroup 6 0x4afa490c253259d235e0fc9320844307dc110434783f60d1a112c1f70449088e0fb8222851f07e4147428b83f20a2a148c1f905210a360fc828c892f121c24b4499890e126224dc4870935171e2d885c68ab319ec2ac45c58b6217122e0c5b10b811a3633c868c901b19f440641cf8cfe073a407c67d101d202e33e880a902719f4409455d8cf615722adc67b0ab5155e33d8556919f235c46748b791ae22da486c9211219210649088408013252c004486d929621b242ac94b10a9230e4a588c2921f2574487483d92ba20f2442c95d1109248e4ae893891df252447748e192a6238248bc95312a122ce4a988b29213258c48448ed92c623b2458c9631161242e4b6890a918f25b446348d191a2251a48ac8d11269237e46888de91f3245c47c486b922e21aa42cc91710b123164a288c48d43256c35044b992b612e241cc95b1071244e4ad894090cf256c43346a192461a82488c9290d41243e49286a08c7f244c31f490d922a18fa485c90f0c7d2426488863e8bdf24342f748e1921217ba420c90b0bdd12e647084b880132104004542b8dea089e0fb8226a8530a6435a8297284f00741a745d18c4a19cc2e85425835e508e0b981d4902319f4408528d8f724a329abc68526ad1a463408690a7d718b49f5534b8b6a4d2a427c039109d4c960fc932486d707fc1b552c18d0e4b0295cc6872571234e10088d2a5df080c97752b58e0a4ad294dc20325351e0e10087828957122c25544b1891612c294cc201253105262dd8148843307f410c423b83fe08ea11ec1ff04790a5e10082968d2b1a0434a468f8d021a3a11cc1ff047108de0ff8236846b07fc11a45d98b6a17622e9c5b50ba5175e2da85d68a33123c28c44ad891612b2257c48b095d15b6341856c8d2f1a0434b44c5891a131214fc201053d0a661008298853b080414e429b84020a6a2b7c6830add15ae341856a8ae31a0c2b845738d0615ca411c6851045206e342881a903f1a1440f434f84060d3a1a6c20306990d2e101834a9f0b080c7c241d98d0e07620e9c68703a5075634381d4903b1a1440e48218d0a20823cbc7c30f2d4bce10092f2a53b18a494e5421804e4da40b8819ea83f19c4349c6810c521a4a084c109282950760208540a837052c0df5419835e05fc22981db8d0e076a943c687250d505e32381c0a82b19dc0df54138976165c2825411802e0582a07c5130a8950369ba802683af1a1c0eb540ba74e1f82a02c685280950263578722a80f19943f587b527d950160bf8457250d4d5e3e39356a80719d40af81bea80318240d053ff8d0612ec305487b919221ea9bac68726e94ff624884fea7f71d2c2a153f99206259a9fbc6df0e494fd647284dc91fb23f42f6896310e2063a9f9c0e101ce009a9f6c61910624fb29f8c3ad0ffd4fbe33785910a7d4fb64b087fe909b213423b48e792a6239a9f5c173012e067a664c577199125ae4b6867d12d620329f4c7ef0cfa10dc3df880ca7171a1c25d859727154a7e34380ff253d170e2d885c2a7cf1a0434953e58e223302270c4b509c12116004891710894f8e1338ef8a7c3067c0bb83e6a7bf13fc303819e90e74b1c43949039242240a9d6c681275923c64b688f0a6e708049b953dd88824f722e8c5b50ba14d262da934880e71c4430e8073096a15fc27048a191ae22829eec21f071925863f083ad875a25829edd3c90fc14f66289865ca7af4d1c3f043ad92c6253a1d5c3ab0c120eb29eac7ed0f3e4f4e20787fea7a3056c0bb862703414f3e2d8879d0b894f362b28106a797025c95453c98e36253a9e3d2ab037d4f16044807f004d4f0e1e78476a7830f3c9dfc7a10fc14ef63da9360a60716d498153bb87164ee620193b7917623264b188c8a76b16c424985c0a7671fac9b653b18b62184c33485c4917325b445c53af8ce21a1c9d6c62b0d254eae3cf87fea7531dc49d24edb8fc23b6c45c5379a6f206729d3d3711299241e4b689070bdd4e963e187c70d814e8e342939108a2182440e53018b6a4c0246ac8d711a94e864b988f5929223d29cfc79f0fc14a463dc83bf25214e760d7937aa7371bfc392539981e6009a9a6c68708924dec9a681b5004d4ba62da92e88d2319bc2cf8690a72f0dd48695395871622f64a988bca7271a14228881d0cb607529c8c68508a24a1a9c7c7f30fe21b023cbc5b90fe21e5a9c6c2fb235d4e2e077856c8bab16d42ea45d1893a17429c4c6770b26144c2a053878db21d6a48fc5b50ba1029e490891e814b029400580a6a70b1be49c1c6d90e494e063b887750d81475e1c0843523ad4dfe3f6840b0ffd475e1a5840f067e475a9bec3bd07154dee343844902fe07529bcc07f01124aaa9bbc1af03854b060be92c0a6eb06dc07081d29183235c460535188264d429aed35d11f94dce39f829aa6e325b44b5536f8cfa1efc215880ca6db19f43df844310194dae3df842b26c14da60ac8155004d4d9e4b1896091ff23fc3ff895312c94d9619f837c91cb23f44b188e4a6c7254c47f53618cfa1fac4149351101a4d7e4b0935d92c625ba9adc8fd12c621c29acc17303414d5e37c881aa5474a8c4b0487f924221fa9aac91f1242255a9a9c1770f920eba9a8c829269f1fac3ff47638d021d8a9a6c1b703a9083601d820ca697189433a85d2a69319cc24e85d2911b01e4428c88d12b6) (q (ReplayFast.packedGroup 6 0x10f44ac46fdaa4e1bf468f8b891afa303c6c487a12ada518a3f1c6190df91346abb8d7c899b16c426688fb120a1c6c4838843129e063c26887e292b32ff45fd8959180550fe68f8d1d1a4a25663d0956090df011425945ddaad2353a2e3c4b5287d13362d885dd0b8e13340c7886f1086241c4ac94e4899b133426c8907129a1f8aabdc16903c24a446229579917a25c49f4557783c230325dbc16d02d22d2237ec6130c422eda275c4f709d6182a37dc6fd0df6182aabac77b063955ce33085c4aae31ba43d55559977e5564623556f977654745944c3783ba30daab6c63528f155ae5e381e1189d55a660081e116f9559e5f2956583c22d8aab1c33f15c955864159552aabf163c2a0551f85560adc8a75397aa3e557c9cb91dcaabf0d7c1b190e4aa3f43f4a8f924caabb352c19f8d8292d725ac346555b981e2e240ee8af6aab3077459555578d0e1a1423155558f6a1ee457555538cc251e2aa8c1692521553e0a18160aa9b1ed4a8c554ba39e047481c55498c26551e3d0866728f154963349524aa5f199ca975545a7f24d3aaa1c1e117795506334866b1bcd5496a9287b50f72300aa92c6132a4954f65dd8e0503c2310aa98d5312a6654fc30c953caa7f2edc7038d45187e1fac3cf9462aa7b54ec0f09539177954ee62295398f3e54de3f5940b101954d65bb81e117f554ce3da87b91a9554c630995312a4a1ed43dc952903c2300aa98c6132a4e5492a97c7b92a4954b6053868caa571f849aad3550d1954a63da87b916fd549e3da87b91aa154963cf9478aa4720944188e10aa43105c3cf86130cd217144829363116e25941bf82bb10050a2e05782e30515547e1ad91f8aa3b0774621551b8cee070aa7ec7a917761e8ca7e48c1918225daa8cc6132a2f1e74a3bc66928f133ce3cf87b502960f8c1db9515170e4a343109463129a255c606937110ea2034a3b841d0882075c67980ed15ea04840968fc2aa2b4d949f49371115d544ea898bbd1a96360c3cf928d26ca22dc4ac55138c261e7433494790b8a1ee49b18d2512ca4f52a88d3650b8a543e48188b4aa1b2094705550b886e4a42a84c61528da241445b8d531b164d962079364a82f196ca0b5507a7ce11e42fc81d4aa0b1344a625503a51a4e9c9f453959b024e545dd55018cb606faa7ecb8d081e53f2a7fc96127a94e566a48e0d27d210dc0b4833f0f7e4e544b854fd97922df421b833f29f7477c23c91daa6374c6c45254f98cb6191c0df534b81360f840bb92a88947128c0af934aa9ef21243a9496b92d62462a7ac00d013d170e30885c2a9e702d4013493f816a24faa78c5650b5553be3a283090535236e39f88daa9db1fbc21d880ca9d70d5c20154e9891e1972a3dc79f28f5539e4138ce8a9cb132c3f154e389221502a70c7a327a5537e2278779104153769c7881aa9b71ed43f054d9845209fa38ec71d0e3e1b02a6bc7390d814f4e3f693d2a9ab0c543bf54d3a5fe125aa68c44b271e2072a67c4470471533646f888aa99746ec2df9064a99318ac47754c78dc612baa62c7b9077e1f8aa61c1b701ea074aa60c4c50c1523be33893e68a6717044778532a7934f243ee54bf8fda242aa5ec84112ad4ece0b693b329771efc4708970a9731b6c9999294a96f100c4678968a96b14542a354b38f1a1e9aa58c3bf0fc152be25d856aa95b0214a55c175033d52a631d8530a643245c4739320a94f0c3c95954a5812e0672a51c50b121552862fb8609033d527e37384b0a93b12d4984544b8cc2183c2c184932895526e0758026a93319dc9c48513292f12c43718544a92b076ca49c0f301f2009aa45c58309261a3448d871b2915524633b9448a91f02540ce548d82e64dd49609368a9171e8c2e054898f7e5102a43c5130ae5521637584b2a90705cc95c542182ea5082a40c4bb0b5151fe3028572a8fb115c0ea547b87a61f82a3cd3db0b8951de0b483bd031d51d69fc87faa8e703ec95c54718ce2070aa37c60903a91cc63988844a8db19a40a79432a8d7195c2a354698f92115c411546780ae027aa32c5ed0fc1518e9b693a72519518601e809e91cb1b6c94a86af0f49138e27188e50b81517e9d2881aa8bb12ec2b6545b8a2a1502487c715121e24baa2cc0410959515e33892c292a306044a854558fd61fea953d2a70b81514e33b93c68b87124c2e194518a5e23be4778900a89f22e494854398cc250e2a26c55b2742203aa25c5c30e36246c34653f58cce124c9fa85c2a89306bc0df54478ce24f1aa22c179004d510e3da94418fd62032a1fc8e112e2204aa1ec6e7095d1ebe9e485c08f531ebc35387a8a877198441894398f3a1a3495385c4a86f06bca1ac675037d05260bc8148a8671e8c2e254318e821dfa488c71b0b8521164228910a85f1fbc406542d8f9220729f6c22907654cae117932aa6434c843ee53dd8e8a0a729a6c8310f3a4a323a1c0470e854c862f484dca613142c2ab52e1808a12ba967c5130ad94afe3a58544a57708a41d5528f8a6a1972945c00910c125b644493050195258e01e80410ba525760c0895b80ba182a4a9c74b0ff525460bd8026925707e4495494b8c4e4a2a4a4c66527d9251e0bf934c9097187c42549458f7e4f72109c2b5042525061dc928e841b1b5c106493f840224fa49cc1f7261124d636792e09253092c95d49258656) (ReplayFast.packedGroup 6 0x41ec20c90632a4232923d9c7a1076e2fd459c87ed081e053c83d84191c3e418a37eca8b0dfa2dac1f183dd0fc61ecc57a94e517ea2ce45fe8669106251b49fc93d4a9cb0f741f18b6b0dfa1ecc57a87e30f52052c1db95051a3e2de4a7286690fda103ca36890526c622dc4b2837f100608143a5950d1946544620c82daaa1b54841638fc2aa0b19843d085c526c62594330883127aa07845b74af5aa6a35123d9c3e316d61f8c37e87a907ba4c8c0a583b70f722bd4a8287b310621994a1f94fb83c22e1a3d9cd7d0f661e7c20794faaa0b0edc3dc879d0cd2171448288b72a3220c49b28d84a9ff10d49484af58f721f8c57a94fd987e3034791c8310cca50fa57ac7b915e93a563dc86690f3a54642e28831120a3c8c6074af5988e20c4a8c4a8b8dfa2dac3d483dd26460f8c0a583b70ce21a5434993e70c1a1e7c545859f0b322bd474a8c410cd217144828c111e4722dc9b24e958f3e3c6433f8d7f1bf237943f6833f26ca06ac285866b1d2a242c4574f1982da19fc3dc879f0cd2171448288b726ca2e2c2668d6a95eb2ffc690867f03562bd46a34bf9921a259a57ac7ed0f3e16c433485c511f6242c69e850b1a852a2e5b5879f07c619c49f3860d0d261bf43d4941107ba4c8c0a583b728c22a2c57a8bf516722a6c5fc8bfb0fda103c0388f3d08323c6470fd52117ad2bd63cf83b70f722bd46038b3b181a2a740b484cd00e2387a57ac3b7067e4d94a7e8f23116a04b44818aa728da29ea545c6710d262dac3cf93e70c1a1ea41ee932302960edc54594ff15ea103c19f94fb886a53ea57acaef03ba2bd2577c7b902ca19fc3cf84cd03ba2bbaa7fc1dd15cd2a2e1f183dd16f619fc5b5879f07c619c49f3860d02960edc0b694ff15162a043349510a9ff0f8ca0886710d2651845b5879f27ce18343d483dd2646052ca7f8f23067e2e2aa7fc7b90f3e04b4a7e8b87170616c433485c511f61c6c483894f2a0953f619f9196a8ef042c2cc8100a3d31ee4a8c4fc9852e0a7418787f31045341e2e2950f06f933ce7e182ad2299325693791ed06c643ba38fc30f052d1bf61f186fd08a206bc0eb93910c1205e40b0804323d2011401e802916d61ea41ee9323047e1e7c38f867703761d7c64a91db1e7a3fac91790e3248a07ec09082c70a56032c1068cd7910e218264ac40f082e32c238fc3e30dfa11440d781d7272218240bc8161008647a4022803d002600442fc8b6b0f5255b41ee932302960edc9bb840727464f9c3f487f30fc60a7438f8c950cca19a46be8d4519ae1ecc7e48cf31a0d32563cf880312ce259448188b30b8a0df43d98831129249648c487b907ee34723d9cd7d067e351238fd3a30cae1fa49c885f927ce101c3cf8451035e075c30491e907ba4c8c1db874b0a8e1ecca3b94fd067e477c7e990d10e3e10cc1638c94a9fb35c43a88cae92575464a1f8d7c8f6720c44a491f924b240148e790fd24ce46243d987b7058e1b4424383f705c224aaa3bcca30ea234ea5b5c3dd1aa6362c19f8b6aa3d71d444004dfb850e42a48a382b91f4d2dae3f687a907ba4c8c1f1814b076e2dac5db840f23d62eec62181ab086a07842018e051196233445e838b0bce19c4621867f0d2a55bc2cf85992a82379c6fd850b121947ae20783b70cd21e8c9b291db116a11e448191df0b8a10d430a8b4896d71bf41f18451035e4e440eb860902f205840218b6b23d3106416982db0386234c323830f10452dae0a583e3076e2dac5b191e919b52dae20783e30dfa4e440bc81610086011401e8013002211443d4956d07ba4c8c0a583b71f920a5c6798d0b16d647a630a87a32a494636a8793649f931c7c7e4918d0572432a38fc1af08a2075c07680ff272218242fc81bb27ce4e8c41086570eea0c549c782810db21c7c2a38b4d0b5647ac8f687f723d133ce219828722a51bf637e83dd07c64c8c0a583b729fa33cc7045463a6ca361a679c7a32a111bf60a583dd076e1bf4679879f104a54346aa88250ce24f9c30686690b8a241445b93651b1933ce37e814b07c60f741db95130f6a546467994630c422ddc3cf9514a8c70edc0a595130f6a54643f586710f3e1f84a8a894d26e2203420e843d17f606bc0ea85f927cd50fe3cf94fe99e70edc0a587b52a321fac1f183dd1a3a2e1c679879f035e518c60646fd87ba0f8c0a583b70fc61bf40d7952728ee50fc3dc95132a2e33ce3f587a919e551de1ee83e30296549c3f183b72a2651dc3cf840f280d51de3da947727d225c4a9dc917273d51dea7294771a89549e1db95268dfb1bf4a93d5272a6320944188d88aa4f549c41288311aa1549e3f188251062381c5e1879f2a4b4d944acd50f28d91bf64ac86fd0f72549237ec6fd0f3e549aa92c9590fc65604a899525086e54ea4acc7e32a262564a9886650cd254faac0c16d086a54c431a958112e22034a895581917a4a424acc7b512b250faabfd57f2b0656048a282c31f3d560e15182b9056e3e92ac0c2ab055a3ed2abfd57f216e3dec15890a0aaff55fc7bc82bd214d55fe15382a51f0155f615182b91f59060e09f8182a823002ca08557b808655de3749316aadb003400e8160aad32e34aa1c1e1182550fe69287b5287d549e30c87b92aa6549caa19577170d550e9f4843712e255ec45e8b4302da542aa93d543188953963d08d4492b3)))) (q (q (ReplayFast.packedGroup 6 0x1b641404d81a5564b8a6a4d3f30a0f4e8c0ec81d702fa141a685d3a510412dbe07180e9004d2ca60d981b115eb022c0408026837b06f432481c693371fb43ff492b8b3a04ea45fd38f117720749d4881e90731fec05f94a88f7b1a9c1a547b381de04e23d8c717122a222a37ec7ef12d5132e2fc86070a0512e62ce8500891303ac2b6405396522bd43d08053029e24ac1f180b10fc619842e2871b129e1bf41ee87a9269a1e840a781e10f6642340d787bd2a4d035659d81e51501014e4958b2910620f741f1892b165202c43f18af50f52014c37e80d50f6254a40a8d4f91039035633087a1076e0f8ca1f8481076e101c20c9393239e2d64160900480a710744958af50cc22ca41f180b10fc61bf41ee83b71a16014ca94883101aa54e45c740d5aa5250fa029c3dd0dfa02c44958b2907c61f8c57a84791a161e84228844f00a603545b7414d8d6a1eaa06ac7a91062103c92640538cc21e841db87b901aa014c418955281ab1ee459d8831287d014e11f8b8b02da05340a887b90cc21e842d88679119e4edc45d88bf11721c6c420894d0b82122402994c50d92132c3798717125a12e406b80d5133620e2685c7a1029e1ea4418908c96ef1ed4ab04af587c602c4594892b07ba2bd43f183b71a1611445bb4d0b876e54cc68588310cca50fc6c14d0baa6610741db882b2a7123069f488c12a152bd64958b2907c602c437e83dd076e2bd49dc8b77aa6a1ee433288310fc653f40f08b77170e1ee4a1f4af592561994594883107c602c43f183dd076e342c57a87b9287e53eca7e4d0b8dfa1ea4594879f125620c41db8407280e0f740d793a3069247e43de955c96534d941ee83e30dfa35245dd8a6714d224ac1db9445035e360419f81eb16524b049ca84512746075c1a480ed01c2342c0138433011641ac0c38f1ca72b38344139394a88b4d941f180b12a794e8e0da817903a94d9649586610c1e1bf41f183dd0f461ea45e2814f28da24149b188b712ca4d94aa181af03d62bec83181bd035e0edc203847908320dfc84681d503ae32cc15188270c12038482c8fc91b1d4d961db840f0fda4d9483d837f1006106483182bb194d41fe19f8c12925702c41f183dd076e24ac6a78bc11c0a18540a787a328da543ca31492b81621bf41f183dd0fc624ac83f8d450f720edc6be81af282a378c335943f104a381c3dec7bd037d41fe05883dd1256351461f946f1af93a56a6684969257511437e83dd07c602c44958d850f52053c3d087e329ca1e841db847920c641fc9d184351d294e8e20c87ed274524aea22814f0f4202c437e83dd076e24ac3d48d1f081e1fb483d841920c64e8ea908ca2925753fc3dc9445029e0f8c05887e30dfa1ea43d083b720c624ac846953108324e8c65787e92a4124ae0d781c10cd224ac32393a32a6153fea22814f0f421bf41ee833f0f5241bc1a48145036a075423c94e5881e41ea0a4c1b5029151be0d5840f0fda2daaa22c3e301622efa9dbc435276d4ee60d781bca76f05b446781ab117e21fc0e753938fc20eb44025291835e07028efc2b9058e418278cc71700f2390642c89329a9715942d44bfb8cae207a5dbc17d28892e3607681d68bdf19bc2f74b6b867e10d49dc88ce9673166434a4aef8c2618745d14a8b889a03b40ec49b78f7a4f9c2fb85f927252566a5e87e491c70b6c46982d28f83209459947bd8c92191c228946f08a2207226fc8e309bd1cc62fb881c8bdf167c34a437d81fe075a058c3dd07c61bf454580b10e621f043098671076e1e8419f85ef029e1ea44ac837c8bdf1e843e086130f722dac33883b70f524f9c2fb85ef0cce26dc24985c111f61c6c9b188c7129e25943de87e0919f05b4a7f47bd867e103c3f688251672200c20c8751166e2d940d584350f7917be33893e70bee0cfc3d086130b621ee45b583b715de19a4207943f167220942f78b41176605b40d584350f7a4edc94845efa7ce17dc34a8591168e2ed45e3867f02da06ac21a84b50f7a233c2f74aef8d262e9a4dbc33f0f4219c43338693136e103c3a88b3908322d6a4dbc33f167e103c3f681ab086a52dc40147c196d619c41db87a90f822e2c3d086130f72053c0b48e41099a1a4c5778c068f832dac33883b72586184c5c58c11029e3c62398ca8b01621bf41ee87311afe1ea43388b6b038e19c434084790d2a4f9c2cf85990be21f041a583490d6a1e5400e85198362146432e47c1867e1e7c620843523bd1cc60588a8b0dfa2dac33883dd0f82303419f93e70bee26dc62287a90f3e103c59c84790e612ce60e091db137706c41a449b787c61bf45b587c116862a2c0588169181a542c45e8971104a4fa23e0c3e3164e07745dc47bd880e11e420187e9103902c670483e307ba1bf454587a3076e2dac0584731aa022072058c0b1029e54221bed06f06fa0d2420381b1038102c62d88bb7137626dc5c68b49067e06ac21a867f0cd21e8c3f6840f0806232c46688c7116622f443f890d12be4d941bd83870716073c4018151029a1ef43e080b100a21b443984a8b87ba354c1ee86fd151619c40e3867127ce17dc5b58bfb1a3a11e43d4879f1672352c70f865b1039387e33881be96d719c40d7950703812ce6412843d24b114ce33384930a652a2e37e87a907ba34841ee8a8b07c60f745bd4a8b881e1fb43d083b7029e) (ReplayFast.packedGroup 6 0x26d29d8c1dd1321042e08581e114d9475e3ce93b08217122c35b86a90eb219dc247875b0a822944b1b93890b3a042c4da46bfa6ce4f52085c419037a004c35d86bf0d621aa400d81c90e42042c227847b032a0f8c1ef87f9047624a44ee91d713bd042e00986b700421aa400d829f02160b4c09a80950ff1294635b86a90eb219dc3ad84190386193c0de86bb0d62121452889b4ac83122c2478546ac7f18645328a592872512c2ba9631149558f63da86fcac7716742a04f15a0ce41d41aa90489e031df42b94a5183322942777ceef131607744d64eef83c207944bc49299dde3c54494909904ae3c02b1cc48b091a18b42815637932258d60f28a6ca2db45b4536562b840a429c16282aa94a316dc24683df03221f343054a478f9258aa521ca430af2160c5234a4394a215f45214fcf8c4e3f3ab19c1af0cb958c6245848d012e18b427f562f9f663f741548fa29e2b3bbc78a90bf048a443ab16c6750ba558ae0bb860aac5307844de562781ca145c2b65625ab1e1d6439d881aa8eb183c34653b18cd251d42e2536f8cda174a31ec5cf09611006414936e87ff100431e83fe8ffb052c0ad93b1188118d63fe8635100950ee30c943a8e3f02d438f5623888610f464d562183ca2a0ab0fcafd086a2baab0ec00b001a042ab0dcd151a1a20ac689561989621502b0bce0f104e384aad5c0512b5524860fb8920ac2b016c04e56138c0617cc0cf5611861604d2b07ce8105823a72b06c3970dfe08dab05ce8f1c6a0a9c73e56098dbe09e401f8218abe709ccaf94c0988621094604560790b22222b02c6ad0eb956e615395b8ac0714ac65c560186321c143bd55ff8e0a08eaafec44708f557ee37f823aabf3306c2498c16abef2abc2118afc87130e2461155f5887a345a109c6cf042557ce37f95f180b608eaaf7c733051d57b63828236abd7017c11a55e9888a358275ac72f0ea53a2e02d82389d0b016c11a4e3d821e013403b4e3b97f2200a180ce3d1c760bbc1804e3b9c763a1271ece3d1d6a0bb474555e7886210ac2128bf4abcb335c06055e3a60a030272ec43d18ed2f562128bd49cb7110c21b8c049c73013cae94389886a3582180c2dd06020bf471c83891cb538ee16e82f105d638ec1c48e5cabc30e0c11155df809e089aaeec4db0e2d576e39a828eabb31bbc38b55d780a20bfcae955d5831a01daae9c6f70449574605795b2ab9f1d5436055cd816a1e0aae5c855114d572638b95c7922a2252081c0570205571605782e32b6356c419855c38e0a0daa1c4c6830d0e02d402f810a870f0e242f68386ab8302d4183829aab7f00dc24b95bda5fe030aaddc02f1de54bd636895b725ea1d4a3d8c6ef0f6156e605695b28f631b2c3d895b6a9ab1ce4382856529a956de01a8ef2ab6b13c498955b38e6a0b9419a95b1a6360a3aad6c0512b5956be19a821d018956b637a95ab85d20cd499a8224ab531a6434e875290b7237c42d55a7815a0b7c14755a5889a2e32ad1c62b0d2156863b3880eab3f12d42be8558ab3b18ac0d0559b8c32185c6ec55998c12206c40e870506260e9c11e55978d5e4a52ac8d5911b7e15f46ef559586da0d5c8595593ab260db41ab90ceab2743641b091d0ab2315e42c18dc6ab1f1ce43ac558d826616b2a21c825288513d627a86dd008212c2299c6110a65562e30b857d0d1905060a080b3004d562630b85df8cca1a322abc97312ea23d405385570bbe1a32ac3c627011205740cf558582b650d2ac1cfb5216e0b1c8d6558185b60a62ab7c0410dba13d4257556b8e7e1b94166875ca72b55ac708518f859a54328a9c7b527294426029847c9f9f056c2e94efb840207fc101910922a6440417391409de310d48f04eef9de2096412682651ddd3bc6778825f048e3bea778d18f1de13e1686382c31f893dbe7e78f851edd4f9662993e519c9558601e80a2a14f55848538fa5055e3e02853c2b5214d55867f390e1055a45a2155c2ab05620b0c85642ab9f560aac7c55173848e093485b516d83c226d21f8c3f122e60fd491343f187ee0fc48b6555d867e27aaaadc9e9067e27b2aa1c5910d1d0356aad80d503d6078454e50a7858e429aaa0c05307d554fe1609170aa7b0a9c7e355358612545aa99d199234a0d641ab8355239e4194abd90c6a1ef42bc87b82a9218954a67c790f705824312a93c363211943e68638f91058243e2a92d175236e0a9c7f85521a6aa1f92a8bc745053102160478085004d463e1299090a0ff41fc60051179b0e0cfc6a75109a22e0b841799108a22f463c16f9116a3a707946095067a0ce474c8688371207d474e1b7836d20dd419e8e9906706f24322a89d5131efa0a8c7d85513855a0a9c859550f9f42450415c90a2aa1b1b9410a550b99ae3bcaa84c66d0c464f9aa83ca8f0b0e2ebaa82c81f10421f1c9c75501835e500c9608d4908f23602a17c7b5285d53fe331868ca9fb1aaca7dc6bd0f4d53962288d48a98b010c2ec54a98e1a132aa31c043008e174aa22c08b02754fce33a891ea77315d409d53b78f1e49fa9ccc34b0f2a1e4c40e417da74650dc94381af03ae057c0be9398a7531e9c37385d2a74f20943f593958fc24e9c40553658a2e009a9a4c5710ade181c32c81daa0d718949a444cf899e241a0e3c67502be071a78ec67526ed35269d18d489e0b3c140c390509b07)) (q (ReplayFast.packedGroup 6 0x2d844af896703561fb446380a729fe15d42c18579174e2ed425d964316d25b4621c96b898fb101c20c8c7d19621e7c3a8863498fb19ac9ea47fb957201c463e451f8a3e1fea476c6190cd607845bd87b92d6a50fc5c54839a6ce23b4335875110715b3e0ad81bcad9b4c4c2ec56cb95ce2be476dc3bf1db554be6aa952f1c155b262ba9682ad8f2b9c59395552d8b0efcaa456c38b062c3ab60d3cf1afd5afe3cc96bd8c4e599aa96c5752a595aee284850b28ba37f2b5cc28708095ade1db847aad6b0f4c1df8b7aad6710f437e56b1aab20784b57c1e5151d5a265e3968917715ab62c1858516555aae0ad96912d53258c0cf55e7875a1f7a692c42908463492601d5e7180630529d5c41327555a9e1a783b4ad4b055c0af8026ad475974b50c3bf1a515a7e1d687faaaeb1acc10086b92ae95a760d981c2ad370a743529316ad3312342db860a8a3300742dd8518ad2f2e64b4acc1f03ba2c0a3d7c6130f5d58169a286d92c095a4e62081e71c055a467e78627287a599aa10c5f928415a3e80283631fa95a3690692190a563f82938c5f70c121f2494451c3a6fe35a287bd0f723860aec1519182a3874724157914ca2ff470c93882a922fd46e67e185bf1ed145268a482c1054e45da8a4d1b9056a4522a00c5f728014f86316809727c2529292acf4324aa097c875568b8366145c05e56898f6a5972b43cf711eca0aec7b4553f840607fc1d85221854e54fa90fd223243e14949105685812e27dcb1c4c038846300ab41c50509fe1b7425956818c5a067c0d0809b07cd59feb3f81e703de2a6ab3fcae503c62ff2b3dd67b1e552c960d88203069a1aec9554aa7954e078c0f78c3e954f2a9c0f38b24a77f184c9df567d8c5a3f3c0ad84f1033d59ee3168fcf02b613a40cf567992de2324201407d8b62199c484407b80f6000403e47df8fbe17843f356778f6a19ac3cf841326c159d64a69371101959ce1e786132cda59743dc96571a4159b633f8d6b035659b23d7c7af0fcd52fe0d594be9db71ee476d88ceacdb199c2d88dc70fda59b49ea56719f9e599cac3943cacdf05dc04a83e1034952a6309879d0b821f9c24894a8a3af184c8eb53ed88aa1f240bb83e127d959b62858bf8810f05d4043819eacd7056c0df565d8c3a5972b34cb2703c63102b33c15b2601599661681e3161d5986212840b2cc10536352814cacc71ed42189360a8bb165ca2e56618f6a199c3ce9360acbf18a42ca868eacbb19ac2498ec4acb718840a79546acb3500c19082330452028c09a56578cd61e74249937f2cab4fe42e056538b32590c2fa868eac8703c43bc8570ab4f569c57e842b15b558460bf8453250d56b62cc868f0bea17e42b6865903a5569e20f842515d5300e20f842518055676ace81e303ce2a32acecb4503de29eaaccc0e9010204d297ac2c725e9557612695aca74f1ed49d34b778c322dda7e4c0b51f9150e630c9438a7eb18449fa4e5b8856396aaa1c2a72b4d2036416880c967319c459c54758cc251d231ec6e70c7910063f58400a99f1be49a2547d8cde550aa36c0632b312bbe3108aeea8b719dca2d53db82fe51f2106c61528d907d60fa820c926b00dc49a536f8c464dba406c7ef084a20329b2c3df02ee5672406c7b5101947ee2b8856f09864d92795c5b51e553b163ce93db0b8125863da8961269d37ee02e84e909892e3624586bb0d5219d4b214b6b906a20c451f4a51a4023f5c29591fa949b06bc5c64a27835e56924fac4391bf527be20c82d887e328942458fcf0d761aa43d689ef144a122c7e786bb0d521eb40bb89f507e217dc0d04a25883212124fbc6b10d521c8a4fac6bb004a0d3c1f886b10036523c4f783b1299e0eba4f7c3f10d52004c98b86bb004a0d3c5178a19067e419a4efce931ca20d8c76249dd812a1c92402c6b70d521d6cb2743f187e227bc0a5848b1f9e105c4ef8a2713ba19a43d185c526c62594402874b0ea2593c51249efa9922796536883114ed277e0a589df09163f3c53249df8cd21fb44ee88ff8f4623fa4eec60f0c26184453889e31499270630786690f3a20c447fc8ff0b890fc635b802107e20a7c00986a91382106424282d307c61fe24e0d4c90296122c7e789f513de27dc330860f0f4617149b1896527a620c44ff43f18296122c7e783f1080e10640dc89f513de56943f686690f4627140d594c913ee183c4e085c5090623ec20e8447118e557420149c183560f7c4f58b6b13fd0fc635b80210d62006cb2983f1053a5844528847b284a0f7c1f1819504764d1449489e513ba277ca3789c0aca7004c35493170ff258441f1847b14a3113c0c28a5087e31aec012834f09163f3c16989f513de1e8c20791db067e0fc422389eaac23004c35b80210d52106416c82db053e1fe41f180952c2211eab28ca590ea227eab27c6772c81593635d86a90f5958de4b793670ff53f3e33a8fcea7df122c24793ee816302c44c881dd0ce258dab25c6230cda247a92ec48b0d761aa4311866d2c85278e245848d0d621aa431485a109fa13fc04c8722816354242f794570d521ac439086bb0f4a122c53b8a5914962994249879d24ba499c38887d913c602c490556498cde4f9ab23c44f0905591624586bb0d52189cb21c7a7123d4ec63fa865c82171aa435b87590916123c33b85410216167c9d89637a75a) (q (ReplayFast.packedGroup 6 0x52c2a97c419037951563cf96b727a54ff6b21895ea50301f44b79442a3d7231c2024a398fda28e256fc5830b0e2b7a5bbd4430fd64d7c51c4a5f887a50ba51cc41123d525ae3ce875128a9068e0d18b7712d628e46d78a3b14be052c0ad948d1b5259645814a5f8c32198ca1281af14be1a3448e8917250234a43dc83bf277e56146d44a5f8b06161c6cb93eb160525ae0b9939d272254ec3dc93fd0296056c4b596c51c0525ae0ad814b0f72509420e81732572146c33186192a5e25ac2c385792d8e58fc0778a5f291925ae30c868d12d6246c3f7871b2d8154be1df952ea7fb54ec3dc81732722509420e93fd1b0a38441df88c10bc654e29fec173272254ec9ce9425083a551c9fe81bcaa8f1ee41df86190f3e1f844a6895726e2029ca2194ff0b0e2ccaa9dc17327224e74a12841d1a9a285c50c8d211aaa198c30c87b50fde25ac2c185871a6e2b9ca40d48d27d54a069408d5c96ef068c5bb8daf0c32198c5cc94811a521ee41e4943f1ab952060d18b771b5e2e640bf866303d64a1c95c8b031aba03bc940928d8af23692940c619083a115cb1e8db696ef4e745bb9281177e35341e487b92cb6551a940d4810f724a0430c939d2d6a4a3463e953b12c94a363cf81af25c61864331928ca9034a0430c8663273a351c69b86750b061a34b51891aa6ab1ed46aa528d9772373c946858326a94a0630c866325021e849535281a73a52043dc9281174d52062de86190cc61e74b694b7796ee2efca4095479c0619d43cf939d1a9a5ac49465481a73a551c6a652818792596a5bbc79f0c324e745bb92812d6a52043dc87e12d63253cb51d3672d455ab607792b8ad4731f49bb5481a73a5ad450b8a191a8e128ca4092c11a9236042288407280e3552940c6190c8a19d45dc8d47251a255c05394ff250215e4593938b1bf1551e1e487b92cb52dde30c939d035e551c0a5943b0b0e15e4b5a955316ee1ee46aa8ae71a8659ee22880ef03ad551e2de8619273a5ad43d4954120ea551c0a78b7aaa8f1ee43f0894f26ce31f40de548196f64ffe0f58ae6a6434d2c9f047fd8a06520428044899b2e1ee4b5141a38ffa12246d786190cc6307c28d96ad2a8e34a40bb93ff1b2e160c953868d1b5224747e786750c4e056cb48849112c64c840d1871107c231ca9ffd3ff1b6e59ec6d4815b03ca4d2c9f08b02acf71ed4b56861903ca4d2c58193e118e6052c1e89552a7ff05dc34287c92cf635743f681ab0f9218b40bb96ad0c3219e46d4807d123653fc2bc87a91b4a3b249ff56ad8f3a5ab43138da8ad5b1e643ce96671b51551e2448c1f11db51bc6ae47fd891236bc60f81e117311226335848911da311c30c87fd2a8e2ffc1ef817727a231043ce92a7185a18b49e581a11556052cb2cc58728711ff64a7871b26ce31f43cf87fd0379551e3dc86190f3e52c2476c66b11da0f7c0bb93d10f3e551c70186132cb24f2c6e984932c4e1702b2cd54711da0f7c9e8879f0f52146c90e83d119124d2c2d68dd32d5a49bab13d36312ca4f546c2554791da0f7c9e8879f0f5205dc335851b0c3248740f29547144a4f2c3af962724f1551e30c954726960f4455c56278ea25b52aa3c1e5164e4a9c587486f8dc621ba476d54711da3532aa3c6192a8e31f44b380a729fe161cb1393fd8c3231f44b380a729fe15e42ba8965122e240c9fe8fcf0cea189cb3396450dce1e9c35e9585036206cc9e2813aa7fb1864335879f2826351cb698d430b8218b404b84bb27f9589e3cf96caaa8f1864335851b2da206f40a5815502b60564b1f96590f3e53fc2ba85830af2589c3dc96b10c5a025cb41860709764aa46fc83b72a8d589eb698d432dae12ecb1356b18f721864b588dceadaf146c50b96d31a864f1431684bb2d055b5666c92a719815b4e6a392a71a6d5b4630c866b037a052c0ad965929fe161c5738b270f725ac61df9546acb31e7c48d891d0e36245c9e78d4728271ee4a58451f80b6028203ed3670e3619ac309879d0b82147c03e52a78b06124c953868c891319ac2448b47188e1884b588bff07a6504c62787b52cb1504e5a3862113ae27543e481eb1556504c63e8967014e240ca7f820d0aea160c2bc8c41185a30ec2da84a30c4a12ec9ff962712a1504e5a381eb15561f2434283d30f3e18844eb89d50cd630449ea896712ca029c481891729fe08343ef85830af231043868c2d187616d40e386251b022574a0956bb8dd21e9ab58cb4707921ee4310866b2cb350fc60844898cd612245df862107a6596470887b5287e3612b2ccbbf11da35341e986210cfe19acb5896d3080e106463e8d8519be257c4b381ab0fda50fc46389030bce08344868e032cb25b4468656598a1637f43e4844b0ef203c441196bb0cb65962b69c8ed1a9a1f24225868507a61e7c3108a6b14da19fc3358d8503561fb49ea943f12be259c4b285e71216240c48b850b041a1f7c6fe8e03038e36040c084c31e56374c3888c8907ba4caa476d46f1b091afe2b78573097616b2244c66b11da0784b588489272a5b4c240841d28862e2c35f896eada731f45c596b792be10f4b21d371288512264da89b10c3219fc335844b2c865adc0de814b171606ac3f693d5081e50fc4b388ff0bce029c5dc890d29fe057c6c085090a1615d42c18bb5174e12ec24456438c32101c20c8c7d1716) (ReplayFast.packedGroup 6 0x5b9c3cf83cf1b9a5ce46be97712ed632144b287110fcd49c693883cf1f9e19d431396672ce25a44ac293130f324ccc0b1817702ea258c0d4865b033a5d441f38135019a073c43e89170fbe1c34140823d06222072bbac49324cd5dce25d85972d055dc61f0948eaedf4aacac2576d83461e7c33584132cc63842bb5c66b26fd4f1e7e786750c4e056cb3396450dce4f1aba5c07b10aa2202a32d1e121020d8487553f5929a4efa484c509121116ce23f85b32e954c9606082251367224443049af896a4fd23a7c229050116cebb581e30b665d7ca2b8a8e8b675dac0f185b28e9b10c4a21470f922e51922f2c4130c6916cebb5975f151e2e9cbb68bb90ec615d42cc8bb517161e7c285861d136626bcbb787510e9a1d3c3f6840b084606ac25a850b0c3a19ac33f937f12be259446388f1297e179448b84050ab2179c2d993250fba226c38792e4aedf1fb4205866b1002257ca5f85e7079e50fabb6c61d2cae2e2abb5d75f17314c2631192e88bd317a49844f4f891a3d3abb4c7b5273d5d9e42f8852aebf077cbaf57658f92115441157638f3e5b32bb0c7c910355d7e0e496970cd618846ae83d327aa50fc4af89670bce52fc481850b041a36946d485990ec54c06b85891f26020114a63575d829e23fabadc2a321c935863f587ed1ac11f863dc83c50fc15d6636c8720947319ac51c488d9242013c446575188465d42babcd0d064e32224a8c79d0ffd03ae0138951045e020407584c300cd5d563c19701036619722f2c50b11e2242c2f29308aea75d4c6ad84311b115d4e211843d1b655d462148d1eae9f1ba4a59574da97e257aba5c47f1b5e077c5df5749a5ae06fa999c6a326655d1e4a896fcae8b077c5e157438fda52dea5b93d288ff11fca6496e8a427484c3888dceae831c1c11d49578d46255ab9fc6b10d761f34b4c557583fe55d29d8c6bb0d6e123c9d8573d891e145c9b446fb8df61c82780c6b1091a1adc2478f00ae7703c42d154798c2651e203ec67f03561fb403e57399afa51bc6a2573787660eac3e2834ea78f128c0438675278d5cd672b8e4306c23a6ab99c15b0cea59149e3c7a70d7a4f1ab98c053090952160239484ae5f12b402281bc8c7f238431f572d80861fe2b95c4c3004d5ca627d8728ae4f0c2c469572580865b6ab91c6a50d4e1fd2b90c143069d5c7e15c8fe6a7af18849eb9702ae3b4c4cb25571b846a08dc0318706ae33188c974943d26dd5c162788963095d5c0e3108165031d5c0605d829eadfb12fc79556f9a5e61972b68c73f05395a26040822f04f958fe0fe820105a558de20c875e9e5b3cb421e84351aa13cb66c484431a3d3bae7758f2c846708cc1da554d8c264f3aa9fc6d912ae4d1223fc47f2e0515862b0865ca5030f4c1df8b7e8fcf245c3f34c7daac204d25bbc73f0eb1289636c872112af1ab43ac447f8f3e11fcb7c846503465bf4b8283b70ce2052caa089570d2628945bb81dd2d122e9a4abc47f2df2550423281a32dfa5c144ab8a25889612024abc4650346515c23f96f92dfa5c1402983b70ce2052c33589572c6e070c3a581b105b6010c0b04957ada24a043f5895688ff289423f4b77964e5534599447fadf25bf40a5851b2e021d7c63e8b7708fe112ca9f963f0f3a33645dc875107924862b1fc51b0ebe487493c83c90ea22d825bbc14b2df22dda940cbc70fd658fa5bbc66b25021e7466c8d7f16ee382a63ec51b0ebe19ac63e879f12ce240c9e792792e2f1d4466c57158fda23faa9fd53f0fda3482b89c5f70bf20eba940c66b0cfe5bdcb1b875119ce32c40d59280ac6f5bdc8eb8e0b1afe10f4b1b553f9a8e54fc652563f97722d84a9fc75123ad0ec62fc85f7076254fcb1f56d98f1a1fd24abc1650c4219acb6887b50fc25b644ab875110ea33046298075031d5b4667396d1191d4cc63529330ae2303442ac570f8d6a0a7ab86c1dd15f15c2eb75927eae131e343fa86a52965587eb0f843d08862b6ab83c05701393d4e84481871ea558de3f59636ae075bf4b7496f92e0619c4b8281c10cb6014c1db83eb2e0e50b6225942cae0f1e7cb80952f0cd6146c3af97070ea232c4a2a8ce6ae0f5bdcb6c92450f6a103c6c6570580a619c428d841927ce1e7c3af862924f21ca43a893e524e95c0eb7e970303794a0621e8ce725023362b81c51b08321e7c3af9279211a48743a8818916c131863dc87b518c15c06309862117714d563dc93549dd706240c68eeaadff0eac1d9817b069d5bf6b7c87a8adf75bacb5b56f9aa125ba2b7bc7ed0fd63632b7ac7c910415bce3f687eb1b1158deb1b9442ade317cc32e56ef8f1e5aeab76c6e10dc61762b75c6a70d6a1d62796d073030e3cb2b74c465034552fe33f94beadcf184c30e8dccadcb081c1e890daadc7015c07196a4adc31cfc14c56df8af253fab6ec879039d5b6e3729316adb35a7c3f056d781e24adab68c4172da25b32a4dc0e529355b569b1863eada703c409c56d1840e2594459837ead9b1d4420b8634ad8f1ba43fc56c5ad8a10f42228cf4ad8b362421c8d10aa731ed4a9c56c18cea4c0e98196ccad6f1b843d256b1a2de453c15b90b0ad47130c2b9565b8cea19725bbc43d16ed59661e9965aac8719d49d4d3a926011ebe388866709261ebab1fc22f004d58f62f387e0aa8f02d4190553b81fa009aa58c7b90c32))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb425c8a49129512e624e809709712eb69e38dbc8a9f079c2a791c31c211f8e2a791c3175a1f8c52a81e72e892eb65d684130f3e470c2a781c903ce077cace8bc30e9a29544b7861d26ce2e9431a849d0b3a4fea5d6d1c30912079c0ef8baca387470c2a792530cde4eb4a84929d15de29540f181df1525494e8e184890ce24eb40f181df150d470e2f791c294ab0f3c52a51c3a992153ca8483cf0912515c57781df17662956218953892975614313815b1f9e06cc0d884a7004e4f14a5544ff893a18947a7808309fd153e8e181e703c62cac24481e303ce0f3c209854f2386252c232879f0f5248741f3823f07d249340e480951eae5d4420d92590542116c802813505ba00ac1888317019644fc93d8861009e2244ae9494ba386153c0f381e30392252cb3f946f15ed252e24481e303ce077c8e18a5508ca153c929894b1f9e5af40ba84a5094e5cca929c1df03ce2de4a378b8894ab119452a8b15175a021c0ad9270a387153c24491c324a618ac974929d0cde568c3478591079e078c33f81c915ce599458f92bd164d4ba631581e30ce21a3c58b83cf28ae166433f8d3d1b7e377c6f292bd8f7205b430e84b50b6252f49df5253a386153c3cf9253253a568cafa525383c612249298ae128de2bc2929c66d0c561194961894b1f9e5af4b3393012d2205d49899333252a0f9c0c981c72cae106a8e1c54f03be2dec4acd46f1715132676284c912b137ee24e906b28b623b22a7c54f0f3e0f3c0ef81e71bf61ea490e8bbf07c2470a928c0971255470e209879f079e079c0e496931b0a19a421193d524b225a422a88d52eae11da6fdc54f0f92079c0f186850b6a49440bb86270c16189c5358b2b1bf6561c26191c2a4a3077c0f38bbe8a9f4af43d492e90cde4a742a7862b2b461a3c2c89251085a0f3c0f181c92cd22be458f86130cd206ac06b943f27aa17b4b6e895ea4a31e7c92846338c661562928c1e303922b5cb328af908aa4fb4211872915721c44929454fa57a4ba494e81df15de49442a754ad8cd24dfa928c42d08260f3c5dc8b8b0cd206ac3f6943f27aa17b44af896910f2231c46a81cf080a0b8c23b454fa57a1ea497481df03c64a74577866f0f3e0f3c5b48bb9151e2e2c22a96530b6219a42cf81ab08462ed4a1f93d524a217b44af8879297e153c0e752bda5d21f243b186230b3e1644a568177257a37eeb5e815b1f9e4ccc6fd819ea95b077c0f18a8ea5d3078c24492e9295a0f3c0ef81e3175e18ac3cf8d73162e3794b378669288e579c9ea54ada8ae2c5aa23cdbf0e22320a974c1df03c612243368623162e2ebc96181772ce1484e339966a9d7f1294b2548ed89465d1cb5246338c7618cc9d5470f8cca176e30c952a8b67158c30544a98bc61c3a244c1e7095111fe2d985db0c5611fc0ad851b1f9e19c434792e90dce5c140cf8177095223b223fc4a9091211fc6d444a9879e3afc2ed86710b6618ac23f851b2426511ca568fcf2d22056c97493012626002c02084a9037a1e649998721083657d4b2bc281026a0b5c183823cabeb07240f196650c3a5b2aa56cebf0912351ca378d7ea88f484c2d985db0c5619c4afa84a31f9e056c9749645094252b43d386bd288d57d624485db0ce24b0cafa52139d7e12242d9847f0a360f9cb2b87292cce1ea4643879f2425599e7e7969102b601040ce565788fe3afc1f385b30bb618ac338868f2586595c7e7815b09e2067275fc51b0bb619c42d9862b02ee599cb55848903c63afcb378b269d7f078c28d85db0ce216cc31581772cce5aac244868f1d7e16645934ebfacce16cc2ed862b0ce21ca428d81772d5612243d48d7f190e37e43cf8dcf2ed61c44335850b12be3afca5f56678b66176c31586710d1e05dcb3e92c32caf1224afac1e3164d4f8622195f48f5f124c9c94489acae176c2d9862b08fe1224b5083b70f3e199c30981772ccd122623f85db0b66595c9f0862b0ce21a3c3d78b030b42122469447af88fe176c2d996570f3e4f8431586710d1e2c0c2d0966f1b2e1ebc63956578f42176c2d9862b0ce21a3cb2b966d0b421664b39566da7c2595c30996caacaf1e841e796fd0b66176c33893e10c2618ac347966d0f5e595c636966f15f159b658785992cd95bf62ed867127c2199c2d892c32cbe2c7c2858af92e9a5daa9f0d3e103c623b623f88ed1a514f860f185db0b66199c309862b08fe05dc3cf93e1076e599e0d0814b0b8a58f69b1896527eb4f546ae53e188fe16cc2ed867103c61e7c0bb86670c2616c4315868f1aba1fb49ea840f12be23fca5f814b0a1606841f08c731b4a1ebc2ca8d968bb7176c0f19288a727184c33385c0a64305d4b7e501f9f8a3c6c087901ea51311fc6d745db8bb62caa255c6e30955021e316815b0946021c8e1cfcf09165dba6fbc8b927e9176ebb685db03451f9e3dc93928bb716cc28d87e70296056c0ac91c30c5a025cbb9879f079e176c33386130b8a4d8c4b2976b1b09176e33f8d7d1bee19ac3f681ab2ed6142c4af89651216245c2ed963ca387146c2d987e702b2056c25696e70f521e7c0a58e030cce17149b189652eea470a3f3c5b308fe146c3f3862d012e52949e393e126424a243cf87a902e242341a491f906ba0d8492690fd083609dc108820f0966132a3f3c47f0b66146c93896e70fce3614b2b8dd28fcf) (ReplayFast.packedGroup 6 0x8ea436c6e30dc2247a348c18f10e6138231dc63b091219a43108d5d0fda103cbae463b80fa18ec348862310d921c6371875a8c7712240f0863a8cff1c6c106463b88fe367a264c593259d039621c8cfe80fb21c4264925110e201f426480e526ba1ea433f879f1c0619a431d814b2c4e153a31dd35d0f52523c31d467f8f3e0f8c33f859d0c771ca493a8dd30e223222264c48900fa4a246f540e580fa12246d7407d90e201f492880e482a71ab43ad40e58f3e054c03e887126ba1ea433286190c76288c1f884c90d1a50e448d814b26ce54bc07293d513da1aac0fe82010d721d6c87b44c987e219dc2ba8a350296056426494991ad615f46bd4a238f3e199430c83b707be19fc2ba868d0bb6246c3dc936727aa348231dc79f02a601f4438935d0cca18645118c5d0d1a246448d891d11e24d9c48b93d51ace12e46348095027604d42c980cd1af21214acf84070c7531761f88575146a0564a4c8dcf0afa37e251ac677282a0674072865901121aacb0c4a238f3e4d743d486650c320edc1ef8c610aea19fe33f8a21832a04ea33fc3e307be19dca0a8659036215041a4908d23f2218c1b090fc8993153c47d85b10cca1fb4a5f850923ad03969bc941480fb054c438848900fa18b404b93c701ca068c26494a52796052c0ac86072d9250e2264c62d0f3e199430c83b707be13243dc8d1b0fda103c9ea88ff12ce25940a58903122e52a40cf44c98c5a199430c95191d8a176c0a584910aea4f7a072c0e507be068c69c40e5812e18b43cf86650c3252949e581590c0e05dcb4185750d1a246c48e9367122e4f54a098d1c80fb054c332861910e228d42de87a900fa1324072879f0cca18646b987ed081e4f5447f89650296245ca4784b9190503963cf8d6301ca1fb420793d528aa23fc4b28dc1029622cc225952f291e4d4c65c8c79067a081c1e8837a89931e7c33283b707be0f8c072867f1a3613247e4467f8f3e51bc9ea92e918b913262d886650c3219fc68d8c670f7205b438884c881cb358ca378d2e80fb1e7c3328619254e01f45118a211ade3194a97814b02aa50e42ba857902763594072813898cb1e7c65596cd12ce240c2a7814b033a523c0448c6525f25b926b7c3b707be35bc68c407d8b621e7c332861900f935be3cf87b928de504caa4894f02964d9ca9796cd195528d60a98871257e28d4b338de4946b1e7c33283df146a34e669c946f1add318634685db12361ee49b393d51a3928d61f183df076e19d47e796bd0c4e5614b6796912d564c4c37393330cb611e400580890c121c9c11d813b103a24a42ba8c610bb51f764b889170fb9054e438932b02a6052c3328489146a58f42a74a35a6ba21b62448da882a721c4995935d0f5219dc28d879f0cca18640868489282a53e40de8659036606c420d82a1211a401401980cb10c221b40a9939312ce28d29c9c0a712061a342e0857529c528d633293f482a71e7c8468185146a28cc6ac8153278a51bca2a8343033a52846938dad23f20e3c40e535d8cee3f3cb5e964512961294a7d532b8912068c6cf40e581ca4f1225cc3d109714ba638883d12bcd01f69ea807d12be259c48d94bf12061a3428e9392a2bb1cfc94c4fc98f72176a5b3d44326ba153a458c1a3175d21c643888b1177d26a633488fe916321c49f692bf175e22c43cf86650c322e2c3f693d512ce029c481868d0aea04ec09c80571352052c2a78bb8935354bc402941525d226a44fac6770cb2507495548b1a7da21c495f8baf1f9219dc3328619171651bc9ea945512ce029c346857513ea10640e186590a8a042c45849f5827204ec0ab815f100a27d42e8849d16ce4cc42a186ab0eb527d64d8805702ae057cb71802728b6039405a84a5262e27d4ac58bb496cf167424e892b0106516c01349f597562dcc5ad8b67089627d27e4d52f100a5054458c6650c322e2c4d893d5116254b44b34ef58cb2070a458d4ab0276015c09c487190e2078431088b112bb103c6c248b19c063614334814f2e2921c60f093ed257e37aca958d8528de353431083d3297a38443e48685081e29ac536815702be052c33a85b50f3e21c420c969d1b02121447683dd1ba63224394871100ea48fc79b85cb12b921c631083d31b0a52f4708946f1a9a103c3cf8cdf1dea01a4b81887111624d9c1bf863505760b1c1038fb307ba322277accdf0f92112c5358d8514da0f4c49581351f923bd41ee932b004e038c6868439050e4572aa6c74b2c5e0ad416091429deb374c66f8c890e524be4388820700ea3bd2a95d3ed03c20f4c31094f91b0a51bca5e8d4d285a3842a5ec43d2a7152ae33b86592556129c2a0549d8bf2197a9f6d3ed292f12245cc53fb8cd25d729f6c48903c236ba980c49d0a814afe24481a2a3af50ec8eb8575257d47ae143843923d623ea974c677037a505420386590a821ffc2489654a57b525c2a052718b3e1d8a929c79d26fd470e98387529bc71aa40134dbd8f92115440e4ceb885a33aa486c90d11992a9e28985930a8929563a88ca48c7718ec3ff47e3829654623a6c5772939197e11487c908aa0eca2a7c6692a9912e638887de89131f8c8e183cf091207243cf841303c6079c2a7874d14aa598c4b886130c3a197c48b87df0e1a12e45538b15161a2eb624e8fce8973187430984b92dce49446f144b9ac8a)) (q (ReplayFast.packedGroup 6 0x1a8c0a957998f422c9abcbc79f0f4636aa276c4ed00ba1312bcac7a314d13b8677081211eb55e4e3cf87a31c1133b66788bed086a33b2bc8d78f2572116abc7c17702e6116a969cb270f424b4a2b0c1d10ac15e36b3f951710355e2e9fc854e8fbb1ed43ee8a5eaf135e243ec87d5247d5e2692687d724815e1e342844b0f92182c329881c89c7124c271571b80fe025c0c994c0abf709c4afd4065ae360e7403257518da20b1cadb476b85d61daab5cc5f727cd4a8e30b858314724a8ca7f5679867e59e49f455ab8fda1044b5c552192de25c44bb88c9117a23541ff9521070d155e3b3850b0aae5682a90c2df08ed52de3dc8f22a9471fb419f840f296d476e0bf92868bab258c2ea50e382fe0752865c57929fe528c48c507b860e1bfc1b5506f8dba12c234bc62b0d2d1d76150875c9e2717e41ce80629b735d446dc4291815a1ccc14840639e2608ec031860a96d72dac51b883314e1343e8378d0f106633ea837c83519f9412637b82412b55410e41b9520891320cc2444375802a00340504373859a58221afc3eb06bb06540de435b86ba0dcc83d837506b641ba1aec35f06ba438c1b290ca86bb0d741bb90d086bf40fc821835f209141ee1b9906906c641ea1b9c37906e60d848ed578598922094625578390622caa04ec015001a0272155d0a705560b241598f7889ef13dc39456078062581c03c545b912a227c9a4c225000a0a3a0a0c4590ef203fc9a44083827604e40e181bd011a020c0a044ff8b3a128c835849d28b6055c27f96a4af0310649bb437d889a0df2b8ac6692e295dfe07a862d0cee5df69b49358aef7052c9b25779884a203abbbc1b503a556b62cc95ac81cf05d407381d2ace3189c043894b2ce15dd60ad9436aee711e41f45771871e0d22bb7d76f06da0d848ea576fa0ee0d548384245848a095c88a56218ffa16b2ab1d56315ed5676ace8b3d2c422e5abb6d76d2ede412c1ae90d2aedf0dcc1ad9070aedb439483e836123b95d7679f84d9246112f625e8502aeaf2b5c1978cfc9b7336e4707882f1c255d464198db7105636ba6dccdb91b615d36ba28c88ae8f0d249918145033d5d164188c8cae67103ca714c51904e3142515c8312e6528565158a1514e251bc4e955cbab9601eab03d60703e9548630c9520ae7302d414f57338f3e1c3ab95c8311a99216e36484d900f6216c24b571f8042007c00a8d80ae0b259c0539474ae0305cc9c84de383fa378c3fc56fd807e086ab54c0b5052d0576313815d2d515b9e3c7834aadcb06ac0b68435039d5b7633a85b50d0e06bc9609377144e5054b52841901c21454952967f0cb9043e026802b021e01e2b66d6cd05b65c9c16956cd808620ec3fc82d90d4a3e0605a830b053d0b0e1618f80aa8f0a64aa3829cabc30924af056cb8e8e0a72b64c1e515cd4f2634381af27915aae0ac81bcad470f7c9e85359a84a4a4423c93588bd34dc447887670bd2202ab4dc2cb2ca60d3c00e969aad430964adb558380a20ba411250e180b609ac05150d7a16a435c1269094a08341041b290da858b06bc0eb42c3858a0b0c15b971e85870b147df82c32b050b1616282c705763ed27c0d0e11f023dec16495829f030afc7c050e1a1823e2c15e90e0ad271c1ca60568388ca0f3c942567f8e8e0a62a51c67b0cc6528ab3ed08d243a0db487e56738b6a16e43d6566d88ca20b403e566b8f92208ab34c7c9053e1d1c40d55ad81de56b432286492ccb15b4b31c60703a5595e1ef93caacab1b6c9998726abeb0e5cafa5653801e0034165829d0d6a0d3ab1ec02b0d8a14acb13c4d9092d586616696daabeb0c441348234abcf0d241a580170d5e08f2acfc10d2b0f4de46d747498e920a6a791c6191e4554ee1df953aaae71e84a9d43af83020ebaa2ac0fd28a9550641388351b350c0e067830298c355041f44c0398c2300aaa9c60f2ae54afe30792beaa931864b734f498e925c021a8c3a1060a3d241a8829e899b187c2664d81838e3602a9dc6132aa54ece33e93b289c7184427154d18f925342438c8710a8151fea3f8820aa5b08a4b7f552b891a5caaa7dc5811c0153a616c883b05a53e061608f80a9c7199430788fea97b00940098160a9571b7c29e540b8b9e502aa54c7eb10015296a2d96a49b73209c6dc5499904e2f1aa4bc3c71289515628996a29a3b34746cb541d8b2604daa05d33d0a8d4b3e30c92ce8bd315e42f44b7187a60efc5b853f5a41a136490a53ed8bf20ed268bc4391a2d4f662229442a79f19949ea53c98b6e53a29e3c66510014de69bc8d96a73f151c2a185130b554de62c48b02a6bb19949a7532b8a2615ba974c7a128254b3e33093cea57f19842e05289879e4e7a8ebc68327b143de83592f10ba13f2607b953a9db7144c2c794ae860710e41814df78f92112c4104303864a0a1c1814d7b96de04d26bcd3c90b8935be32c81be834f069c0e74d3982b60672692c22904f934762be8da49a374be4431815f0bb133fe2ba81388c7b011431e4ceb885233aa63cd335044131a646888948bab174ca1e85d49287010c97c49239246250a633c20303fe0ed2467c7b91bee233a632c6130f423b6a630c4311a492e7e23f8b9e98bb1ed4a05880c946b092c71c4a2380865b1a31dc397103901f6511807d0c76525a03ed5a300f9288e2448d9f00fa1a2423f487380be) (q (ReplayFast.packedGroup 6 0x2f84673882519c92f865f08ca29993241c47d87ae97c3339466489b717c62f84241844b0ab251bc65854618cde4eb2a26d4632aed15a62b49692a8971d9c2ae541b91724a4a9adc0ab26914b8e0f68b62a31b00c4b1351238f46053c10683bd2319442e891825922154a8e2ce85449e97443480c82f5228937a618995ec9bc30e5caf64dc1836232be01e8160895b0114256417d889a05f25f0cbe1199108d611b95eb046a1ac400585068e4f1abc3934be1995e2f84671d4c907d532be6578ce499c307745654caf99c232dc1ef8caf16c2209467389b717c6338ca2b950917c2314c1db8cd9198201d40a7820d26b65c0a671c1dd159132be6708cb7195e338c66f4d1b842e346a671c7c90896207432d93db07be20c4ab34be197c20f74651cce1196d2f8665194c917c133864198ce499472f84a848c6097c3337c4188835196e0f8c5b183dd00a627fc4fe8ca317c132be6578831104a338a657d4e719c1328ea8081eb15952f865f0956719c12f864188ca317c251bc6574cc999ca20c466f4cbf8ce21a5265cccb90afa332265cccbf0af232e26aad50900a5354e313891e9a9b094c37a84d90d9e5724490403980723d2a113c04f0dea094c1134d438ce6350a584d4c90b592976b90974894b70104a634761a6621d82478c527161118ce2448c390c6637bc70f814b1aa518ce6aa8d4d1bd2122461c817325720334334883314ba296c0f78b1b290203bc6e08de12b1612d42be8919123623c49b386329c3f06bc70f4d55891230e40d78bb303da37bc338941b1aa735346f4879d1066153c9b18965295a35da6a6cd4d2a1237ba6a6c489187206bc0f6958517653526a6681f49a8f51840df4d43808e531269ed3db0cb651a269bc0ed283134a65db860a8aff025409a455b896a15fc2ad4cef8ece5132652c67502b6189c9ac4bff88161fb43dc83c512921e64b5e92d297f71e743da953696f71de4573cbfb28fd286633785910a81285e3bc881e91ff0b0479c467f8cd2184447f45599a4219fc694840b0fda285c50c8ca5254635343388d530f3e12241e78bff035e53245bd81e90c422b9c96195ad1a6e350c25a92e31aaa4fec6a38763280649c42ba8d491a7a1164285976b19de257c4b488f111aa1d342ac82f1083a11da9ffd5090f524872971c3cf084a54e2951cca50cfe34a450b8a190cca079c0f681ef17fe2dec57381af29025f2cac28d371a7a351c30b948a994b19fc69488331aa519fead18b7b0bd22ffc33f81e11a9919fe33f8ae70ce24b0c69b8d530bd22ffca848d211a8e17bc59c85b10cd21e7469e8d430f5e142ca5f88fa94ab3b6c18b92a08cff17a45ff95a303ba2dea30dd50918c2120a2f4d6c91a9a17a44188d528bd3568c5bd96c91a9a4ffc52a85e9058a568c5bd96c91a9a186c0d7951b01de4b8c69e8d431a8e198c2bc868d0cfe246a52ac5e92d9235340d795a316f6285c50c84071a421fb40f58ae71a92500c6a3814f29c517a6ad18b7b2d9235349ff84511aaa5b246a68827035e5b246a6844d08a23554b9585e925c6351c69e8d210fde33bc20e85571a864ddc0de864502964e2ca258d368aaf198c2bc85568bd334f469087ef19de1064b1b8ca5104e295451c92a3050e46144af8d372d524bcc2f4945d1a855cae2288d551a421fbcb648d4d035e285c50c972b15ce5b74a8d94151a8e101c0a5882729c55caeb648d4d2b4607ac5bd56c99432285c69095a316f6354c31089b726aa3554b5a88252a7250fc20e843b0cd233bc0be8d46ab475f34344972b1a7a1194ad18bff02e64e446aa88270346354aad1d5a32d915caeb958bff2b462b9c33b93ad03ca3532b95c17327224ebc6aa8d4d104e5cacbc0c6772f015caea12844d19de34840b992b92b462b9c65296a9064a0a1c8a755a3ab46285c50c8d3d2e562ffca40817327224ebca468d211a6e35546a6952f104e4a8c6525421a8420692b95d72b2f9b53246a655a3942e2864be595a317fd5f2e33b81af291a06faad1d5a31a9a5cae6a986190d12285c50c81e503ce07845738b7b0cca5cac0d18d3d0cee252c6908d472f2616c4a70895f12ce52fc2849392af93252c0439690af8f10ec3b387ef10255f1633b8ef50a8d5f0e10181ff07555f064158c88ac4f1b24b1353498242030296cc6f70e6a0bdc9a44939a5b6152496c869d1271571e11295c70e295efe925916f05ee44c29dec6690f3a4ef2bdecb35104e2cb2954c09b25515eeea49830b27455ee602f8307046951ce4188db482eb05d4a3954798f420f4ca3c57b7a5e61cfc994829c9a4716a42e885aa885310a42118d22ae230d548f9544f8e6602b40649315051d504e21a94a2a5934b2403946398cf61ee40b69413129a23c448386392e214eee0a589a88953344c1958b3088071fb43cf8413079e0cfc3dc84030c6e4eaca1f895f0bc6513a201c7b908064eec25488caaf6b275c2448a76af6733942448be2af63304419f8bfeaf5f05640df57ada78a35eabd5cb312f2b12245554de788b25092675c7a31bcd310e3cf9794816f02dc0824bf58f3e1e8c6214be999d65eac5fa842117d15eae20f842717d55ea697f80c8af4f045c0888ed4af4b1364adf4a478d0a291abd1cdab09263662bd0c17512b55e7ea238df099d7108c675579d8a5656fa850c2b521415e6eb8b8de482a7) (ReplayFast.packedGroup 6 0x545c35286b5001a00741a68a43262e2842521ca4314960aec1638f951f820bfc7ad4a4b949644448e382ff2039292e15c8f9b05d63ff2521cbe12edd28465088a4b14862f8484f82eb21f5292e84890c305fe4022521c2c11eee0bac7c64a11a182426c174900e93c7090408e8331114e221c44889d79de61a64ac149cb90ce21724d6cc790661264e18795cc93170ccc99a822293131a9ca04495388b21de407f8ae6919f19cca0548118c2616c433d84b519911f9623f8a56804b0094517453f8ece10bc40843f187e2272a23dc66908264daa1f8c1ed132902c60f089da804b29dc012847b22da11ec05887e4804b11ec3f280b109163f3c3f2802507e20f7c1db847b0392285446788310a7d233ea5b8a108a7f233c2ac402589163f3c23d87e514c2009405896350a7e264a012d4c9004a072450a81e51321009635d802507be112c1a793528a7f1ed43f781ab0916123c4c58b270c32198441585b12d66432c52f8575131225bc33b853f26ce1e744a949ab83d6274a387c5790f3a1c3a475c2772e5911ee4eb87e5273a23ac4d689ab08a22e344f1805308f61aec35487a5004a0d340098419262e52f478a49e38fca26ac228939d07d6120a4dad7c1191d26ae3f286a90d0e26b435d81af0b6e4ec45c687a50cee26aa4d6c7e50bf24e440d786870b6e26b433a93b0935b59340d794e71357009400981610d524e7435b952f0eb259446308c432d6a485a475c0250d761f949ce834d0d0e122c00986a91f9e50940b988eb08a20fc4b9f805308f206643fc87ab06b51f9651d8a4b0fca26d44d5810d03d2278c4e989ad2a7218b4b2249e3a83e292a4d5ca4b0fca26aa4dac1e3135726444f18a6c8fcb292c51d89b50fca25e431696452bd925e60f689788fcb26d453b8619147620dc5258a612a761f944d596df14b126ae52195a31355290e48d9367106e198492947e5aa76186441b848b1f9e025c52196390e1a0f3c529891d122e1f7c3f287a10f722842529d4ff28ea294a4daca3b149607b4b49963b13695a4ea9c95ec92f307bc4bc5537aa6e26b2b22c02100361a1c0b9942525725914b9f5631ac62494ab42c62527e5591622c8104ac7718b4b379684a79705cc9e55631875a4efab15c62d148d292eb158a3b14c2292c53b8a6d0afa20dc3f686652b12246c9b393aaac5728ecbda94c924ba19c49e48013004a0584a7c562783da26f24d5c1ed135557b60f381ef12f557268b791b30552491aad6c6732c89419e8338984ab4718945c6536fa6de55ecb2552a783d628da833c1eb134117a69ce85e8a083183c9534f159e2a419c1ac8363208154ee245848f0cee58eaa73c6870b6e54ea670d28719c24ae2085c10b2c9d42a6227847c855758ac1554fa79f4e42e485482a71f0523ae0b988eaa66f06e499b48eb8042006ca73424f84c2093c88a452f8cd616c42498611297e23ac47d852f0fee1702a9dc67727614dae3d1936a916f22dc4b4553982fe008400d9611020a4ae2a9bc1e9131552ee0b494bb27d1436e30a841327f53c568338f1506ae0d8486d550184f25bf2a73d425257211340824a438aea58c452151478ca619343054fa79f4e0ae415691469f4f3edc1518fa6a99b1cfcae054c59666313c0688e008edf34442108d888edb1db434e876e8847108c6c654979fbe1f647fc53dda67e4e1a01cc6c709b200e29bec52b1fd94ba6095833aa33f09d4b634d158e66550a67bc75f0e721d6c35186e327121dfa64ccc990cca11242268451083a156467b8d15104e4df4a448b6912de32949b394e11a114486332970529c1326664c844d1a193e8e30992e88a6319ec285890b0a61326622684511a2a113464c88251a253266224855919324fa464c8fa30f7b19a43de4fa3aa1211346844c99889a33da64bc11d1dc5324e7d98f7f05463e8a5fdc4ad037d1ef69af94e087eb2094a9c43c7904a2fea1c6c7bd0ff108d60d7951a80c72f84a62823500c61074228844d19322d549be8c9280c708d41c08c970d0e03b4ad28a8b071a19540db85f90c12018c3568705053a0c7a1c6c0ed2b4a0c6419081b727b908d61e394c518a60e0416e821f071a08d41dd83f507d644821fac43319610e3662994c5083a11441fa83bb07190fd65f08b59196a05a4a4b88bd12e252221c6c451083a314c10f94c517c20fd45b28169233e33a41c6862111722534a3d43f5883a314c10f8be127d225c445e833f070d0f1ea6689e718a653144cb83c7040207fc1018be107ea27b2a66c20103fe03b4226831887eb087c2199125223a441c89983f508f244c2a62c9fb18a605cc5458c97043e2f841c094c5299a4fac991911d2ab65202a66cbe10e524f9489d54c582e62a2c1c095eb290552b621b937d8f7e4df23a6c97311ea1d328cfc7bf0f7233a2121c243233d522e672847f19954df69f48971117a05a419f937ca8ff1e843dc953aa8d3053c9aac7a1099914c6475853099cf05cc0ea81d319c303b422e4ca3a992328c6604a4d88b229323f3c6130f3a1f9a651cca3196e2d84a2b81e91591328e6608ca3136e4a745f0939d19c2333464f8b5d199e05a44608cac99c3328c9ce89b717c219ac2ac8ce526aa2d841e48621287e32c2651cbe3253a328c670945703ba2b12670d29d19461a245f0945708fe3382651c68917c22d7423f8b6297c3)))) (q (q (ReplayFast.packedGroup 6 0x1b142d78e6d09b258f429588dd127a24ccad487168b5f059c72286510b6a16ec32194852622011c2a281610b3a38fc547814f164d00e673881671c8a385c2fd85f10e8639b428184d90b5e502cb928e77007238fa2d7ce6d1c4e399432886431ce6151c16096028073385c0b38e45034a39a43a18e6d09b2399413285b50b7e00e463d8cbd11b2014c13492db1b2639641918920834b059c72283b7034a38fcae183571ccd163613b821a834b16d42dd85ff0be2010c0d281608b171bd4ac14167ac1a39a40b3964d2c69059e7328e17005e58ec150960d1cd2095cad188831116221496d8915114a162c737812f02ce39d42ae83351cb20b741778e6b22da39c436584db2bb1059e70b858b1cde04bc01782572b462214452888b122a222447c88592c760a8470a85af0b1a39c426d8167067607b403d458d9c2e162c737812f005e095cad1888910b216d437c86f10b6e07fc0088e59009e01e426384d520de39b22c5ce17005e095cad18885114a222442c888325b61a7c263965b1ce2162c71b804d023201dc404858d1cb120260c2963b0542583473482e904420cc41c088ac8b17385c34f858b098e00bc12b95a311124c14b22963b054215942d585a3021a146c0658e268b17385c34f965b1ce239d42c58119101238da34fce17005e095cad1888910b258ecb068e69040a58bc71b8e2705ae048c03c804f1cb25a4c34f8e70901339c42ba8e17005e095cad18885114a220c96d96452c760a84b068e690ca616d473a855d1cb209c437f805f2bf608e4643839705ba5d946448c8f191a198473583331012410ab49d63b0542081471382d729aa1ec473a565bac760814b2d82d6946b01e4379c00501811bc6b1d820505ad1636b068e6904e21ca22c5c02f04ae568c44288a511064b6cb1d82a12c1a39a42ae8e5904e21bfc19a82dd05e20dac71b455d85d628d20b3c12f04ae00bc36584db2c5e1c5c38c858b00f201ec2c686ef0de61bc4310850b02ce2384479855cacb716d426384d91cda14e425547ab8dce1eaaad1d63b0542568c779564d8b6a16ecb24c195195d591632185f127cd58ee2da963b0f5239dab1dce652c760ae4713563b8b6a535e3d1879f19b516de2dc85b70db2535ab1cc2d318a558d632a8643037d58be026811900f158362dc836d06aa38fcb908e66abdb1b6cb3955cd8caa190c0e155c38b7216ec1a755a38d861b54b398e76aa9b17c4b78553b90be030aa9cc55329ff575c449886b01b9539e85682b31ee153861528fe685670a84154853d1ecd0ac615894e11f3e0acc7da54e185920ad48a242b19f7e452c15891aca2c35534b1782a722c1532eaa691a0a15b532c15c82c1054e42b2a65cf791f160a8c7d54f7985520aec7bc4e4f85720b0472754b7a626288c48f53b186de5c426d1d3b11b4551ee496892f25b6217ca1580010191502e3709672a81316246df53ef8b6a596a9f0d13f24ea094c7ab53b58c224ed29e7c8291c25496e9e78ff324b614a493145678d0617ec2b3865ca79f4f3c935852720014f3e292852b1fed4ec63198df4a75720a459a53a188b65d8423053938b0a37aa98ec73505ee02b471c931d051d4dae015812500f146e61d083112bcd450e595832b1a1942968dc8fb89927324c8a190b5054e42928a1c2b9055a450a3d7c79d0f5d4d7664c9424a6a7136424c4f138c123c4a676cbe919d9100e419840290b700c442d496b904a25aa762c6691d893a5601d8e949c7b00ac71e53358596294a944c7c92f1949f641893cea4270efca5b51c785725a8227fd53b09fd4106331904089371b5c24d4f8985523e2246dc2cd11b537861898de0a37b1ce49c3519f871e0d2a870c03f21c145b6138960ca2bb1e2c93e510f861a1e0a780cf010049442e01f919ea1e30b3c8ae474981761d2286bd3ef0049432e183836b0d5a5702861c60f27251a4630f8690a17f1d14baa4d798c2635e24b5c66b12d53b163098ec4a1371884a3d509990664a2284ac8332755170e33385c2a08f209c9ae501d8cd253827fec65924253fd621893e0893700ec24d480b90163f069d0855a896719dc33a84b29d2b1b5c74a81f49f770c54ae14f8d8da23bca7c4c2e3015e57ba0a3c14725dd3dce1b0836521f93db6a6591ce9487169cb2485aa9423093487a8f891eda43c2123d0d905823dfa121c2470486435c1248251217d091e123910b04aa09748874247a12a42441319098848709041238242928f1a1c32e85ff03a91126a4894370832251c224823f14a63dcc78a8a110e7e4cba508c9470906326422696a92a2e290c5084f7388f24e74a128c609ecb412c81e8f65208e3db61608be09ed715e458f40218402003401080b50a0d251e1008947052e0a7422686b514c34e8c1a74947802a003400e8021128e0d22529c21525f21a94006829c889310642248a5314c25aa410080ff004a05f4029848299d71e7c6754f5b9eda3dcc1ac8f6a99931b44add4c79a32a43041b0906094c311245308483273a338a530c41914a602d414e873f0d6a1a9422496a901fe5b2c07692f318a64e8c343939d035e4a1c1a685ff042a197433b85a91572298409881291ef63da41b08fb094c3295c09390bd058e46f252bcfbb1f0e0aec7fa4a5388920b12525cff724d60b1c877444988323264226844908f25b8414c96a9052e) (q (ReplayFast.packedGroup 6 0x5b2664996b12a755b16af58e8502695ac61aa83591d25162e12682e910ee162a78cc04f0dea3c6273ac6c70fa639d2b53d16b05e2405a05ec6450c9202f277fceff0671547e783916b29c3157488153b59dae3fa42ae8f98854b0a948b782bd1f5d0a9615382a51fd944ce9da913305c2441a9dac2df05ce45d28cdc86b11513f76b588fdd2eb646ca7eed51f054a431a2b5c48d091e15ac01242c9a3360b247d982bf1fb90b2616482bd2341466e8cd8fd705824802796cf2d17fa303c21b8c4aa2b309d42424cd18cce4ed265cccb919a2331c2c18cba9f0b21dc42742b7a2b23e1415b82bd1f2145667f690e5057246ca5f7d1592d8a2fbc21d8c4a85630ac4b5396c9054e5382b64d6a722d20af47d556a7857e0b041548fa4a8030ba488147cb8d5e1f2cb5352bba5f200fc09a5163807e5b6a864d18b21920aec8e85159ad8a303a283d4930a0d45460bb92bb04525cdc1d98143280142b697c89432b3933b68568ceca0b30a5cb5480b903a53bc67788cb4a0ab0b048a05053a0a641548b1836522a1414e829905906ae4562829c37106b2414ab59c3591f593d9e82882c11ecd3eb68a68fad0582460ab07c2a91ffd4186b0782a7056a4182b07cf6905523dc2acac53d0d4e5c8298cc299052e1a9498c54cbadb645868b094caaae3513448f50a185460ae47d74f8fa18e453c1568fc499db33b474ece9d058e428274ecf7b055e3e7a749cf8f054e42ba63dc0ad18f65d4273fd5951cfe3892740d76f2ae2412a73fce7f05763a4c1aa8e9c9cff3a041aa8e7eab2b583caca8e519ca20b04724559586aa0b1c7494ef197c22f9c654833f1de142d685a959520be0d848c5559586da0d5482e50b5a16a565481e4fb79f063eda725c3591c955a867c890c7054e42c286cc2c121b159f6b3e9693ad260dbc1b8904aad2741dc1bc90dcacb71a9435394270539595e136930c9def00fc97c4edd86960d2435a801d0539170e28585c29da33b7415d82c11da13b7677b82b91db93e0e7f782bb1f05591687c82bb057240021d5c5950efd08de1d58705046d208e3f8878b10451c1e3838e8a9027507c2d341b78ce61a1c0db8515102619743aa96d8936b26d46464e1b8d5e386a1d7c47f191908de11b82390f920ebab1ec0432e421a9c3fc559d81120672a5ac657102e15ca409c6732969069e2b5856d0eca03340d38812a80706bca01408587c602140ce542382e659c29f8c173033d345e64c942299db42b4860914b055a3efa62fc6690fd620a41ec8be98f6a1e749f893be885310a4600841f18252df61aa835921f92d3eace8c5f169e07ac0ee8c1c969f56740f48c5e87af4a64b7c43d597d233b41ea8433087e30121eacd1717ed0f065a783d707aa0f045be553baa7658f48cb8355218958f61b78359216558ee7d883591f8554ee8d190b506c6462a1e5c3cb064e11daa4ac78f233d4c260bf8453292938e6b2592e12611317eace8c5f03da077c5544c5f9602078454f4b53861e015c2b2813316a5316e3678037092d2d4e05a8104969f316c5a783d716a5316e62f8c5b079231d262fc3c307ae317a428c07710a238e2429d53b10a52236015888cac6b19cc8eb540f8ce6503ab06ca23037922fe012877f117e1deab01c26d1f7557ee37282d10a7957b6154811905c63e2498dd31b0669429e6268bc503c2383a16ac2d5214e2f82af0d21316c53afeb258ebf0942169aaedc7f10fe64e0468555c7a45247741fb916eab4706544945571a1ba0d5c869552d9c1e1564a378c46a81b5aecb8e40e782e6039ca0652c588964b129e2c3dd29b14c3e1ee952c8cbf0f7432f49c1881e270283ac3d3029e1e8483a46dd8dba1b6c48f52c587be120a837c00f0141410e0bb96569cef0b4cabf8be09ceb014437a82e92b8d39ce9e2819e9ce3189c9d4421b8086086a17ac2f505f644b2737d10d05fe46ba6c1c6e51b0521c6438875e9cdb3c4412991aa83b705fc07681da9cd71644a07490d86165aa2202c90d080939a609180ca9ccf36dc4128db4909f0bac4274e6589e2516272cc1131c8b0bc419a4e3f843a0cd271bd305024e032a713c72f0a561d4a70bc3091d153856126858a9bc309a46f04d93849a26cc2c54cbd861a0b2ca8b4c8185ce578263dd2c52bdd23e6362875291bf1bbc36382630fae1c52468c397062257aa456c26b1d15216e34e9542909f1bdc11148098e6a0694377889f11a21da2378c89d260a4d2234fd3150189190e0d285afabc622720d2c2e52bb5059e1728735051e2274982930e8073059c72280392a02059c7228039007e399432885b90b6a16ec3218e71034a39b471385af1cee1a7cb2682751c7e20ec2df8e730a8e14ac640824d06ca3964733839106991a7e0b38e450b5e39dc73495c306b2399a2d7c5b90b6a55c20d2c5b502ce3914988803909e25214ae686510c86151416887428073573473281671c8a19442dc85b50c86385c2d78185034a39c401c826505a2389c73981230d3e39b4a4293110a8a1674ab88b31164e1e8473b469f8a56216a0d2c1671c8a57340d28e691c2e1a7c73245af82ce3914ae681a51cd2385c73285af0d3f1b7caf682770b1a39dc98688632e5a00a471382a105a239b471f81231ce614ac42785b791be219406545af82ce3914ae68e171cca39c41328e27024600e415082d11ce6) (ReplayFast.packedGroup 6 0xebc623446393c610141d7846318ab11fc70749ef8ebe5f8492344639ae212042258d3b28de37b21d7d509283e23bc2fb89ef08c6491c512962518aa5cc437283ae98ab2894b988c54972716b491c49e393c62e4c62394572a125cbc9188c3519164df49234c8baa125bec5fa924c97272e4c4f1807d03be36ac3184b9393c62e4c6cc8c1c9727278c6cc8d9d08fe36c24f1c9e315ff2bfcbd581e9168d2bfe0ef81e32bb62a424f1cb4f2a12278ca0f972f1915278e3969509283e5cbc918847f2f451cb65c981dd15fd101620289e30e5a54246cc95f9189e31046268c5f168d57e603e81df1b57515ca84972f24622ea45d8849317753666a2b95092e5e3664918807d2bf13666a2b95092e5e48c46cc8da1092636aa870c4251539322eafc923098ff19aca544423991631fc2118db69917307c6278425182131fe218843d1ab91cb64f184052a121cb463f8c1f189e31346089661188131fe23f8db503be2f121d7d241014a1cac64583ae98ab5e7c92049e3880a278c4f7d1b3090a542402994570ce223bc34a84f724821cacbcf847f191a099412c824d1e7e4394870913093c71014231924723665424b98941f2e5e289405292411e7e1cacbcf975d04ca11fc63f472d975e30d40ee8b1688c75424b98941f2e5e1ca4918924126fa5e7a202d7e9080a55643af84812366043415084652a5e3fb423182dd13c655ac372864322de1d64b9680030e5a08fcad849e385ba3fb48d982a121ca0b4c01a830b060a40c44f1913088c7121424091b30ebe118c1ee83972a7e5b348989241206209341748c54880b5fa492384052fc1225e7a48896880b491c7578eb113de3fb42408285083a37ac6c28c472dee148c29681ab08095fb618592288c871d7c150956b0dca45bcac780ad0c86492abf5d31503495fa66d78bbf03be311abf0d7e119bd2e165d88b4114be2e12bf3c7511be54c9e3539326afcb1d1c3fa57e380425b42afcd5f918312fa63f58d5917d2357abf0c7511bd5249e150853d0586249cabf57df8b9a4cfabeec7eb27f55f6e125909ea1b30ae486c57d185425f421bfc20707a20dfaa26c6270e8651346a957d98ea22eba4b5c96b2faf4fe43d757d59f160d8c7e857d39b2e124c6cf44e589ca3caabe8c2c32afe21b497557cf8f463342be6c18507a64a1268fc43b0882347abe3c7eb0fda363a964d2c909715f063bd856506315eee16391caaf6b08bc1404f01a3320d848634acf804a03bc7804427884e2b3ab4cc735009e1bdc17b822518d21da240cd7b515c91236343848d091e0094b4c80ef0ae620640ec4387870e2532bdac40315ed28365068ad506560c9c55b43b387de3eec1d9578d896a2c7abbbc32b18ad5dbe309879d0b895d7e372958e909b0f1442687e0ac631ee41e29630acf31fb45fc93d4a5d30b0497456318cd258c2254c4a91b691dae37b876aabeb1fbcb3c51fb8ad647ea63dc6c51d690abe1578c7a878311941e04e9d9d3a3de61608f78a6a71b249a952538cd2494a1e3c613078d3c4e2ff8f1298b714ac62d41db88a6076a8e3c05f2be91b2e36591c6a60319cc9804a1184822842a90c4332a41430e33090c2ac6320ccb1847e78cd21f9a2b0c6830ac159e621b9678a54b0614baf476fa54a1dba929c83324a51d863708760aecb0804bdd461ba992186a9fdc61527f551e60a79478abb7122453d4ee782263b9a213c41f084e2b429b7c74326dd1d3622c88ba8a7f1d9c3a6853e9ce705cc9ba8e729177576c45d5761aa122c9a274c4e901415d6e1ab97428e834b543a057558f2e4e02ad0c7670e9a5682ba4c5b510da4d02ac0d58105a95cfe41a8dea894312842eb5545804a2dba506c32f06563152504ca0d1412009a720c7191c8201ea952c42f084a33d205bc0b70c15438e09a92a501162bd45db97769173114c871486b90d603622e2d5450b890e1e45c88c7070d573e3ab95ce98b348a4233920695772aec195832f18b12aee56c83271575140637185008127024c140450788b2254c9d180250a0d5cde16796e0ae370a948d9538da0324e348a24e6f9cde4062a60c01702e2530224ac4951089506e357971aa7031de40129380959f2b6c2108ace9283025c09b4387870e0b7c1ff48af867e250468388af0bc61784a0d572ba0ca4c8c8cc571d8afa2e9ab8dc6b50efd132607784c8ae2320d462354c3a98603ec013570581fe4a82b81d6f90f0249da50bc44f142d5bf67e28f63023e3fdab7cce0b1bf21d9c68456f18d7e16a27e0cb2703ca30320d3c1ab0fde10f40d340d3af8e1d9c0698fc093bb025c4ee437786d20ddca6d54b7887a06ac3f794b6acc707945934403883e100aa5bc40f2cf1518e0f48b26a6070c441b54b7785b60b4c4368b769c732ca40e14cef88fe313a2b4c39f073a15a236ec66d0c4652e436e8e38888b111406b8cee8bf7518ca5b96c72605159e311970b10da38e205bc0610bf619742b380b69a93352424d5639aafe58e2645cf3f21ca097c9204c75991a322c63a505fa0be468c1b2918a98ef1964b314c7598ea31c44158c76991720dc4168c8aadbf473c87e82571ead544e0cd971aa763544c7be82bb2761544e1aa83592a512df65be91d521a60dbc8fc50cf86f2465a7becf7d21660b0486747278d4e1c9aa47c3e3291d2df65be90dd06c64872a87d5132a1d))) (q (ReplayFast.packedGroup 6 0xdcc0fe80470dd6521425991b302460b041fc90310a4e48e4277924104ca1b1478c913100be4c2cb5280b505b21d0a293cf3f1fda036c0469231248e0dcc8d982c107f240c409186eb008e12cca4281fd0056122c26385290196218442a87f90e8608fc16c936b016a012cb52930a8a430a843a143f9811a48c437580471fda00ac06d84c726b6218442a810f047e1fe21b9cf3f0056131c87282c72366048c12b8cc90517222498288591469023606d8fed0c861b5c01f91b311ba491c75980db0c86131c36b8fed23662374923837309f649043648575006e121c04686892ad645bc0fc80ad252e198c14590310266352c92582e50e6a1bbc0d28809113624c497e92e52bb21c4c24c87bb04c61e6c2ed428b8d9202b494b85210cc600dc7578eb11e8a0b8c430885d11224bf42a48e1509320a3c0d2828b226251d439b924b04d61c1474589190626242c1fc922886e746cc7f692391dea149c095803726fa032c34d86c910ba49042a4837306d645ba46ec4c713961b3c62d82c10b6e23749be9297022624f491c80ad2062438c8b746d78c863fb401b80db098e023434490e50dae46cc15b937d247213ec92086cb04b222244459305122a3d14aec9031249604cc6a5537d806e04ac29394d301954a5e01b97a9092d438e27d8b53248231ec9254ef5aad65c6a4f7c26512622154aec80792c5e492c027903129aa44c2321cfed01b646cc2638f3f13de048c2db9247006e190a1b5c0ad2a860a3c89882dd05c61bfc136836b206116de01b82c10a5616dc62d49ef9fda46cc091803721ca0adc12b81f52c0e222400295e28c2f010c0de40db9fda46cc06d861724624c4ca2c80412ade439415b9691248200d43658889260a3d144f79031247204cca334eb385425b6a5b7c133014129368b780ad034923c647890e48c2f185c7f6803701b646cc0468689149a55ac8b782a516de48e42d6810d0c852dbe0568037025627bc63e885d2482152425581a5249529367f680372366023434490e5056e23c444493051e8a40c44f7958d247127be09589ef019523c60fa86cb047e090492091310db24e6a30bc8f124723fb4923852b0d9e46cc160803701b6023434485ad021a04cc0659031037a2184055814b25fa56fc49a86170cc251d448d871b286512ae37c84aa91e33fb4923852b0d9e46cc160803701b604ac67d80cb2496218497e8c5b09a6490437c8ccb05b612ae13c93f681b7036c91884ab1e7e46cc06d92312626439412b82b7091623c47f6802b0246491c16d8cc911124c147a280c1206202a4056916f037a5cbc100804502ae2dbc14b40db9fda46cc79f8a4d01b6491c91c802b0246023434485a30a963accab5916f054a02b4060885d0a92219c0d2924b0aca40c402682e301b93ace2488fed1e7e00ac8d9812321ca0adc12b86d71de62224982885901820014056807922de5d7439f92af24812e4e7f6802b2366048c87282b704ae1b5ca8580ca81b748e40158123011a1a2416086cf0a56032c430885d10ca4bf442a88671092463471392412496168c2a585652062013405580db01ba0b7417482ed226248a48b6920704c2078471e4a4da77223c2503c00526d523c679f808d0d12281c4788b92925f099409195b922de1cfc01584d90d92576478c892f126644c444288590d96043c8729031059a5702478d1b31fda048c4788a4c9b335b0c58b48f189aa23c2503cfed1e7e023450392469a3f191477a4c7d89a631f267dc0cb260e3ad263ec5270d9256fa5cfc6c50a565e9252dc2a10ebd293691884ab8956071ca634a078d1216b491c81250a522c5a4f7c5290a4e491c52d92308a031d649578500939714a4295923911c713c49184747a4962d4c818459788ca0c9cbab45739aaa12121f6c3ed167d10161d6909487830b349b943af8aca529a0f9d55d2261075e406897711aa4f0a046c3af035e51c404640bd8e8e5ce2046c3af173e075cafc808d017a576c0edc0ed027102f691c81af2bf202f40128a4d03b636bc6f58dfd0aee374ca4081c903e5076e35981ff04021ae4503877f2f7d02361d781af03ae57e404680bd83b64f6caed408d83ae168c1d795f9258200945cf81af07823384aed817901da55d40e1813513de0234013829301790f060eb83af2bf204340d78a4d07823fb40e191b30cea27bc6f5840511c50f060eb95f9075e168c5cf81c929064df40f9c4c7021a0f0411f80991e7e07cc0c68d9883e75d2c0f941d7875e2e7c0d781c91a3e4b04b5680ef03ae181c0b9817f252e51742b685730b2e33ec5358a6d061a438c63e81bc8b2f165c81886090c0e04342a58eb3296a51b440d91310abe01449f7972f13de48c41508fed006e02ac06089cb01b5347e5cf96fb1b5e36147088b2b084a48a468f84532dd1347e6d78cfb01fe520c0f48bbe99f71174914876f1a22347c67d56fb973e254c6d796e9a28646caafcc5a9247237ac595857b1bf9576e6fe8e110f02492c3b38d0c9aa352b45724d119b1235442198d10a6fb37ac96ac1a31c1d2e7e6f596e91c1d0fb65cf8ba887830f041f692069bdb113c2404dab952211fc5434d9987d2481a645c73f1e924ca414f4c55ad3a0a7a4f1d2d50cb90ebe1d789e3075e532462a8dea93c7532462344638f464932202d485246200dc2958643248d0ebe20289e308c6) (q (ReplayFast.packedGroup 6 0x572409b4105a48e1a7492086c52366043c01780410a363fb416086d5020a492c36b9131049a1bd41d7916f16a640c4389c1132ab91b5e13587051d164f9418482d8820b491c020802f021e1a747f686d523660b04920851b0e5e1bbc63d8937127a212496d854912264c1445586d7226209341758e1525b21dac427876906660cd4112903122de152c215810d009602d4bf681048daf00fc020851b00b609ac25580a12062043405580c68dab00bc8d988dd11c51b1e15092f88d3b043c2edd501005d12ae02b8b6e86d713ec255410fa48e46cc020851b21ca0aec087923906d6151692083f99fda04ac01a896d0d950ebe39982df29ee516a1b5d2472366043c91c90e505761b4401780410a363fb416d8543025600d427a80cb19f619cc43088652496151444388490a2a5d443a982410e6644c4a77916e826f1ccc96f8f88821f491c8d990e50576010428d8fed05b600d40879131026e490412c86cb25ea22243978733260a492c8b780c9015253ba087c03523660aec368802f0082146c1208f8d110622244458549260a212468a810e826f00bc27d90e523660aec02d95f304e6314c12a92070722030cbb6410f9e8a3ad43a3916e81870654ab0402fa366010428d8f3f005e176c09b82a106d648e40978fed054a1cfc061924104ca136c08790310e3e5704925913105d62232087c02b0156214c08740c39e7e46cc01785db026e0a841b59239054a595c89886c70496013c0208fed005604bc28d855d05d6223c44992db10be216445180c326d60ce405480ab09aa4dcc818923106164bdc13b8c5886d70a8437281fd0082146c29c92311fda0a9401881230e7e0dac925871f2062013405580c310c2217497e8867231a490436a86f922620ba406e854b117e0c343bf436b8e7e01047f68539246224bc9c39240826f176c0178f3f2366010428d83af247204bc7f6802b0196218442e93051262224442a8549115204dc1b5924104ca136c38c833b26d60fe403d83d9009e40c49039131092f09a47dd436b808200bc2ed91b31e7e0ebc7f6802b0a3648e409780cb10c2224442e8549026e125c8b7836b0d3a1b54898804f04960b7c11246d58df21ce437281fd2c0609b49c292a10efe190e18988be892f176c46d802e826f3fb479f91b3249615748988a4d249646cc79f9239025e0b34a669031026e4cac2a98ac6875f010428d853924623fb401881230196218442e930511224bf442a85491152463492084972262013c125855d24960ebc8b7836b05be1a7411244979fda14e4918851b0dfe09b49c184c7092e1a6c1b5918f22dd176e0178f3f2366010428d92471fda00ac16081230196218442e8865260a24c444888550a922124454864322de176c91c85432b521b5492086c504ca577236acfed058200ac020851b0246032c432884910ba2184498889110aa4c1445485490c8645bc2ed92392b52011c36a9131009e092caef92e900ee0f0c2c692068dab09b4431464385821ccc1b588f92481176e28d82c10bb6492c09183af24821b1413295a9066a0cec38a86432262560c4c990308c87264c8188e3d05da0f649148de1240d0ebe433812300561be41d79031009a02ac321913104960ba403b833103be0362321c6f90dbe4ad413692a10e49176e75a855d18f61b3c3669131248248c4926826d008e5b1a046d1b318b211f465b402f9e7e46cc020851b21ca00bc12b85db1fda0adc5c981232462032c4309305110e22a436595bb24821b549268643011a1b1e8de924a811b048cadc808d22dd190e24591b31fda048c15b90e504ae58fc169808d24961be4ae7878f1e3e5db2046c08d066a40c416e88d28bb73cfc8d990e504ae00bc020851b248e0aec7c68889260a39a47f645278d9e5e7225fd1b322de3f74ae8439f873e182a259cd9906e7161ca04428b9ed62c5a0e2c2df0dea1c5c48a945a81b71574634876a811b046472240419fda036c263808d24620dcc0e284f1008255bc91c9241051658648b780ad236604ac2ed971b2b66492c1e08335114e228c4988549051e1a6c34e871687830b8c16f9031226209ac7dd428b811a48c41b986e31fda439414582a1055a4bac8b7428b811a48c40e2956f24823fb401a80db09e248e426391b30256096436587b1111222149259305114a030419a80a9015a0b743c1916e838b02349188373038a011c8d99619054a3fb406d8373011a48c437181c5008e58648b780ad1e7e46cc2ed8123096607f4015848b098e0a2c91c84ef24820304430885513de01e4363804b249a3c24985428b86e63cfc0e2808d2462011ca4291b30bb63fb409180db0c4a1b8c25981fd0056122c26385750a4e0f0445489332482141414584bf10c21c6498588551e124dacbc4883b009e481c13491308bb708fc41d43c19e7e3fb48d98123011a48c40e2804700560dcc06d84c70a4e22a4145886110aa4dac027883b04da44c2145c0c1015202b419a916f05ba0f020e2cfed1e7e00ac046923106e61b8c06d84c721ca46cc15b812304ae0a2c8728ef30daa4934784976d0f1e4b5c0e286750f59149e015930510b2281c06043f980564d6cbb3962e86e7023491880db1fda491c1b984f1139648e41fc91b302562c5c04c886287f3491c7f690e5058e0b6c6654373a48e0234918848b01b6131c7f68f3f0056) (ReplayFast.packedGroup 6 0x8fc34781fd090a15cc1348053026a04ec0de8481038e5c7c0ab830b2e720a5c35b933105421db46c0949b0676012c2d188a7098e215406d85db00f300ac03c40db9fd20bac7cc400788d615cc26a802f0d1e0fe40fe83c10e6e12fc05a88ff0506014c003862509461ff437587471e12055c7a785050b52152c06e80db0fee3ce2003c0070a96239247fc269090911ae017846b0d1e1dac4b688ef0bee04d441088ff103525b601788f988ea1ec2445c4552de9214e2fa85f70e165372235c02f07f211ac42982110dd61ba45f096852f26222a429c02f0d1e11ac1fc81fd283e169a3b5ce6710664f3a2d3cdb907821ec45b584bf0656343c18588ba88d700bc26a83f9000e152c989868f0ed611aa003d313169a169c919922b1fca48d400384d911f11dae42982690ed624ce5818833166111ae2d683c10f6212fc235973f0656487c1858d0e89ab0fe4a8084d48dbb55046ca44d587f2135410d81bc89ab0fe413b848512da0fe413b826d0dba043401784d528ae13bc49984730f6125b61fc8277090a25b210cc219225a0ba4816496d805e1b7408683f904da09dc989893308e61c346cf8d9709aa15d40de814b0f622ce4a848da5135e36a2499cf271fae0b249018a51223e248e015855d1366032a36ec3f90dbe1b74471d72d03791dae06e8ed71e723cec4718f331dfa1cbc367876b1246389a497d48509de1d8a47fc30b0179239698985ad11ca2c5c5878b2b0b063f9491a852b2455239606e8ed70256001a06ec1231fd23f9c06e8f988dbb0fe413b86dd090a135236ec3f904ee121436e468f85b20ac45f044d584ee00bc47886710d1e1d8c314948511ca5e4c47f92371e7a135491748f18f6211ccb9f8fd7240214a48fe46dd805e0fe413b826d11e2507c36e48ffac965e4c7f58f3d248a48bc47cc1230b6d1b762d386dd2972152cbc980da91e316b43d884ef08e62944b9f48e391fe3b5a46ed7832f79235e0918f3a81b74914924872f1e7a492406d912e9127048c7f3488b9fd60b04922488583620582433d4c910b3507c0524853aa121f66bc987a9247e48143ec84731b69213eba683c1065e1ec241dcc73106632323ddc79f1b691ec6a398dae8f371e6c79b824d1df91e6e132824b22511db668688311a251d1eb6087352c851cdea9196168e6b52cc3e1881a8e4b3c1c79d8efd05be0ccc45388a31122152496c46d7a966206a36ac833106a2cb234ecb0510622c022edcf390fee3cf22a2c5451e6e09848ff454584ca098c79344bf825a325a257d6a705ca0b8c81643f981be00ba1e0cb2b10622cc21b5c30509010ade182916c826304c491a42a584de1212139c2eb2ba5086617582f1202507ce584809e826f1fdc8d8411b898e12ba082c12f0232409a06fc2c305b62f8206ec72f01b5032608c833480830ab402040a18082335c0fa408d809a046c06e4041806a3d32017d1b3005e041404692390142032401f86e501be490402082a1043208fc135827522623fb4152812b0e3e40c470a82e925b6228c19c8c59061a5b82020d1b3011a48e406f924101920284082802f0082146c7f6812b026e45bc1e080ad018e217498285491152235c19a823f049a098c898920700b657fc6f083912b8d04de372803f059a1c7c10c903104d607ca06fc5db01930adc87291b30192490404692390082146c1fc40c9a1ca041405080c9054246f2064d1b3008200bc08280a101be44c4120808d2472146c064916f1fda00d409580cb10c2217444385491de6043e34d954281bf1be436c873903fe09cc9c28e8b1f764a8432140c98142023491c802f2366010428d8fed006a04ac0658861110e22444c99031019244c412089d681931be41398e168143041401780a10542458c15b40a1811a48e48d9924b0082146c050916f1fda04ac05680c9034902860508105005e00fcb0c40c98daa2272050c08d247246cc020851b21ca1514872808d247246cc92580a12062047c0649049226103260469239236643940509031023e492c01786ff2be609cc74580c9097e0c7c12a8397240d032692591b320620bc404692390aa6047c020851b060a48a47f680ab018e21749828867122622a406f876d08620cda050c08d247246cc92580410a360284898824105d63fb401a812b1c7e032a050d24b005e46cc020851b021e45bc7f6803502cd02360178137020a00fc7598105026e1b94017803f00823fb429c9231006e46cc28d808d24961ce41b592410d921a748b780ad01924a5c43084c7112202848988e15206204cc2b2946728c216aa050c03f03fa016c13587051d1602841898593117d1a760178137011a492c1b59241020a1b9401f80411fda14e4918803723660b345a98219206209ac7a28d932261023608281370dca00bc01f80411fda14e491880372366146c0b3916f0e7e0b3410c823f04d609d4898808d05d60a7448680a92062044cad74167815a059a09bc10500820adc8728fed0a7248c401b91b30a361a7492081370d951a760828041056e3fb429c9231006e00bc8d9851b09f623c409bce371111043e139907a820b00bc8d980410a36491c087869d24821b1408292391fda0b0409586d7249604dc898824d0dea55741d79031132645ba36bc6c518f633ec49e80030dab4c140634137a48e46cc1358fbb0e0a40c4745830922de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x547a3eccfe91f323e94b4c8ed68ee31dc478844bf8fb212fc153885881b73ed406d8f9890ef04b476b4859a2060bac8b54853889e0c6a41dc011004605823ecd10d228a0bdc8d740df81be44348b991aa8327016c0c983df03365d023ddc78b2d751eb66ec88311ba512be257938c8ee3469c26c91aa89f709b427d803f0a3d1b5635186a50daa08e239ac2eb10ee1572235c46b0e6d1b7685b8d49234d036e06d88771dae15747f4434186823c422b5c1192b89016602c895a8a8b15ac7a54219843239ba1a0c1211f690bee736824d04963cda03cc04f00f1045e2a28f5f022e3b5a17ac6df06821ca417d82f51db61144083468f8c8e51aa2edc677154d169e3828239002a1e0a2cbd69d0f05163e5df883117890eae1d586dc85fb3c1c17e8f3a8ae70d541b690688a8b04440908ee2897f3fa47cc82f71f4911f69f787ac88e759fc40f43abaa8220a46eb42fd85ee3bf217dc2fd05f644b4179916a85fb459c91282f7224d0bee17e82f922050bd617a912d22060bec80942f587560bd417b902c875745ac17f901685ab0c3445d42798a8a04de41993aa80cf1bd438a400780ce00bc00383ab05aa0b248d682790e6e1dd422787790ee222fc3748136875746b416a868f1d061d143fb91b10dd20a7c7a480b90f5252cc9f742d585920b5423988e486573ed4088901884f307f410082d48147005400680a283e713642db40df81be090412690de81bf425c12c912880cf001c01780df00cd0416b888c1e81bf216413c80df0d1e17bc16481f3020909e642c82790ef21dd43b880df0d1e07f418688bf0dd65f1213cc2790cee037c3478e6b0bb64ad495984a912661abc478899306565aec17487bb205d09e642c867704f21de43ba877101be1a3c0fe830d117e1bac374939f2d0a0b248848104861f163c39042798d1e1d1433b8c54842308442cb975706522c0a108cab92eee31ca033c8850d0a001c01780df0d1e019c082867111de070c2f885f70cb620ec40e410590a65d341648105078212140de848108960fac4c9819502690416194876d06120c3c39a4067805e001c44280df03fa1a3c0828671299215cc10888ef167206f40e185f50bf2009495a804316524aac4c9806684231d140fe893307560c3418787790eea12fc45f827904ea08449b787d8875724cc3a284a911e20cac4928b991b3e08443dd83d308fa23e43ec920514a21d8c99983ab262511f637c82770e4224bc5284105805e001c34780df020a0b240f9c48504ea264c09a4105800e00bc442868f0e8a037c0fe847d061a0c3c3bc8775117e08445f081f30b4e041223ec007005e2214347847d01bd23fe150829888fb1a1416483c10eda11f440b8f4913261e0c25f80b904d64fbc17497930f5240ba23ec47d11f309d44c984be9027204c65f48f1906633f2082c3c10b520412472c2d50e8a5602442c007005e2166347876b0e6e176e23985da90a71b7c1a0484f8e865f1241dc30d217d1ff67f1811320491ec63438d288ed32edc95c474798e207945e646d5802a0a6a34ec6d50d391cd608e9029049a404a2edc6810ce223bc2f881c30cb642fa2b5c56b202e0b7c80945a784ea11f2174c11305d23e622b5c2e3280104be09781231fc915165838825160913569f787a888e70c342404105820a3cd408f8ee287f31e34bf2435f807e5852003c007005e0fe41af91ad0fee58348d8435fa35a11cc2b9835f0ed511ce8d6873706bf1fdc8d886e90e6a5aea164c7b1043720cc41a8e0e819709dc24240a5808e151a003c02f07f2001c16480a508ca146c10d810d2f8a06f42f784810e6e1bac22788e3124e1db411f82690676036c063c8a510be000e06380030195086e10d929d2a124c44be2421b88e60294347835f037a086c2a24473814a19dc2b9868f2c8209a413a8737078212fc05a856b089e1db409380da88d7113c3b640a591f217bc47c94c9253a11cc26a80a508d515ae0fe881f2a0a0844b6544d584d209d447c94c921ae4a74239867703fa1dac9f3885308ea1ba45818d97173201c42ed447384ee1ca494e874685931214003802f05920c9c3b586772d72206a193c65b2a350b26003802f0a3613546dc88070f6211cc16491ff2406480463d86c50e5e1bbc49b893b122624c43b4832710661c5226ac3f90dbe00bc003868f0cee146c6dc87b108e60b2490184d50e46213c39493570cae4a8a26ac02f0f6211cc7eb86df03fa09e413685a71e4e447c0868922894717f4329881a865b1fcc9c78d0b046208b422d41f387820cb43d840dd95b220c456a4007805e0fe426a8007007e07cc06e94c90ad6515ca8484a3014515ae06e94c903e6216206ec1f30ad603743a3cdb910761ec41938d0f11160f9a2b5c35f0909128ea0881bc86bf1cdc6fb835e83e707f413a81f3090a128c59c8671004a38e20f9c03f0e8e1ff400d80250ad616540f947fd8e8e15cc338876b04ea07f43ec87630c464dbcada891f04224cc4a59945e8e8f09d424284a384ea03763d888f108e65cfcada8a50800f135401783f9000e128c34780dd11c61a9409a8f810901037606e88f88947001c26a802f0d1e0fe425194c90ce206f4a8481c300862212251c4a3005e151639b83c11bee12fcbdc879b2e99128e017846b909e0376a64883b07de1512003c46b005e0fe4003810d08ca) (ReplayFast.packedGroup 6 0x15620bcc1af02f24ae256ac7ed21b523f60a7820d11fa51e2384c70917892b1e3a88c34954f0a4cb454a9f858e42e2528d601063d0ab671482ad1c8d29360bb83e1034105e60df8179195d28d6a658c9285fb06bc17e801b1a8d0bf60d78d4705fa002c00c80570ed1281e2ac977b13510426334854f0b82052c2488108897f2d9465a84bf19b927de8e482b91ffd27be01e954e93af27d4a0a49cb87a636824c9c67d29751dc66fa8ddd1b1e33a47068771147125b69fd8cda92c32d2c23f8bb292b72cc44a8c1dd189924be3cf8b47178e2e2c5dc835b087a06ac334975a924f5ad45e2492596e24a12491c3d31b692486bc58634922719a4a3c48f9af2e1ea442c48f191e25e9c77048f1825a04740938ece91cb10f421d8bec8c77368431d8c188a335c8c28c48e3860e51da46bce871c9e38b2404c809160d234e0dc974890ef2f3472e8c6290131fac43b438990120e2469648d18c262c1a442d799160921de59393fb1505184e3098a9e90133fd440448599e5e04b48d148538b3e04ea404ce5b17ed1ff621890e081c34b0453a8d8b22463824b5280e102691f665c5840317891b7636e8bc48f8f522c5f147ad88ca1e6e150841a8f072d1c3b9c48917891dc63b889668e5b1cb44b7477192065f3a396d36718fd1c963b38bb48e13077c62646dd968e11fc5d743298652366a321c9030f5d169e22183bf07e90ca63d7936312ca3584194437580fa305c60d8c190fd60dd2188c3112f2e10748ed85a70792540c5f48d570cce356231dc47f0e59184e21e8aec8b8b0f4c04545a7af9a022c693434186220d02202c7eb0f6a101484c4597a77a59dc6f2454595fa12fe3f693fa895f2e3c5d58bbd2fae4072235cf0f02423eca1cfc3cf0f6a0e7c335808b287e2e1a1cfc08b1bc90dd6beb832886d719ac6f2435b8c261e7433485c486231ed4188944286832e745ca87eb0657510c9af832886130c2454843298cd22542188c971122e426a17ac2f5061307a40f18b4885eb2a440ef8aac85d3077c62f8aae854b36ac53d40db883a4ef2045c6690f3a184c4b0402f805e001e04580db000e0b2424288d10901045e3e4863a800f0a9408b80db000e234c73b42a5811609a447241178592022c06d83110901036e08b82e901b6022c1528e8b1d0a1c1438482f51a1e36e425784a32cd20274b15837485eb022c08b82e9054a3a2c3828e8501b637dcb0d89b511ba0ca419542e986820b2216ac39d073d0a96164808b054a045e06d8117078104961458b2a81b70b2409280db01160b5439b8df72d890b56045836b01b62162092c08b01b60b3400387391cee1b9409282d505d2037c6dc42e98e0a1dfc745941c85ab0b34baf8e76859b0c242d341258116036c003873909021c146f483131c39047e018935281b7022c06d88e481bf1c140ff87790c850376be98da881b709bc09a408b81160b22065c779004a080416a40c7ab22374c6f585771bf9022e06580070116031ca678724818f2214045c08b0196031c1e0811f01b6264c73b40dba2b2036a063c1251cee264c09c408b86821cdc00380cb0116031c24087c708a24f3406e8724818f022c00380cb06821f1c39c823f018e146c29c848500a616f406f82811cee2d4c3b683c105320a8436e87fd05d23524806427f8d0a205c85f40df84ea0bd41e040dd91b615143b640c78116001c06583410f8e16b46a5848500a61894063828109e25bac93f93f2818f09d406e408b800e032c1a087c7011614ec063827f01be165cb1c427f818e032c00387390682022c2c9877f0d46238a063c7370196001c1a0808b0b26167429d85390a3604343e384650d0a08fc24280530b6a120440b8c8b1cee114413a81352c3a5b6c150876d0f5a1dc416680c70675022e00380cb06821ce43cd800701961cdc1a087c70ee6022c235800701960d043e3808b0aca1b94ab58545097e315a045d75f050209fc04a808b090239dc3c1801d01725dc497396eb24fe0d6a3e3c7390df25d643bf856525424aba06ed56b0a8a045c06e479b92ae1dfa1a0cded0e6d05160a28348824b121413a813a823f047c09283408d3b00fc3fc44bf91c6037a166cf9905be3e9210cc1af08bd047e08f8f5e8197001c065873f0e6e0b2434e82cd0432234c22790a91042207c2fb87c70c8e11ac0298b8d10da12fa235d74d268a037a10cc2c904321db423583208e4b037cba6469daa8e113c14c44bf84025c9ca824341a03204548d4411f9f6a047c7f242f586820bd443b42fd802a53d217dc00f069104bea978dc12a3504960958113204d036e06d8125235204bc79a4125824a04ac78842f5824e0d0206dcfb5025e3b5a065ce7701960b248ac88588197032c39b880705ea1e6c17d810d0592119425f80da85f7032c39b880705ea1e6c17d88530fb223c43b642fb81961cdc40382f50f361a743ec88d702460bf478388091e6d0bd68869145235e3c4417d969881b71e6c39280da819739dc17a88f90592032cba648f9800e08fc9a287291256255a478c2fd02460f0217ace7705ea09dc472c4850591235e46b8fe885eb001c73b86e503fa27dc39b9505059254fc22782f50ed921664428e76901302b415388088e4b0cec39288a711222164896916b247a0b7c4904885800e1b944714859ab72538225fc4bf0672229c44893b5054e)) (q (ReplayFast.packedGroup 6 0xfa4a2b806b0ce206bc5fd87a9067a5e5c49280dd24150cf6a64950900da50141f4833c86570caca64969729922bfa195c671299201b40359405283e0bf41f48341250a0cac47c8b04865706bca0f867117f6532417e8bc506860cac6ec43439a7e35d48918de4868319c40369405283e53241f482fd067a249447c8b02867b1ea41e7879f10664872195c32b0926518a195c7a91e52482c03892d2865321ecb7240db9f8a036c8e54237846e37da188d51708e50c263a8853085d336a40a78b9884f33b9c76f41899e8e3b7c2958f5481b714ac8dd406d80da101c035818901b61064a848be11c2653246f887eb0cd61d447049793178a01ce40193f9041901b6203806b031201b4a849457299201cc20c87711c125f745e240739c2601ccbee8e0880e753245cd80730f0501b6203806d03122cd4a648a912fba5d820c4c06d00d609e4a64941f2a1206243e08b3916de2d344128e0b1b1a37cc6ed9123029a17a462742a5829e170a0c4d5090f5223bc2fc8419283e5324036806b0d12101c1528b392c6e0ba40c4879f097e5f9c93c42e99bca11fcb8b927917ea2a2cb814189aa121ea4045835b0f3a49e40c497d916c10a969698b27054a151454942a5854a199c045835b269e06244b3864315090a96bee8a8684f31daca84827900d61a241528cef1b450a9613c94c900da01ac3448407054a515c1ba8aef06d61012152c2a5164e0ba44044303a39a400c153918684f306bc33888ef0bf2074c13c81bf029603b459c862900d6188c5fd84070f520c0c6d1876b0f021e7c933927b200a5be4295892086071dac0d788ef0bf2075420e86232992101c1a081af11de17e40ea841d0c4601ac203859684f323bc2fc81af03aa1074314806b0ce2188c5fd94c900da101c59387a904f220249699267176e124c9de8da2829b142c2bb852e81b74f3c6da406daa12532406d806d00d6101c20c97c7029a0c0c05f831117760c24a8e4311817e1d4433886950aea507c188830903ba30bc5fa8532861323bc2fc941f0ce204349ce82fd250e318464c832506110c463d1853317510c26235818d1da90c0e5b18be112d905365d88de51aea448c69f939d186d036ea6483031c16036c181814d00da1e74338941f08321a545f08575017e1d442998dda81b70c0c0a6810d0d12036c5de8671283e11fc3cf8dd10f52311403882fd1ead036e181814d00da101c3ce841901b612fa181c8250f6a05340368689080e0c0c477841908fe17e4184895f12ca4dc448b9443083a4a1c84d8b42861319ac3f594a90ffe1d44a6b4303829a1a2423f814d0cce101c3f5808b0f3a2d243ff895f12ce4dc448194430f5e1074a0f88ef0bf206249438b3e81b701ac05f80da829b01ac0a6830303ba2eca181c14d00d6101c41281c91bca1fac1b5879d0ffe257c0ee9371170905360358de500da053461c8bb3273a35048918d76829b01ac6f28407029a19c447786950be217e441283032fba2d02181d287257210742b087e906550536086806b1025036e3a890052002053499740d38f324d82036d4c900da36d40368b990ed65424086806d01a6101ca0f80db065236b206dc10d00da034c952806b080e036c1888c1a81b71ed4086806d2cb2034e03586891b46355c3da863b11de06bc2fc862303aa379420e942f12e2245c4e593be80db01b40f4806b021a2e4c1848073976219c447781af0c4618a45fd87a917762ea424987a324cd01b60f4867100d62e4ca84869300da12bc319406d8ce254243498aef172601ac203839e80d719bc9d685ef0cde4a7406d86950aea16440398a8f11de183420380d3166254249698b270cd216c458f8af9161e26344c78aab07a6053c106867b096a1fb40b28d07099a23ec48093fb068a0d0c3db87cf297e4b1c34885110a1e1374036806b0929034ea848b27273a26dc0698afb22462ba2069cb270cd21f04aaa947880e719bc06d86950b2215d447785f908324a7406989b7067a2f145da8ba717162d845a380d128de15646fb87650ab623cc47b88e7114201cc1818b510cbe2da219ec407136e23bc30695092f2625440ee8c2d188230ec608807107a619a40a79123041a341c2ac8901067a112c963971309c2355439540d38cde1a542c89509253a101c2e28bc5178e2ed45d38b8b17722dbc069808b16d224bcb0889268b8b0774a84840710b231346208c4f1246171242cc0db2a125e4c3d488ef0bf24e740d78b0903aa17a4bb983bd10b1248e6268825189d036e06d8b0301b62a3c49180db05eb5e5417a492381b624cc47786231246501406d87a925a62dc2491c0db12452ede58893bd1625248e4778623164e101c5998c5f1661036e4918b9901b6248c5cec8331789036e06d8923080e2e740f18b46973b23bca0286230ab22f145c58bb90f720f141d64b93905220cc5e440db9246078c2038b4711de06bc2fc862303aa2f1c5dc80db17892e1e22a88ba875b1e7433493bf075a266a5b8c3e92d064872491c92303d25a521c4cc030711248e94e8cbf11de16443118b71280a15640b481e91b6a365c6d28da912461ee433d946896e323bc2fc81af03aa107430681e91b6a36dc49183f496df20945e34b4d904a38025a4c8252edd034e3da80d286d719a41b548fd8c4219a447e463b830a18ea584c671253a0bf23ecd4050fb2) (q (ReplayFast.packedGroup 6 0x3541db8465075a020c0d1843f1bc9020e1ef952f282252f420c963f2b9a0f74a8d812f0106193c955813b0c5e1ca402185930ad224a21d6c6210f3e1344a8c854f0bda241438d8843129e063c3ef8069034635cc49586ec864f01bca9780d507ba0f7c20c83b7064e1a24a84867128ae2bbca0881c30186196c429942d17160dac303943f0f6a2022193c0d507ba0f7c2c78b5100de54bc0a584192c7e03541ef8465064e2e2c5df81a30f3e49f45d7896509fe245c25c8ba6864f0f7c5c587ed075a27045dc406f8bba03541ee841909ee1c44a84941f10ce5e4c3d487c7064e138c03787fa89c7103c79e43278ce21a542ba941f2a1210645938ab90f82138c193942c8e231774a8487108faf10f41fa47c795f20774608471181aa0f7427b87110f8e077421f8c408f8f10fc5934711ae1a303454e87d7179513de2ee867101aa0f741ef84192a124f9c34a941f2f262d445c587a909ee2e9c2078711247d177606a87c70bb921ee472887c8f8f0f7caac81e10f8d21660d18d728bbb03541ef8bbf01aa0f7c5a380d507be5aba21fc7ed10f50eb61ef8bbe81ab10641d6888d01aa54bca84814b0fd210fc2ee47e9aad2361a21fc33f081e216206ac3ad01aa1064446971f2a1258fca97815707d60edc0a585590cea070c0d481c70fd210fc3dc88af242654b2457cc0f138e28ac57a93b8887f51bc21f887d9062361221fc79f28de05a43dc909b03c24f5c4a68a1500d221e409a8d7b019a33d421f81ce8fd321f44ac88ae81ab1564446950901aa311c06a88c103ba1fa206ac3ad076e0352460c3ad076e035443e48afa4262cea43ec87d171103563dc8f2301a922361d68c60810719dc2ce808289c72c5c587871100ea138a1d6c4192d9e0eb23dbc1e525a50eb6a6483e308320eb43db952f032a18fe31f8480875b10646c283ad1a9e445c6248e05081e06ac21a86690f46001cba143ad91ca0edc2ac87b9081e51bc1d68c3e8f6f106444688af0f6e2304472c40f000d23063328c4d035610d40f292d3294522be9098558911b156c44691d315f5223644685589143161c61a488d883206f40a5947f1f8121f65a28b7928de2f0243dc40f27f50e36abc838a85f70bec1c64859800e4774991907c90275bac1a54463881e118a2f1c4371182178c1fa4811aa62361a3fec4411a211fa657b8aa928de2b92122c7fd0fd20914bed480992c22f22401d1b71e86048c7f847fd8fd23be41208f028fd33c6c12290c68faf01bc30647cfa68e1e0a3e3c1eb15551f0e0d18c828f6f30040f28ae88f5f11041fa47838f6a426a3b8c7b50fd620943ce969f277d1d06b6f86df27c11bb63888d6a8d2710ec54c4691802e41ba33dc8311899199e4188c508cbf160cac441b5836a39ca321c5811b49156e4188d8a836b05cc34381b50292074c1a580ef0d5e1e4c2ad463fad9a04d231dc5f70f864ea2319c5b52c69186eb8e8bb48c273f843eb90048c1b0f4c47e460796de2f12271c66709c5171e3fe861283270f8c0c9427f861a09fa0b3c2a702cd0ace16082b28ae75a0c492408b904a022a1b3c3670ae517161268e7486bf09ac1af45c38c063c4a2cbc06b0379159e20488ae8ac319b42b341b78b6a06da2adc5bb2981094e1298f188aab0f848a842b385663de22a2c447261d14feae187408a67094c4464531aafa3a4a297cebf1a45143e07f802529251386abf96d1058513766c6882b1b1513363da853e89935f9432e44738c2205b43df85b10cfa11cc2e344bf83de2c4a257c2c1153d12b6b2290f92f763f12250cf8f21425a8224ac42511c911ce0b685b10356184425a88e10c7e21f42aa96e488d7079c555444983ca260a1a1c1ab06850ba65c382e900490e7e33b91d728610dd6b56860709910d6e22b9424865301ac5a740cf886a06ac06783292b550d0e21c95aa86834e2c5af432b81e22dea152c2a72309038631284a080db24fc224406b80da01ac34480e1083226dc1528be10f8d0a96070841900d61d7c03695090f52101c195834306b61d4493c88ef0bee32fc4db9509283e19c4a6482a51672537c56b8af906820dd2152cec11d860dac1cf82a5168e2e2c5d3814d17690a967608ec306d615d423582a524c10e7e6208d7f1bf21fb40d5850b1c750a961528493073d11ae2568e651ea50e7e6e38d6b0a1608343f681ab2da90a9661d82a518590dd6143918286b75424bc943438656038420c806b00da5324203835b175e54243af87a9068637c21adcb39162d0d0e4db950919d630d46f283431ae6341410687ed035647aa1a1d41f197e009447785f90bee5424338844f103a186c32d8c670cbe2e1c5fd84f7288e45fc52986ec8657038420c806b0ebe32fc2ba806d2a1226dca0f94c9065602fc3a8834303ba0d145dc8533174d0d163d1879f17750d0e3d48bf51ffd0cae03594c9065607745d74341852e59fc965432b80d6038403689b718690ba63bc888a81c30ba46da80e105d2532438442e981c254241958cbf0aea2ce4a2b94c900d60d04bcb8c1f00fa367c5cc8d9705d236a46d28165135e1f3c408434181c25424a64883309120cf65a38c1115aa3102070c33d1b6a54241958b3900da06bc3388cbf11de17e495c81bf067a5324a02928502660fa40128341173a03842ac4341aa125e4c9ff433daa120cac03694c9280a) (ReplayFast.packedGroup 6 0x33640ad96bd0cea5134b73833f2bea0e2c203835286ef1efc0d38cb700123364b51815b1f9e2f84a478c5325ee0824aad89ed07760e32104c15b291e3f3c24596bd0c4e19d44a580872f92599c2ea81c708f2595492a41cb801233647e7848b034e32dcb518ca502b6189c33a8be113862f5c5ec8a97129610dc04397c92ce2523c2fd9667038e051423c9464834f002466c860d08ca07b40f781e70412069c0e54209801233641048999132e2cdc53e841b108508260048cd91f9e05dc2458209138659c454b42098012336433a841b0fd1072e5eb8b5713d227aca118abe834f183433287eb080225bc9b381a7212a2d8a0d3c60d0cca002466c96bd0f324d4207dd3bd08da0f1a004c60d0d122f840e5820901f6520c0d389fd13fe002456594812f9603bc10fccb9224100260048cb703de183207dc009196e072c07d860d0c1e2f845f2880d12e2245c07a4209801232dc0e584250c1a102c9de92e283e332dc30681ed03de29f20e5ccb3034f002465b860d02df183c330840481f7002465b81e70c1903d63da93c0801300240e58cc0801303d4004860d17c203ec1ef8177269618b482181a118a6052c0f28acb0f6a0f44ab940fb81ea18340f080fb01ea18345f0816f16b105d63f587a10c1e19844b789710e364d9c48b92cf06ee1ffa0b7c7b50c1e1fbc0d5843d14be25bc4b888c90e36245c96793bf06ee53aa0b5c677021103ee3ee80f580124e745f14009801203d464d816b118203ea0b5c43d08762f5c5138c9081f7002407a8c9b17c21ef4a2040f58396183430786610b6219e45f087bf01ea152c01289f9198232c49f4843712ea1bf40d38be3099e52045b040f58c1a183c3308be101ea1a3448c937127d232c207ac1cb0c1a19842d8867917c215d46608cb119a64fa425d896f01ea1ecc5f140f58fde1efc07d4009996205d43df860d0c1e19842d8867917c24fa421b897112e625d437e8917117a23d407a8581034e2a5c0d7800902d605bc9ae88ae82df072c56185bd03e229f40b9816e83e318349a68aca82df1fec62983bb128905ae0b185eb03a60754066944b1931002630686610c1e05d43df8be1086e1bf407a85810cf216c49f48975034e2a5c2bc8ac50cee072c561897f12fa25c423285bd0a9a14444c988e114fa07c40b1816f02d6520c316935d11021fec9ac82dd0012314caf5932312860cfc104821f2125069e43f816d0356073c2a8884081eb03d456440fb82da06ac48481a681eb2f849f4896f0e361834330860f0f7e10dc37e81cb03ca07ac2c380f519762f7c5af8cc70c5a19dc9ac814b286503d630686610c1e1efc5f084370dfa161c0f581e527d225c448b81cb11c619dc47292a113f227ec5f18b6101f603d4316977c91cb2f847d18cc291c72f847d18ccc91633e8c5b14175839618345f08c9d13d227ac64d8abf03ca2f5c458947503d6161c2c08b57193e32840ba977f290522c65f0891926e222c464894ed11831ed465348b18c1a2f840f28bd7035e0df46508581224122bea568a7c8fbb559430641cb83963392267c5e9224632c20e5c1cb17c617a430692131961072e3ce860d17c2131c30781cb029632c40f081e50fba2d84564948f27c9072e3ce87b50c1e19842d886792aa62d9c6bc943b0396133c47d4897994e52b4659488da95a2b0243ed3bb2521183666f860d196e1ff4bd9487b80d651c242ccbe1087e2f62306ccdf2992542466c8ca300d62f84a6b87a908c62d64659860d07a601d49ff8d5518a5214e0d5941290874b046c0480980d65b3a3fec67100d64dda3fdc053255109462c4958880cf094403347e982b64a423efc4470aa91f1e1c882448f830ad48a7453f8ce618cc29f877e8f6f1d0cab8472b8ce621b2392d4fb16651c464588bc4896719cc6a9437381e255121b4c48b271200921b3c37309662caa1a9c36706d20d4c81f46ed8e4a2da2333c6672f090dce1b986ec87eb18841fa46eda726374a31fce03087e36122eec7ed2e650fd61e983f48ad31e7c1df95148a9f07f4a7e8f1484f3407c13c811902463d8a27bcb7917862e241df85e289c7484c5c744d18f6e2fd220cd47f0ab101be20c806f090912e63cf87a31c09120644b829e87d704fc30543ada7fa49f2193c3d12ed1096e87a921504b63d42119c7c1166104be68887fd086e33d206ac06b0909020e21f83f51c0901be041841900de04bc017406f80de020ea64832680df10640379781010603541194327883201bc119d39d1e3a318206ac46507c621ec3e1408380de4e7411f8ce3047e01bcbc0939d08320fac2328ca510f61ea43cf924d081e2162037c06f01aa0f74646808300de03541ee83df04661064338969d2a5e5424a2b963f038652f4a0887292556030c021813502760b4c471892884670f7c4ad8bc4825f103c6c5408380de03541ef84190fd2103c017406f810601bca97841901aa0f741ef950928ae5044061863e81070c9c037841901aa0f7443d8083046610fc24081c7025e1ca41d6872b03c23222240cc8503c22f3a119cc6b03c22f2a041d52f08320354ae683dd010619d40e3971f038653a4327865b046654446458447090108ce0ab83dd10c65b1cb968de32c7a4fcc35281810bee0a7c2238232875b103c920412f8cea58fc27f862516ee218cb63968481070c9c037952f0296)))) (q (q (ReplayFast.packedGroup 6 0x1bc0e0840d067e006c1ff81a9050e345a00dc40d2be9004e00d809f0026122c7e7925d004a54dc51b40258026122c7e7801b12f2004c2458fcf0036027c833401b8162027c00d8013004a122c7e78b8d24ba17e4b56838a8163004c245802527124974ad6809f0562004c245802527124974ad6897914d9027e04f806f0036004c92e81f1100a0e1a04fc06f0382027c00d801309163f3c5c6862503e202c44ca89a50216269c32f891b26ce5d8a058c1f100262e342fc806f038202c448d93670026122c7e7868903c2087c04f801b004a0da4b56976313a102c60098b8d0c4a17e401281e103d602c44c396ad139d02c60098b8d0bf2006c012865f13220da4b5689d0813f004c92e8a7109163f3c4de809f147e02c40f8c013171a17e433a86b70d764e443fa93c8813f004c245925d14e23f3cb13401b93ca5424009c1f1002620cc53b4013988600941a08b392992004c00d86712cbe027c35486b10e4207c435d87a5091649d47ab926709b20e344c341f198860eec52c81f106810eee28d834100d61aec35487a50d6e1d6451d806f038259449228fff057a47221a0c3bb14761adc1dd86a906821d645368a770c3219945b586bb0f4a122c5328c4314b2499c93c85250d1a246c9b383c68683593c3a58a6d07762dac009848f0cee0d0495e857518860f445348a3f2186259c2f243d187762dac53686650c321a3448d9367147629941e3d253145d0eee03786b70d521d6c4f288052ca21aec35487a5188649e21c5c38b070d0e360f489a485f3453c8e682f9236d0e2e1c5807d07e10e2eb1489da870f29c43f289d286fb036c7b68de486ef0ddc237847124010dde8d6846d23410d06012848b091e19dcaaf42d999ae0102158c985254e268210fceef12f626ac4ca420d85620b6400441f1804a122c2478a18829f42cc86283652079018e0318beb19f210c4678406380c610b4af44063982a10bc60240098c1a018c0e08cb703de2b2c30681c1196e07bc031814f00122b340f8942508ae2afc9098ac084130ee419f84090f423e8c1c3884c8383053c004860d273a087c0a7939d0c1a5c040e081eb16ae57845ac41c1829e4e74031860d157e2b049098aca829f018c3068be303ca2b22031c00917c2018c33a814f02b65af4313944d0f3207049ac96a3291e5b9c629834106ee0824106841d1de10dde306866517c227b442989e8841b3f3c245815b04190d060a7806302b60704a478c530c4e19d49ac8fcf091651340048be113862f9c106d6710412182420e81508383018c0a7860d196e079c20d81c0829f2d840a7860d03c22f8a0a7c06300121834a01814f196e4e74106821f995232d49098ce8841b08349ce81af2b4a1144a72955b1df6279a106c1af00120094b3d8a02829f018c232841b1e39018e306866517c233643d18063196e07b40f3814f041a087c59b81af280a2d5c1bb814b282a2d7420d8b5925224484322857906810dde1dc860d03da159c5ac421f841a018c65b8cd90c1a079c33287a317c618b430681ed03ce053c0b99405091a4fac9e5948102960edc4f6856713d1083666c860d00c632dc0f681e70d122f8410689f117b62d6c4f994832f9603bc10f8caa841b33643d1860d00c632dc0f681e717c241041068b3706ee2d72106cbe119b21e8c306904100c632dc0f3820d06ee19dc3068cb703ce1e8c5f0841b17b2347c80e90c312cd0dde0d7841b2a350836306868917c22f74a4180ef043e32b20a7c0090c1a2f845018a0116ca2f9cbe59481199e4104662406399b21e8c306866500122f84031814f196a407489087ed12ce15d4b9980a71206052c95f8491041a3314316809727bd083624880090c1a2f84249958b199e4e2466a414f80c64b140318cd90f4618343328be1029e08344298cb0841b1e8c2d8860d0cca19e45f08c9b203a44843f681ab12be259c48589030a124afc28e838b193d053eb808be280c73364004860d17c2018c5b28ce903c2053c5f3947f06ed018e3d48cd9041a31841be8063040620ec2a7437d99b22664a5e907513fd08365b0939d0c1a078442c406399b22f840318b57087e326a031c60d0cca2f8403194e506fa1ee4a3c8b6080c72f84306820d28ea15d4332806306fa484c3dc947916b1018ea228062841b2f8448d891d0e36245c10688b0871719dc861437daace18321bbd39d195109461b9813483833c740e389c513865f220d3c1c72f9105f6313815b149905b60d7837d004a05f2004c1c102da069c65b8be104a206bc9bd889704a21fac3068009080e05b43da835387a61e7c4a442518c1a05b40f08be50f6a2f640e5c3d31e450706306816d03d607840d38cb717c22a5c0d7937b111a2afa004c00919b2069c65b971f02da19d44038be1035e4dec9608a2703822b3cb5289ed295a27a20b6c25102da2d6421e81cb0c1909460b689971332069c65b800919b2183459b81af26f605f45ab8b5508822d640e5c3ad16c505b60d38cb7001233643068be1194a5a8c0b681e517ae2f649f4896f12ea4d9c05381cb17ba2eb41288bda83975af43cc860d17c2198c9e9416d801233647e7848b034e32dcb51815b0c4e19d45f081cb2c4605b44f48abf1296021ca4785fb0412314a0b6c1a7196e002466c96a30396588c0b68377158206ac5f08ac127d225c445e87bf0012) (ReplayFast.packedGroup 6 0x120c227844b2632156419f8340862301bc3a183dd04ea09a42ac833f232a478c7e88f2123de446c01b81270603136412942a580de02443a1963724c60c4490c84792396495c152827704ea0c02163d16106820d5c16341f183e20e2c8e88365242d0e2e0f8837106ae47ca1c3c34106b247247ff82a723050d068ca8fd1054e455a188c31124f255ec976832ba1160d5c8fa431186e20d64845959523e90a9603781c114a60a92180c26920023d54939913d05cf049c26c82e70a650a961529000858f418482b41f1a11241b41ac907280db439c7db82b92369008603781af058a4e7401081f1037601b215dd1df2d0d0a661a082c713ed0a2e320864f037d091e99b8e511c4902460379637038212b40378011048e024476e965b013a0ba49444247ac6e01bc67681c083d750d43d4409180de0704b1b809119d9060e2ad8d84822301bc0e097e101735f640f08ac681471d446b9409d80d61cda048c09d048e0e1c0379637038212b4048831100de0a6435a86a5052e02e4a8b96a925e601acb0d830108f90246009806f038258dc256809d00d6028c08881831f163decbf083c10d16047409681eb03ca3e1c7ac8ed12fb20e342d680912ec9060e03781c12c6e12b40358183024e0f020c1c06f038258dc256806b21825f8434590bd0b52285c39b411180de0704b1b809d25e6044446b8183057231e47449336830701bc0e0811111ae4bcc7178fd106c24cdc7b8411180de4bcc0e082c7057638a47d88e2b06c24cdc7b440a380de0e1c05180c3a6620a72051c06f0382091c03580b5026a04e406180a3040e5d32051c2470145030e04c8110814758dc05a8021014604e409a80a900d6030c088c5a306561cda061c10d098e13c40c140a380de07047bd8f8307763d6204ec0130716091c1c39637002201bc0e086470ca6193432d967f2d961e3400a80a9016a0084bf281bf11763c2435186db07e254d43bc88150222028c103892921f20654061809d098e04340c18f7b14223dda0c1c3c72182149c85d40a38d4601bc0e09637015201ac0c1810d026a544c05184c72e9a59148dd91cb0a4e3f120c1d63700d601bc0e085a9024a5d34525411180de5b2c323865b037e0704b1b80b5002a1e34b3f806b07c6151402982810306172c8a384c509da02640928a4b0516295c08883c087e3004c00888bb0d4658dc035806f03820c846fb8ae7104208ec2fb860504de140c478813514860d9c1e08a4a8717120c123c479070e01bc979963703820e2c12383f11cfe13521f8c1b9216a0ae415d95932d0d091e1c3838b00de11e4b1b81c11cfe3df41f881bb1eca42d41ab824687e301bc0e0963707a24cc41eb438b80de59fc22783f8870f58dc03781c1070e11e417b438780de4bccb1b81c1070e3df4a9483651eca06ec0dc838b07a219744ef8e49058238921e8ce471c9e388a1c5d63700de070487c96cb016a00841c583c70fee43021e3c06f03820b04873900f077707341c6c06b0cf6311a1c5c7f71f150e1e03781c12c6e0da61b482b9058e47241b1919486d30d04bea836305763ec21a0cfff05763f0a17bd53b2762432486c8fdf06c63dfa16bd53d23150abeb64950e851701bc0e09637206a3d84160901a824b0a2c092857b0b0237aa145cdfd0516161c6ef427d8822362a101d0ff05823e4a100d1491f5107fe2988cf3218907c6979890d2d96251a0bac01325824dd4b52402385ae0022008c1f1002228f413e883103e20044011899f07a609f40fe820329fa1e7c0f089c9040229049cb8407280d008e0f8801104fa1af4355802303fe1e9ca12841d2d7a28cc0ba8a410403501450f9213141d05d60ba944283ff20c413e402384fa20c40f88011139209f403e8448803f199430c840480335af45934011945a0e2c00883410ab2100c53a4011871609f41b481ed071a102c332820103fa07fc10180110772100c19f8a7922b6434c88e93e912de25dca90936711aa52a423b8fd504820aba008c38b04fa07b41c68011137e0eb44dc4011871605cc0f8827d06d207b41c686b90d66007cb0894fd0efa5af400880190f3e1e8c5334019840207fc8c4913f05ee49ea008c011075a006200fcce1070d0066b088a0a8023008c008801f00322874b088a08871b107420f8421084a0e34a1289be871b0d044ce8de714090e2e4ea81e704f90e1e0f7898086d320d413e43418f9207fc101845702fe0ed20ebc82d0812075a158c06b038509f613e8a6a85573dcca93904a84fb01ac10081fd2c7e55fc00441f180de070435e820103fa07fc355820304fa07c47d3950f05560e141b187a72afa444a0f8c27d03e211e40fe806f0382080400882032a1e28d419f83bf14610aae10081fd03fe080c7d3950f070a424484782a71eed09f60f8827d08f201bc0e086bd040207f400886ab04061e9ca9d950f2d6228d213ec1f100d601bc0e0827d14261af435587a70556286a13ec1f100d601bc0e086bd040207f435582032f860f741ef87a7273a543c13e82ab137207844ec42ab840207f43cf8831239e462415190fc84fb08040fe8a2913c229bc103879f21d20fdc857421faafe07020f8c06f03821ae410081fd0d561d6c15541a980260804a79410baa1a0832058c0072451027e14194ab04f90096009948f012a05540ac8d7a80374fa44b788c9086e)) (q (ReplayFast.packedGroup 6 0x142c66884930ea2514212fcde51c16209412f425daa1201fc12e8b391bf238045da8dff0cfa1ed41668c3b1c3e17a40a5816907924d52166c5ef1672377c6ff8689169a11fa12fc47f188225ac627425da8ae2ce46e3425b9be2382424987512459027e3768bc681134fa49af8a3880ff02241f1807e8113027c0448c8c813f027c03f83df0ab1027e044809f2992322204fc011013e02243448c8704b62f4cba28c6518d9096e009808908ca5c04be589b50f85027e009894b004a069a03fc4850026097403f801504b600440ac815500de0704bd68135052e017c04f8943018633b212ec0250026096c00893690a2a096c0dd815902b601bc0e080c32546151c98884b10c7a33b4b2d82f684b7004cace819d00fe06f4012801128a5087e037875e8217096c085825d04be3cc2085d3e321b902260378089047e0b34a8683df021601ac012821f03820d7439b84a10e7e43c43ad941508a2568a1aec013059a0224037823f2a1a0f7c085802508f2087c008868506ba207c40e87390bee17f49d2872b002601bc993927f004a01ac0e086772f965edc7d381ff09422fd42ac843503050d76008823f0c8e196ca0a97af032a0554494813506e65b12166c089021601ac1ef806f03820d7425687370ab2081c16686470fe229740c1833f1ef90b3603781c10112042c1ae84ad00d61cdc676802508f2087c11f881f059a1d144949299032a50521aec08907be042c037806b004a11e411f92f7042e250c95d8ef7042a1a3c25994a10d46207443987372f261d0210fc23f24a21ca2085c23f00de042c3948097043e24acb02421f847e042c037930d0891042e11f806f08ae042c044823f00de0d7449490cb0269042e11f806f0216087a048c3050471022624280130906004411f806f215a02440e0894b0cee030c67692f3121a151c9518135011213d42588243060a1b5214cc2992a51115eb5592f888a31a8c352829d002a08ea224c2c30381110609a815902aa0dca21dc2c916f9039624a80e5184510c668e8dae885f36e4740442d8dc24b4220dc06b0d0a36e43d4836786ce3a9a206d21521ba45947f0921b2422096409595b8880b567c5804401a18e46941aa919887f3437474a920c87e336e45be43c7878e393474f83631d210f1e1e38e4b1ca50f1e1aa836f1d2d0f06a0597df2d6d0eee061806b1b7249fc5be43b19d4e395c1aa8e9a86cf395c1b78ecc869f43bc1b7926e85af431c8d2836f239d0a9603584b8818701bc993927f018505ee32e91d70d0a1dea080ce571c6a0ae474740c3804a01bc33b810101864c9c0e084a121e20b5c0df4101818601bc993802511b61b94afd875b0e761cf403781c12c1619dc0bd953302020a9c80282a51ee90d365be97212cf90b5eb908b7c855f19cc93f85d8854b0dc41b282d684031374408417b8cee0446ae189e2820300e432e933725ae414a061c06f264e070493f811101860abc009806b004a01bc33b81c10402081c08887370d0a4c9c0a980110696570c96b834f2e424e746fb94d1267e4f7400b801d02f65bb4371974d278a33dc3bf810125420a94962862e854b01ac39b942d0cae37dc01297870ac61502061c06b01861cda100c06b0e6e030c088806f264e120c03581830e6e01bc0e0844b089e15641a5876d067e0a1c8514111802601ac39b806f264e49fc0a981c100225b6c46d86e52bf6003c3ad94d1271e0d3439c881f20a6113c0c182870ed9030eb23973681731a0c2d481251d79028e004841b2afd0096009806f038201ac0488743054a030cbf08025273a2b1c05183dd0906112c0f081e52fb23f3c9a587370172523cb37853d008606ecaca81552e4615fc47483b081734b4c1b385ad24dd028e06182a500de02443a196370382250c52980b8804b030c152806f01221d0cb1b81c1014600944a180b9ad820804bcd402580de009423c80c301221d0c02983e327e617e494381108147009423c806f03820a9403597e10122294c01083e30171009603781c1054a028c2ac833f01224b7403597e101861d0cb1b8011080e120c20e83bb050a294c9799319121a32f41ff844f089a233456380a703c20794bec8fcf004a2c9c35f88dd024a51d21ddc06f03820e2e8b0838d05520ad4b1d420187163eb410085bf1ecd0e2e15482b521490446152806b0221030e00982a50122004403781c1042e55ecabb800d001e021406197d885670e2c1c68357056641421c6d0551f410e2e83082a9056a0d5c7d840c3ac6e0244152806f2af655dc01f86e903820e2c83080c305663c121c5c06f2aee00fcabd81c10186061e0c3838b1e0a0b04769438b85520ad476a42a58026024403782a52af655dc00682170022003c042803f2c6e4bb41c58eeb00de070424182c7121a23c409a8a8e871701bc9769577007e085c3a181c108f209dc1ee826901860e2c1a040c380de55dc00680c287170b9c1888fef1f360fdc1c28d208623452415391b522223c5c8e082f302420c42173d14b22ee45c48828f0b22fa0b9c7d5431189b214ca152d63701220a94188838b00d601bc1c692dd03061564b60833f2f2647ca1c6c06b0e6e1f240a8438b86220a9403780912c6e01ac23c81f125ba112c39b431181220a94b1b8310870f0e1c8b0431180de56544a1853d0d8652ac03581830622060c39b806f0382) (q (ReplayFast.packedGroup 6 0x7740b2857504b601ac06b8591013e2f1c4048e0b0f3a380425a81c9298a187403781c10f52105c9648639205e323c2ac8107088e442204fc09f0b2d03465dc8b8b0cd21e742088a5f26be266a04fc14b0f6a1fac30e825b00de0704035879f082e19fc2d38559034e20245da80d12592202c5a8809f07ba57f20d3c1c9177237e43d480d1259240bc64387df020d059603a806f0382035c2cd8ba71bb620246e780cf8aa219a406740d780ea01bc0e086dd1be620241b58de50aa2033e9b2814b082e2d2205fce131b161fac2ba806f038206ac0ee8bc5101238242d88669019e37642cd85951be237fc05f8308819f2024704806f038210443f58611140e19a4315843d0fd64db4239896f1bfe4d9ca3e8a391be1020e3da867d00ea11fc0b28a5f162e25c42c8978d11c101d611b81a7177e12bc06785e9188e059403a806f0382119470781a31bd636140d580831a1a0d0c21c88cd10fe073c06680d71bfa176c2c98cf72655020e11b8075095e119470781a31bd619dc04181a7177e033c2ac806f14d618fc21983251a361edc1ee949c886713fc3e48685002a00340d980e30a2a124c9f781350fe21514ab04325819e15643e484af089601d403781c1103a5b2c2504237834e12bc06785e92ab101d60d380cf095e17a4aac81a7177e12bc06785590e6e01bc0e08d850822001c2f48c4702ca383c1e9879f004a112c3e4881d0cb61884a0a814b046e0f74644837f116a21d40c7806900ea24ac6e9423788961f2440e87f10c8e009452e865b0ca637dc34280c32dfe591c11b85db046250c20d3c1a70e6e033c2ac84af2d46380c6c2939d188e069c708901d12be4dc452f8e0e834f12bc06792c50ab1033e2ad84af00de07042038d85067e15fc6868433050e0ffc46588bd019e2efcaa88e0e819f12bc6c2806f0382069c595857f1a1a033c6238287064a0cfc1c08ca502e6380c82c87a30acd15fe2578d8507020b742bf8bbf26ba54b22bfc4af1b0a069c53581852246380c0b69558834f0e04257807f177e156c0128d852246380c0d3952c8ab7156c1c0952d1b09156e2578465035e546c6f5895d000e4b52257c4af0ab236bc70784031b0912be6d785d5095e501470841b588da06d2257c55b177e201c6dc8d851b5e15fc25785590772178c707457f8bca2cac2bf8dae8bcb36bc2ea855b177e201c6dc81af095e339a2adcdaf1b0a201c6dc8a6b03be52b431f8c470ab206bc0bf855b02ea50d22adc55b1b5d175662384891c1d15fe0f18c468acf4504b73914c8ab707a459544af9b0a1fbca12841d1b5e584468684af2286075c70744afa84a10740b98a6b2d5a13842678dfd1bd656846e9406d9f6e12bc036455180de07042ac8417077e022a0dac4cf03690b9e15382e6889b01bcbf1844d2e6d1316003924684bb01bc0e082bb1ec9069e00884c48107097416680828027004c0d3454f8026210a2a6c0131f91039e00980e6836b004c0da432d80260cb22a5c0130f6114f600987688a67004c3a645318026573a28ec0132985021600980848a23004c984450b802622ea27bc01315e913d6009942089c7004ca4d44e180265f2a26ec0132f91133e0099480898b004cb6e44bb802659c225cc0131bf5124e0099452891f004c594448d802627d2245c01311d903ae00980ea88fb004cb52447780263602237c0130e3911b6009948c88af004ca68445180264da21aec01327490d4e009938e8607004c966427d80264aaa097c0130d81009e0098026810709f412d807f06060e0441284f706a618841e484070116020c1ae84568107004c1c0801104b6289cb6e812f010635f2181c27d104a0d4c203845106ba0c0c22bc621104a19dc12d806f03820f4c3cf878307ea5f749d3894f083a2fbc796876526ce0c6c31a82291d3a346c701445180262094008825b00fe4e74b6e84f72fba3512166c25d04fa20ac166830380de07041ae83030941112600980110f52173ca52430380260d4c008867704b601fc03781c10e864e241f185430a8e1674328864b0cb21454a0a89430a7a010c35186a725620c0c04f9599004e5a94262813f00a618bc3058483088e1f321f1c06f0e8657eca8680c3264e0abc029435d8cee01bc979835d0e86236c2a3435d80de07041ae96d109590d760098677002201fc03781c1002a003400e945302c216d425681012f6e4c9cbf2435380de0704a8d81b309c206f4b92884e859b097413e806f0382097e3da825e84fb004c12d827d00fe29cc16696dd27290b3603f825b04fa2f0cb79806f038236242088e070e6e4fea13ec27d002601fc5c78677137e20c430c806f0382138c3cf927d16fe257c4b3939d118e029c4818b4b0686177c5b68575021204ec09c8bbd01d25b8c4eb427d83c2004c418807f0022313cb6e939d0f5231843cf92812439097612d807f04ba37bc13e8c3917664e746a087b9039635da13ec25b1bde01fc0f08bb284bb0974310825b04fa0b34619939d144e34ec68183c90f5d0b3631083d30fae35c213ec06f03821ed412e825f8fd6105c1a9425d80fe2eba12dc7fd28ae17bc344825b185a376c6ec8dbf104a11fa12dd50900d6515c2f7972f04ba01bc0e0875f04fa096a12ec25d0aea32fa12ec06f03821a24a8485ef0ffa097c12e807f06d61e741668df3175e1ed44129478859b) (ReplayFast.packedGroup 6 0x367a063c7790e7215d4149806b00de187c35380cf0dc2140406381250132025c16483ef0699187e3bc8739002201ac037835d0a6658942be861f183e01d40f2860524a22c0a30fc06f0ef20044299857d0a160c5c03585a70aea01d461d858103da2aac4a080b68afb01ac21885a700ea30b42be8c3a8c3b01bc1644501819e1404063461180d630cc2d38d9c8c1b01ac55485a71601134626882a48c132e4454281ef1749181e84e903b06ca424a302c07503c202da2f5c29d037d17a61dc83cf18011796114831c8bc70e5c18e40ebad1603aa2edc4072e2917560ad8e708033006454045b1a27e427c1b1911c8b4f079c2c74095812a09422c7c06b00e90c8622f83208aaf19a49a7454b906201f2270c5210a8d133e22881be89734cc4083444b852e151a030c15f0b6a11f429e80610a9505e60bc813488235afc593440f8f325af426844098f325af45fa437f904e1cb49f443019ade151a166cfad23920ad47e142b1a2820d0415a8fb083671b2418041639faa3dd41b29004821341948cc8365239d02de0b1806f173204245a380b70fb22f1a0b1c109168e058c035807503662e642f48b8b24262f120d9c7ad02c704245a387fd005e058c2088b8a82db07bc03a416380de104c5cc410982121dcc5cc4109971604242ac946f1789042603780b7178e112c3e48bc5056201d45c5841102120f740a88b5102961e7c93e88b706fd04260b18a8f016e2f1c158858f08ca1c445c58677178a01d430c86650f921a144d8816d0186176c3cf927d12ce029c481868d0aea186c08484b9177105b6158858f08ca1c440d98b8a82c7079403a816302da1564158c0b7178e50b4143c65b0c8e0ac20b6c9591789058e0f18b98816f05b45cc8163016e2d1a0d1c1e700e9058e5c5816d17320b3441781af0346074c0b1817f0ab21efc9f48971117a4a4a0d1c1a3175e0b340b68b99105e10943f78409176a155c5b480ed050d1026166816d173203bc14341a383460b363fe8074834706bc0d18559011605b45cc882f0fde1024a0a814b29c5068e0b68b99105e201c1c087bf27d225c445e81a2850f07bc54741a3a52607bc0b18ce1151d05b640380710cca209c0378b8b0822068c2ac93e912de4d9c9a788c9086e26c43d194b7067e2ee45a383ff02da0a1c5b441a3a73a068c5a341b380de1044a8d95fd03662da40b2828722dd068e5e28807016e2e6403886892932068c0f28071059a2a3a05bcbc508ca20b40f1807d151d022e0458075299254245dc408b900e02dc5318bb902ee209c2078c41273a58446d481ef164e138426796ad01163822207ce09091236a403f9662816f16c44038177002212ec34496a31b725af47e786e70c4e056c33a85b51ce252cc3c5840f0d0e06bca419611016d103eb51840f02ee004425d86890baa166c00f85a68bab5af43cc904712ca245cb518689175a566c9e883b729b64a0a207c40f082635722d8c5b11732007c5e245b1a73a2d1c5c5843d075a2f122d3c1e71899166e6cf81a31b690a861508ee881470a840514009954e00222cac2a10f6d01be037800882a70a840a9457f85424c9a2b4c2a126dd14c629880088acf0a8477b455b8542596a2a8c2a12b2915161509318836f06dc00444cd854254d225ac2a11db90f5e15083d6895f0a849c3447f85422432239c2a110e1111615096d088730a844a1443385421d8210bc2a1042d0f6615096ca87a70a84b3f436b85421d22192c2a1119d0c26150957685b70a8499e42d385425c92168c2a12c110b3e150871e85970a84a86429d854255ea14dc2a128510a5e15092f2852b1d54004429385a20022107c20f0011096e1509316846f0a8494c4215859e00220e0c2cb0011069e14a8008831f0a4c0044169854208520b2c2a1052d041e150829c81af0a8414d40d185b60022067c757001102fe1698008810701c43b58082813f5f445bb80088117382c6e78de51a1213346fc408380e201d4041809f011601f43fe8c4e813f36d4a6487fd0e11022e045807d29921ff45a3408b8f6a515c2f7807d01161ff46168c1f186a0f64b2e408baa121ff4620408396062ccc59894c90f6a2a3c1ec8b312f56542470f87e3164d01c603a806f0382096c0388b3304662cc40418a8f1012033c593408380ea2cc40418763164e1ed4489408380ea022c94e8b0f16621fac03781c100d615d42c88b1f096a1ff4555844515ae027c57c862100ea01ac208843d1d52020a04fc62100de0704223855915f24ecc2088eae811701d45988b1708fe02263fe8aaa80e301d403894c90c0e1ff40ee892280e301d4338809f00e202249d68b47178e17a470f8b8b029615a2044cc4d275e2f12038c06f038201c40458c4d1c2637c42f480891b15022e037807103821ff45638c4f186a0f4c335806f03821dc462087630aea1e0c3cf8839129d01c694e80711bb230b46ed85e91c3e052c2b48d6a80e34a740388cbf0aea164405f87fd189e30ec1e9806f03820344620808b08223042068c0710c3e03442ac87eb0ce201bc31185970f6e052c3c1879f2592212c8a98bd30e1a1d9c9e28bf081a305a41e4859702961f3c0c740bf8c3e0614338825b00de07040358c4d1c2637fc2f482fd096a362c2088e191325027e0ee8075013e1d8c34b806f03822f140688bc6813f072403a80bf08fe))))) (q (q (q (ReplayFast.packedGroup 6 0x16a4b7880fd01ee0b24008845126620aaa043c0b9144a01bc05c80f10526004403582c9010e1b644ab89dd2dd60044b5b8441055502e60788293002201ac03780e901725c2c16483f1080a0aac0cc819510de0a041159621026a038c2284405ae165af205cc0e9012e03c40d08215052601ac03784ed05920fc420281b902be055c05c862507d20b142f240b98cea01ac16480112e921a1405c84f306e61792202c06b080913ce03582c908be0e2433a94651d6e234a276c06f052600240d080f12dd601acb5b82c9099701ac03782ab0296127e20d84cb093e2cec5a191211689127e0f6849e8997132c59e43f1ae162df21f2c39707c903a604b821501d20c7418f80f100d601bc164970b052601bc5be839707e103a6078829300d601bc074840585920faeb8582aa86ff14041bf85a718de4484631437f979e44845e540e986fe01ac16280f105260044037840501c603a423e82c92dd65adc1f544cf893e07b4265cc05087e306a24fc06b187e10fc607441b80d6169c20d81e11ab6369c30a85da883701ac5c08b950bba2e5a202c1b92dd601ac2d4868302825adc16483eb87de2df21bfc01100d605540ac83730a9a16a204bc95701e20854149806b00de1ce4ac792af0dc61b84164809729aa0c5c16285651a9604cc3bd837f09960fac1f8c3e716f90fae3e483b4812f563c37080f103420a4c035806f012e0cf43bc85a30b522df41f383e9013604d219ec29300de0fe2155c2ab0679025eac786e101e20684149806f07d60aacac786e10e72255cb75806b0372025c1f8877b0fea1a0c2af933727de5934764813509a10faeac786e10e72255cb75833d012e1dec3fa8e9b1d32157c99b40978372255c03586850f921de42d185a9028204d4276803d012e13e40b085bb07d50cf6869833d23f10fe61c4845f24b243ac1b191e0858b5cec2d640f19026002410a829300de01acb7589572e424b5ca1a94f907f210b46de8db92cfa0e4418c831b0e721dec078856505890fe60358455071e36e4b85967c87674964875837921010dfe18d8d832b1d06860d096eb2c220d2a162c06b1b723fdc8df926f024e4b4a0d0c2c500120a4c1ba837e82931a1cb0883e90ae63a8c1d5408f81e603e400881732c2211440a481a1033e023c28743ab9d022df4b6c933686ff03fc076806b0b5243bc8f683632e1649ba1bac06b0c390b1603782930d0e50640d7948325720b1422c85ff00d636e41f483f11d021b840dd9340869b43bc842836123d90cf61bc9070811f023c1f341db80d601bc5808af7151a2b945978829295901160d78044828319d43129748801300242c740c78a1e14f2004c1db0b4e031c0f78aab0012031c035812503b6004433b81af03da02dc022d48301f203cc2674009801215d402280ff0ade31dc2b840458282076c2d380c70012011476d88a1154505060ed85a7018e00242ba80110282163c2c3833d256e52bc94f80fd0c8a19640f68a7b2e7a06fa19ec58f0af2161c0ed85a7018e15d43a58407154a13f40f68a891bce584420d837f15c505060ed85a7018e00242ba821500d601bc19e834d0b0a15ec6158dc5028203fc6b483ab1bae0c7ca418453174a52b469a434d818e076c035833d0b4e00242ba821500de18345868577163a2bdc4a980ff09e60c7ca41882908a63544546433d8b4e161c2bc858316162a8407f948303da2a120edc06f00d600240638105827e0414ac3413f80ea161c581410580ea041476d8d9e820b190c58140c78b1e00242ba806f03b6031c2c185790aea04142d38c2d2dae30ea082c5830aea4a34b6b8d96818f15d40ed8139002201ac03780f10afa031c60f8105186a13fc928833c818f01bc078857d00d6169c1a692510c09002603580c7076601bc6dc837507f21ddc2ba82930022101428985310cee1504b69813f26f2169c00481bf035e011655585891859002633b8513008a4af40ab854d001254ac2b6413f8b7219dc289801125422954980849f062a03f42a6827d23ae1e443ca878d16fa06fc09f8155076a3182202c7651b3e01ac6dc85750e96169c20288a10a0a30e2202c5750f6603fca4181ed2a0d0dd61fc806f018e0ecc2ba806b1b720dd430887b301fe2c5409496fc86eb01bc2ba83b300d6031c6dc84070eca1d2c2c08db31ac20dd460e9753101e25bc9b386350f3e36c21bac3752e0a10122c0c51300d636e42c080ff035e59922c0c5a70eca1d2c0358407181e312cb798425101e25bc9b386350f3e31221fcc06b00ea0ecc06387650aea1d2c035840700de161c6dc96f7278e257c9b896d307f1141620387eb278e257c9b8880f181210940ed8af089fb302c0ed8af288372c8c0ed8c3c8767031c1d9841a89e701ac62581db165d106e39c89570ef50ece06387390ef61abc3fa83b287f32c0c57c977916650ece063806b00ea1ce43bd87050eca08543a5806f07f20c5c1d9841b0b022c0c599848d803e2cc220dcda51c02007c6ff43f980d601d46dc84070632107467f96f70cca20044af9371101e1c921d9c215018e1ce4528877b0e0a1c0c37c870100d601bc6dc851b0aea0a4c076857d2666174420d813b0c5a17e4263806f013213cc1d983ef0ae6090c1fc441b81d2004427e8505093e026404b837307de16ec20d848d0a6d14060358bd10b4e31c21a6c075251a) (ReplayFast.packedGroup 6 0x33c14a809701da038c29c853b0a6a023c01e81952c9a06e400481610b7a0b241f483ef0a220ba411f821d266e1fd43578b4f27124ac407e4009812e03b40478195010e038c29a8295019e0024149806f01be040c44583e881bf050c035806f1b7205240ab814b00de03da047c08701c614e40788fcf01da025c078819901be03a404380e30a6a14ec29c8295042a0a4c008806b00de023c0aa8159008a5d1c12881910a6216e40e885ab0a06180499b87f12db236e41fc41d182b20554a2a854d2d1611420c8c01100d612f42d584c10a9a521a047c293042a037c07683e500de021c0788097019e004417483bb0332023c1f0800902aa05641b9822a81e303b403783e901d203b4149806f0659037e076806f01be0fbc14980e901be03c449480ed012e06440cc806f010e033c14a80e3020614e4004801107ce08b4298877b0b721f140e8422d80de1ddc99984bd0966290c69b82c4843b395c6a48eb883a31a0c2d941038a6a004434293810eea0d4c2dc933681e303b404b819901c6021c14a80cf002201bc18987050a6222fc2dc86830ac60b541f340df81d2038c0768097010e0a540678293002201ac037874f05020c4c38283150a6216e4078819903220b240ec80df117e1a0c2b1860b0f261e2c19e40f181da01bc1f44041815a0104430885d110e1524779869b051d03a6043806f019e0a5404b80ed01d2038c10a810303a203c41f2932283a314e499987a929724cec2ce827106363f3c035822d07d103c604380cf052a038c037809701da03a4081806b1b72002410a8293002203c41f483ef077609c418d84530996055c0af8373169d03c6149806f010e03b403580cf052a025c0748db901c6040c29c8009042a06540cc84b301e20f841dd8723011e1bfc12282c483433a6c72b83631d99040e37c830f0ef503c6076806f07ce09c404380cf052a025c0748199042a0c7418d808f08bd03a6008868505d24c8c1f383e902b606640c887a92eaa1e5c251846f0df5038e0768097010e0a540678009042a0a4c008806b00de03c433b81b901d2040c342835d05d2038c22493330f524a5499083e88207146c0358db9017243bc7fb917b237e3aecb6c803502ce475c999877b24d903a6043851b00120854149806b00de03a46dc90ef1fee45ec8df81a124d103a604b808701e203b4067801100de0ba407487970f52056c1f440e98022021c067829506ba19dc078809700120a4c03793811036195c2a080e90b9e5ada078c097028603b40438295019e085400886770372570cb9093232ee21abc3ca83e523ae22fa076c097010e146c00482dd042a0a4c03780f10206074497880ec83a3074486a919d1fb2457c0d0920e83a307447c390bd21da049c23882630006087419841d186aa464c7e6915523ce068616c86ca82f701ac6dc834f21de4844978835523d9040e0438097052a0024149806b00de14d40818db902f603b45be417ba8164bc40bd4103810e14d404b8295019e0a4c03781b9002201ac174850b264610ec34283c1102e1352078c097010e06e414a80cf052601bc081940b25e203c429a817b0d0a52cc059417b80d636e41d883aa81e301bc081809725e20024149806b01e236e48f690ef06aa4842078c097010e040c037915d281606e433b8295019e1a1493f86af0f1a475c32e817b002201ac40d88bf0a660c5c078417b9ffa1ea2081c087012e0024149806f01da01ac21d40ed837201acae1972126461e546de8db906ce0d3c059c53b251d025e035806f0592021c14a80cf042a0a4c008806f080a14ec29a81d1063e4cb4b3e80970d5e16e43ca80b3137605ea059c39105d20e3cbe04097810e101429d8539019e01bc149821500120a540e8831f265a1764b3e801100d614c48cf87010e0a1be43bb87030632025c34380ed0b560d2c1c980b307de1104049860b0b76143a059c0110089025e1a585d900d60e4c04b80b307de06843a740b3833e04cc08180b3037d025e220819b012d110603583ef0c5e13e43a7431f8a7614e4008806b1d020aac3d386af0f161ea42e985f90c4e0fbc1f482e904521dec1da8593045b114c5a740978502025a0e8c087080a14d429d8539019e0854149806f045a3a04155973528161e9c3c6865d00d61ea483585d32b2e189c1f783e904520eec3a7831b03a20682116c087080a14d429d8539042a0a4c037822d0d5e16e43ca878f0f26206cb3e83e508820c6c18f805f10e60fa413780492c262c9432e444188be1a1cb19422d810e033c10a8293002201bc29887a72cfa0f948cf822d0635101604380cf00120a4c877908506f20d84937932d23d90fc60358db887cb0e441c7831a845b08b41f3434f869e48421e3cf0120c90f06008835d0dad0eee2f1831e81fb04cc18f831d0bca03f422f432d8e9e0fba162c06b18ea0dfa115c06b0f5213446dc96df06fd06860998b4e81fb0d74196881a81e304e45a7408780de0a4c00480f1010e5c2c07440f780d6127a074c06b01c70b2464a40b980d636e464a409792520dfa043d6eb01e20a4c035806f01724abc39d873d010e0b2474081b907761a1499b83c1078d021e04380b9012e085403780e3063e0c7413883e481c702e4b85806f010e03c40d08009052601ac16284ef05925a14265408781724abc39e809701e20a4c035806f010e)) (q (ReplayFast.packedGroup 6 0xf7413b8479103a039c79680eb01ae0ac48a480ed0622452a076c2b5040614ac782838516e903ae07594e701da0aa40c394991f5d03b61a08f9b070a1562075c2c105cd039ea92855904020cfc15892211f95035e184803f1daa0a747b48029001a085c2908fb9090e3efc36796bb0d6a1e1c3c78fb103f60d5c09e8fb304ee09a47de8f9501ce013c37a82dd01ae3e7c3998289108903a613a856681cf442c2908ed51a9a3ee205ec1b902fe58440e98f49017a4cda072c79b0011038e8f0908106ae482206fc17f0289033e1d095e68173134c364937c80e7048c060406580ca2a52031c5830af2309a024c06301ca125421085a717e500f60a7803b807641741b1906280770d8486740098526012401e837507d619dca24806f05260dd401e80490012519415586e124fe52cc3c5881d084500261498049007a0dd4155940b2e6a01cc004801100de00ecb85927f0f520d3433b878b20d602e432c81af0a82116c2be85c9094e0e6430584c304f902e601e829300920dd40f582aa809300f4039837500120a4c03795c300924edc05c838f233e1174aab86af0f261e54b75839f103502e602483b3017250941f4839303a902e602483d5072a02e40df40498cb606c40d789bb028e5dc41ca881d009102e63238675103a10b4024c049076611a40728062816757947794093a33e2982024d0c720ca0de48e7403b807601ca020d0c7239e0d8c8cc403d80920104991803d029601cc1ba80090526004403781950332024c0da813b07aa116c87591e106c6496401dc03b2e15024e1ba800900d601bc3d49793239e40148fc84a9024e2c9c20c9562809300f43a5806f009202dc035808f83da01d2032c5a715650106020803d00de0194bcb82a503de4b4a032c073011e0f84037829306ea00f403287a9008208540359189239e43f480280ad024e00d45a780c102fe4a1c430885d072e221c2a4913f021e56da047c06f00120dd401e87a900825e4c10891ce8103048478d4061ab860182032c7a9047e0fbc0ca97932dbd010601e81bb0372052c0398375052601ac03787a9008205540a183ef00ca04ec64a809901421ecc047843080cb16ec14983750f52068499f80730aea00ec2659341280a05e40778518808300f43d4806f00d606e40a5807306ea0a4cb24813b026a15d401d80652dd65c840d0804102b20fbc07b817f01de4a1c2d1839b072e024c27580619d3239541b18ec8808300440b083e101ce0dfa01ec07306ea0854149801100de056c0af815707d20fbc03080cf007a02e406f84ff00760104059813b071e02042248c9481bf1a140ab815f037201acb75970b0282168cb9080b3192902e627180ea807b0044037815b00e60fa403080cf07de055c0af837500120a4c23080df00825c2cb7597210022033c0ab815f037606e403581a102825d2405985f7017200f42d184e30269010611f806f00e60dd410a82930022146c27f803b016604ec87791bf1fee45ec13791330081037e008806f02b601cc1f48061019e055c0af81bb03720a4c2fc860307260604ba484ff0076112405980b8819f05fc0ba406180e601bc0ad83e900d6055c0af800905260044067940502fe4a1c95c851d07360e3c3c080611a4602e408281250ba2023e047807480c30044b8585cb1e3e06dc03040cf80de0ca2059c0110aea15f427181388143106c2678b46811f07b430d408782b21144bd084f480e70dd40048215052601bc047867500e6021c04b8b7d0f1649fa04bc7932e41023e1ba821505261ea4b3e8b7d05ae0d9c0dc95c32e421e54bc996eb0a6e48748c490fd24ce401428d8255014101ce035867500e6021c0dc808f16fa0b5c1b397210f2a4fbc35796eb0a7e18cc29a9759069e10342388430811f19d404381b90b6a0044370970b296649fc99685cb0c660ec4a0d93ef0166206c28a817b00c215f2043d67d1d025bb4996407380e659f4835970a80e719d4312886d00e61e9c52e8b7c80e7056c33a862510da16d403580112dd6174487b84ff29660ec499b851500c22d3a024cda91aba02dc3f684070f4619a40394041806a010201dc5390a360854149806b00de0b2402487a900ca021cbc99267231243f480281f5015a00ec74a88831112131c2a49305034a031493d810d29e2552a043d0c71f8a453c05091ba80cb1ea403582c9047e0fbc1f38065218e473c1bc836320ca46640ca87c680cb1ea4bc9823f21fa5b7c12c972924e90126037806b059214ec29c851b00120a4c2de80490be63a3c72b821d123e095c120823f266638847458e62809316d4037806b059214ec29c80090526012411f83ef0c4e174c03281950489012629c806f00923f3c1f7404980de14d429d8539019e0a4c04385d9055e174c83594b30c4e5534acb83e9002201ac0d78b4f091e0124140822f0925021e0ab85b50b7a01bc03582c90a6a14ec29c80cf0a360854149801102b64cdc1f494b3123e17d42fb85f9010e0d4c11887cb102e1c2c13d808f1a9242c47c890fb213e4c7477c40878a7214ec06794b3123e17e42fb85d100de056c1f485bd00d60b2414a851b0012085414980110fea1abc70d87952eb200f41408397250e18c40438d49011f3b648dd917924ca059c7f940878f3e43f201ec15b04de0ed4230817505f9002610a8293002201ac03780870a36) (q (ReplayFast.packedGroup 6 0x2c9a079cb030b4e2a740798a9a83eb10242d3979683e31ab43579427020d07ae1bc82ba83c325540114077805601da039c02b00e507560f881d50582078482f41d583aa3d6a0c3c6770a8d039eb22818701ce40040fb82bf20063fb41678cbd01ae3d8c7f88521200a07d40f582ed1fe6096c35386df2d363fec7ea83591fc203a41348edf1a9a3e720c3c2c1057a0a9c923918501ae49e40c380432ca6059a0c3c2c1057a491c290926301ae49e4153918504b61b1c35386df2d3649cc8fa8359243203a41348f55030e44f20fbd64501ce400439782bf1fda035c29090051fe61b3424381f5047e07ac12d86a70dbe5a6c7fd8fd50dde07ec1ac87891fc2243c35082750f42236408f8ede83d7010c0f541f58d8e10e40f5d65302c507860f0837106ae465a0f0d06306b241720edc6730b29075e8b083872c760aa4b59838c83ab07547e983571fbd07561b883651f8d07460358db90555073e2d38b02839702dc03a860503da307a065c0cb1035071e1e88246838b4bf449a4135826a23c40a4c1490b4e041209dc269144503de035814b169e094409d81570aea03da0d8c7a90b9a16d478f9331076e043c0d8806f004a02143478547024a192c1eb41b1a662043c0c887a900d6004416483e907de057c0ab9611036212b4011818f08fa56645a741b18022442c1288b4e807300e415682a3054e388a05fc67100d61a040e186550cb602fc30b81b0836f1074b3583d4817f02fc64580d0836301ac33881c30362165ca648161002f01ac00b41b5825a053a0a0c1410cb9027e13595f0802f49c433692c3038e004423b80150ac2005cb8c88090c464b9c04f820d0bf6503424782512e1d06ce035842e8357171cafb88d08323056c3d4417d83de12320bac2970991044608883d682cf47d41b2908a82cb456c82d83652311052600c8b06820b006455740f981f210a461084351a5503fe353964281f310a46af40d581aa01bc07c817500a610e42cb40f981f201ac06840f9843e01bc337806b27ce17c42fb80f90dca03fc143881c81ff01bc342844f02ca041207cd34305421fcc40d40f388062ab2069c1df016d03363d484628037016413e401981a6101c0cc867d029200643f7801b087a06acafa866503c229fc079895f12ce21e49b880a72882203c2f685e10bce1d940e785df121603342a985750a1215bc571401b8292006c07c8a7f01a607b456e806f04be2ba207cc14900362a6c00c80d3284a10741d68ae8803700642038199295a4fa4afa896f0c6e4d9c00d8a7b01e7101c0c8899a803700640cc80f30036006421b8199295a06cc069401b80361e6a079c06f03320064a56817d00de00640cc93e912ea029c20395f50c6e10dc0a480d30022201c0b994252906117407f80f901e61144b4081671642562c5884167875a034a00cc167150200640da8a9c8033052456d8443003106d6a12841d0033059c0a48adb01a6101c0cc948912de4d9c82387990f4600620b3c0d3030a07b4576816700dd05260da814915da034c00f8afa836b052406981b5036e1ed40e541b781a607b458241b582921e6c00480d30cca06640be8177036a2c9c3d492d30c1e4074890927912ce15d448185c1092214940db9287083a0eb42a18b18836f034c03585c7075a4a0a0dac17d01a601ac203977527a2103c94183b7280d05f60698a91003e2a0a07ad67501e905269ce806f02922c9cb5180d302ce05f421e81e103670eb4548417d81a629ec12f8aac82cf034c540825f15f50526069939d080e066430797dd0f46155c4af896526e2245c0a4816702fa10f4349417d953a2b449ec8afa82cf10740be843d15022bec2aa8167156105f653d8aad0aaa059c54a41498b7a1ea43d18199080e155c4af9371118e4e74037944315f62ab41a18ad9088e4962069c06b080e06640698149164e1e8c2ab895f26e22bdc3cd93e915ca4e745548a5f165905260358149151a06640698af70f3652b4572939d155210f41fa8b2c829301ac0cc86750c4e056c0a4935915ee2aa4a5b96a315c905260ad94370c19034e03588070332101c0378b0115ee10940a48ae503b61efc23d95f5164e18dc06996bc829301ac037860d035e2bdc5808425080e22e459693bd07ea05245938a8d02fa28320ccc8070465064680e841082330b8c7c48119009a21ac44e41878242053a0c0c1f703f207ec880417b98c24e740bd417f86462c0a0bdcbf5054a07841a240718d1201c20bcc1791ff23f6c3ea8ffa82f3184c3e9949682eb15a4037416586d60f4c994816481eb20b407a4167904a0c9a0a7c0310365052621281d6828b20943c141418f2a5f9209cc6750fd104966768022821f0b6c0044105aafe02fa081c2a9075d03f612681c481a30b0c06840f1a56e1a448fd40ef8ab20ef405b40eba0b60d5c8ad40d78a420a743d4962d0be619d437494b326625bbcb3980d701d60edc1eb82c708661e6c1db83e3058d035e06b874b01d60a7437496ef056503b67ea83571ee903ae042879a81cf3ebc1549000814b17dc9f64085842e0294042829d286a014a052c0a522c2035e184800d0971029637480a50cee4cc43ae40a58bd60216042857f2d750216184800f001a085c14e81fd0f3602143cd83090c92196405281470cb600fc290821700d60a7437481af26621eec11b916104d2) (ReplayFast.packedGroup 6 0x47849cc96e70089010601e801d001a01bc0208059ad060fa48d284692411011600681c100de0ecc99183f88083199401e85a7001a01bc0ae8041008a4f54608404592ca245ca58855880831994006806f01f100f601e858f001a0024037806b1b6a166c6ae861924fa19944b380a70d1a15d4a078543093a347201ec58f003a003403787a92f2e473c802803d284a36d460f854b024e2c0a01ec00d00de067a00ec03d001a0704037806b05921ea4030801d008a06e40dd804106ce2df403680bd0746063c1858455010e04d2020c00d038201ac03782c9007a1ea400e8045029601841cb838f0b62068402080bd0042028487e83e1048201941bf857514410116b3e838f0555007601e87a900d6003403782c90382052402282ab0692467c1a8801d0d4e1ad43ca8793221e0a7c065830b03660c82022c00d00de07040a483e718c201840dc81bb264606840229791016a1202022c15902aa06540dd800d00de00441858045012a09e40e7403d801a0704037806b014a0c34182803d1116116416480a902b6057c0ab83e90ae601640eb40a980d6003403782c90cea070431d881b0fe20d2c73883e91d0100f6006806f014a00f4185867503820164022813504f60fbc4c485d4808b004402284532ee5029633a85b5001a07040378f49016602a422e8461035e02f49f7806d014902a6006806f01663d2433a85b50b7a09fc05d81af1a7a12049f7806d015202d43f89483001a0704004806f00d60b241f485730292100481192191fc21e9c373811300fe483205dc00d00de01ac05d815b039502ee035800d00de0b242da867501663d2413f93a10cb601b43f881c100120aac73887a70dce01d405b818703da166a059c6870d0a1182052d70903a101fe01b893525fe030201ac035016501b67a48111090219743f8942680435e5c2d38bf4802b1ea48ae83ef2caa0f9c7e7817709ce3caa006c79b0042087c878806b0cee5cdc222801d016a01b423c844d037e06c400a800d2ada59241ef807f11e24b4c08288dd2c3e4962006c015004243c410f8677088a0034b0c806b0b6a1cdc080857f02e90056010844500da43c410f8677037e5cdc0d884790022142c2ad86e3014a11340069619016a005402080bb020e43ac80881cd2f61041e15c968e81773f5415c90d2814b11e41ef96f52ada133405293f2802b0084b9b806d08f201ac0c180110a161b6435190f1043e19dc0df8445001a586400e80150ab20cfc05d80532c9208ec494974c8177008410f86770e7e0a5cb9b806d08f211cc008850b0dc61b642ad86a721e206fc0d8814b088a0034b0c80b50152146c2de93f30bee537c410852f099a043405d820b020e46447d895bd0935041e15c8fd31f2e3d742e28f6e8177402c868909321661714866406d81860086036802108f202ec22384b505ee07542908147004902ee14d854505ed01b614b87a9266216d433a8237020e23fc00e92ef00da09149f787f104560092036c0d71cfe06c41454021817606ec01081e10049008605d848300420a5c035806d095a0a640f583691efa071c1ec83d3016a07c40e6866702f61e7c83f417b80220f7c0bd82e9004a12940a341f1a0123d64160900e83d70a5c008806b096a5c840f8855b07ba115c3ca89b5040e071a05dc4830176148499a81f92d82014a05dc28b29f20a6412e81eb06ca0f447be84b501760f7c33a817a83c30a5c27041cf839e2aaa0a4cb7d264659f207fc427160503ce33a806f002201ac0a483e902b6189c9f896bd09ba18ec07f94b3103a206c22d82c9062e09e4079414980de00441f883e902b6189c9f884dd0712117c401814883af004403591a5242a3f848928b4f0e260dcc811403d80220704182830b031e00f40ab815f08fa056c29e845f0486004403583ef03ae2d3a01ec30b060a07041f885bd002206cc22f8243071e0e641e381e1030a12ec1f0808b029200f41978db684875364121803c8367520c229977303665b9cb3e424780861632122c1072db20a5c994407181aa01c2032c06b00ca14040f787468473472c7e291bb229e08b601b80ad052214ac34f422b8cae1a3ca7c83250f55087601f8308842b04742c5420588fe01ba0fad485253a4c420a3c06f0376112a0a0c18d016d031e9688147286900f65e985a718e500ee01e803b0c0e09340634111ab86050201dc03b04b20904088400bad8e5aec00586af0471078603581ca833f02dc6ae843f1b5103e600485a70bd2101c07c8c1320fe4dfc4af8965118e22cc1ff837b050a0814011415d8f325af40fa405d82ee16d40ad86751f9e4f4431384bb148e05741f0819f00ba13a20ebc4f72f69065e1c3838b22c2075c1ac82c105990446826911906ca44e207bc8770b4e2f545e540c7a1e641141b290cc81770a5c088405980d601bc1648197042a00241d88b7d0db64ab478f967329661ea47e793370b96008c0ab815f00de00447a480bb018e11f402c80f6832f08540dd800900de0044035932325e2025cb9095c30f2a0dd41b381972d7a008c0f080bd08fa122c5a796890e4d065e10a97210f2a570c04b92f1264606ec0dc83670cba085c7a480bb010e34944c44087802227bc0cb8086842f00240114215842a0dd4b3e42159e820dd474042118d9e14ac101c753260e000a100c02503f319dc18041f78b7e)))) (q (q (ReplayFast.packedGroup 6 0x131c081851b25c102060028081029600140068087229e3c6c8e591c5222a02b4045802b01822184448822707020cfcb954087847e001400680871e1a3c0c7aa82df26363452043c23f001a00ac043918524e644f4056804f0dea0b7c9924087805600340439181013644ea043c6cd005608fc002800d00ca441c12984c709624b8403cc0f30a360e0404f800280cb1b34056873301822184432893110921d4c3cf851b0e32131c97040458032003c12395fb000a011403c80651e8e46ec92f92630242099405a95b92bda09a49328fbb206501e600780192bf6091c02280051dbe40047fd8fc504ca04b4af680791ec609a48e383e71f763fc48ed96f501ed019600280650103049c0404065801e0064afd8247008a02b400280651e36472c5cf91c480cb003c00c95fb048e01140568037018221742a4886110aa4bf436980430296001404a81a51eaa49cc93b84d9023e099403d85bd00f206140b080a11bc24e8a022c005001a46147868faf22f214ac0908086801f00641db8799000a00343cd8009016606bca1b9491290a011404980df06fa1a9c94381d300ca5dc41c791c7001e0bec2c6823f00f246147868faf22f202ee0f9918080f3002400280b50da601e476f80b99f3a053c7fd40798012001405680370182218442a80951eaa49cc89e84d900f102d67a391351fe6498c015809b9a2a02b42d7404580321e6c0599437292252143cc81630212049c00481670d9a1e640848163001a059404d852b008a0d948f240b38f3e01ac0ae8630815f001479883571e4902a6906835723c9029690a835723e1027e4d98226811702b401585af0521019e057811880ab3f8479881232349008610f8d4300a5006e002800d1e1a0ad47aa4005803600140068e311c663ebc7f08021007e54047e280991ff6098c004900100463e7413596c702f23232011c6c50e66098c16f86f50166516c08195ef051a245428681ad00ce19acb3c4021800a006c7f08f9106de0db41aa90051eea4bc47ea401b8116001401180550036016488588630d4e40140b183ef0336024c2eb8020803700140458f751f220de480280550046006a00cc00d003101560068054811700340ca802307de015603780e90941008e00682750033128410b4005801a001400c8216803700441f787a9033616d4b21867512c650d4145878b00350066002800d09410016006803f2a02026400480050ff25b1c43186a30d8601540568019021a029439980690422026c92f925b026640ccaae808b226a11c4234809f115a008c92783130775029608680ad239649cc9318c7d006e49ac060813310ba4c1481b85491152557417181a5227a0cdc93b88ad08d20c4c92b40958a56026a034d1cf23761e8c03f401980aa02b401f80050ff21b0c43196c701320024a808019239649cc93c9263012a00dc05c80c124d6218442e92fd00d2131c24c85bd25a501a628f84ab227a40dc1268938803301540028863007e5b1c04c80090032473c06d91bb006e01a497d401980aa00fc04c80050ff21b0c093809b0a560014431803f2d8e499c04c812700de0044035879f00322c1494185071575026e3998202812b049c8e5408b9f120b8c44c4055807e001443196c701320024006918500aa46248bc8087001a049c8a74087800601a643087a30389001601f809900125404034800d047e09d41358023010e460473c8e7b230a453c002910680ab003401f80990012461428d85290a5645ecada9178800b1b1437a812708e20cec45388a51262224442f87150e2e0efc3ed87d1285600040028055096e031448385290a56137a043c275004609ac11f803f01320024a80808b238a44548e586f50e66021c36280950ea624dc49d893d25b624c49828715077e50ac00092fa81333acc00e408b81160b7c1538009015a09d4011823f2a0201ac05292730e261bd481b80b3051e069434d92770136146c04c925b026615942d284c70e2e24b448a92db115602a2059c89b0a92224445180a984460ee4199409b8dea026c199898b114e0efc498806681370f3c1dc947b00cd0266004806f00d6146c98995b50132026c93580b7079a04fa052c08b05be0a9c13a802304d608fca8080871a2a226c44f85491122212445183330772088c34c80952b51022e153800904ea008c135823f2a0244ec89e86c50e66021c04a8753109222ac04540958e660ad428d8529262656d42639269226e03f48df408b824e11c419d4087aa020ad411f826b010e46ec92f91350d8a345416f889b0a9224c44518067079e0cca043c2b50e661b3c1f94023801a46948b282a70012008c90c803f2a02485404387f910c61a8c906821305be0b747459124810f48643628733047e09ac89286f501fa040c263851b26265a32036cf7506e23f8200cc0190f3e2cd2032c1271fc204b476f805984ea1a72020c009001a49e48c490050082499a022c009001a422c7ba908320b601063998127042100f61b891a4803b003407391cb0f823f12006c00d00de01ac164801d007a0104a128045001a01bc02c4045803a476c020c041007a169c00e804524b211a48e740458f3e3132020c58f008200f400e87a90cea01143e4881d0fe21754030c1ed016d011601e80410b1e1ea42de85a703da022c6274041807a169c00e806b00822ff4607841f067e) (q (ReplayFast.packedGroup 6 0xcc02f96c700525aec3c78065001a019c03b8e7d002901960068181229e419406d91bb222a466405692fb090e013c09e928a808b017c004800d047e09dc0328033005601e48a780db222a011497d4079801a048c03b9107227644d40568b9e80ef0024006806722f206d48c0406780560b7c0334033801200140068f0d1dda3c6c781818905be00cca27406584ee083c02f86e9000a00340328f0d1dda3c6c7818f510e660b7c01986c5289e03f428d811a80cb017c13b823f001a00ac032914f222a02b49a48045801a453c004886110ba22442a4804501020a4419f94952331019613b800d00ee44ec032918080ef048c11f805f001a1b1403b91071cbe3984056873300e6022c42e8865260a152442488a92bde1d4c19d91330a4614b43f6976b292a257c88e83fb121501de015820f000a094c263931300f2527a02ac00b0f3600640048023000a003476f8faf20023f147ce87330496015413b8ffb0d8a1bd40da80fd02063b947f940558f3600647e280051dbe002c7ce8e35001e008c02f8863002a3fcc0da8ffa8017003c011879b0032017c004800d04d20f9c00596bb07020e441cb82dd0f0e01547d790011eea3fc47ea873307ee04f41a3883f05190156011801904d20f9c007879b00be002c16e8397073a5d3c08b96c70052218c002805500ee0c540ec813480ab0024002800d1e1a01547aa4077801e008c3cd801900be09a400582dd2d8e00a44318009001a01dc73e9185229e45e400a8123017501de0568067239649dcbf5807280cf02b4af7944f113a036c982807280bf0024002800d23123d5c80291cf24f202b4039885d0a923e2468a81a5207244fc24b927a80ab0624a274049801a46040568ffa80471e6c0114035854e473a011c019001200d4007800d00460154076832b00ee021c091805f00920d5c8ad80ad00e621742a48d15034a4474b0191f68093021c004800d20b641c4024808b04da1bfc1fb930301c5017e130800906560034033835720b6017c8034067801a456c810805f8e66019c2d3856a80ab003c01a802300aa1b7c063405580120014006908d23123d5c8e7900524f2062c056807304c2218442e88550a9238f468a81a5207244fcb01927a80470024002800d00aa423476591891eae3b1c8e7900524ea49e41ab80ad00e6099c8fc885d004657b42a4913f207257bc8dc82e124b10156b77800d01da017c03b8263010e048c02a80e308ce0cec452885f00e603aa02ac08700be0024195807704c60034049835720b6390caf68055200d024e043805f00120cac03b8263001a456c74d95ed00aa4082043c005015e3bb202ac05f00ee098c004832b0d8a048c02a4077a0ca0d5c8cc4055801a01dc1ab905b00aa419203bc00d22b6466402ac73300aa021a02fc0a5210d0156056802b018221742a495ef05ba218442a808b00d6101c28d852b0a5a14a403b805f0016083c999823d00ea0e9c1d4899b00aa259c0c580a70cbe01ea03bc009000a01241418863015101568419085287a1394a424035801e0014006921d1e6245947508ea50f36002490c87331fc202b401a91a500aa01cc045885d10ca4c142a48849115234547c481a52bde4494811921b05ba0b847dd9603241208fc90a80cf0d8a475419d875307f60ff4bb5866b0a462fe201ac009243243743688e81001a45947f080ad000a3cc406381210db6042c01a400f8f36003a034c02720ca0a9c036404b80860262013c00d22ca0dc41b7835920b642c42a8915a801f003c002800d004e3c348b28faf06e20dbc1ac905b2162456c99181432c7a0e0494d823f229e063423880690096215c462809280d3025c991800d07420e941149175250e01a2013c00f001200140138f311dbe3d541b8836f06b202b43998eed1df23c94b1e823f1e36049c23895b105ba0b8416f8f43019e3c0a024d065211601948274027801e009c02440658e6601cc98a9542809300240248095015a00ac09080c110c2217442a854900ca012e09095c300320dc4127818d00ee38f4025804f202a398c82780430376050c181929b267102560248fe100da3f147ce824f264604b4238804f05be0e044d6404980923f841ac8fd480930024056802b02420304430885d10aa15240248065a34a449468a9218809304841278359031a44740278076804f00240078065012a1ccc0138fe100da3f14238826106b206ec09695c51faa29747b193232c7a025c3ca91b9045220748ed80491fe10256007921906e20d6484591f52646050cb1e809707424a6c11491db24ae01a640e804880cb003c3cc969316fa4c8c1d091db0165009e01580ad0032009c37895ee804f02b40078799001a004416e80651d1e3a348d2812106e20d64034906523325cac023886302865c8404b80cf045e08c494d80270d6a0be499b881d0a2e1e12032c2dd001e01cc17282e305c2218446180652bce033c1c0920908e209840c680938f3e0f6a032c06520460d64810406580e6218497e8847260a22a4091802b00ca47542388261067501961ac83652436483483b96031f761bac90a823f00c9021e8e18073815a01ca040cfc5239646dc05682f32bdd01160278221044e0b7c8e2400f8032003cafd801d0032003c12395fb0086003402286eb10c608fc13480811f5e40047fd8fc51f3a1ccc36680fd0dea) (ReplayFast.packedGroup 6 0x9c895801b1e7246b417880c92336023200dc1fd007e09ac0144003800a00ac0018f39235a15d4006801d003204b401c8007007600dc5598ab708d2079c0f69223152a02dca418139238e2c9c895860f0cc251d400d891b005a00c44884037800a00342ba8003005600e401d8f39235a04b401b403b800a001c79c91ad025a00649008377031a2c0405b819d1a72052c5939439160900e600280031e7200e4900818d299202da01cc00500063ce48d6812d0056003400c80391566532405b81df0ffa2a5201cc00500063ce48d6812d001a00de00e827704d248ec89582eb0aba053c96d922d1146011c375825b066900ae00280031e7246b40068019025a1314923848501aa06646aa8abc800700148d6801d0032000c232806f05a248ec015902b006e0d7c10a912a806f0014a6484c48057001400e803f03fa015c13e887b0989000e002820d000a46b4006801d00563f9c01c912b0dee00dc01d902b2b06044c055888f10be000a01dc005007e09d4b639245003212acb8384f909e2065491690790bae049c0fb4039800a00747f3803f235a003400c8eab1d5a09ac02d835f0a3e13ec31684c709e248ec91686c92bb224544558e59205606a40b88038806f00140158fe7235a00ec447885f006e40ac08980ab000500de002802b1fce00ec96d88a3235a0bac900800d006e4c7c9114037800a46b400c8036807700148d682eb0dee480400680191902575c911902b006f0c2c1bb812715a500ae002801d007e46b4168923b0dde00ac13a826b240244ac019902b006e491446f892d25b6320423f9222806f087400e4033800a007470a8895122a237c18492448057159c00e4003800a000c00e4023801a006455c40038182000c01b851b2b6a48b2006c005235a00740158f39001a48041318022801b001400e802b1e720164002801d001a40ac8d68fe7022600ac79c803300de442c922803f041a08fc00c86a30dbe48ecaae912b00b60d7c048851f032a488c0708469110900ce11f856680570014006902b235a3f9c089820d05e208fc00e804d04c20994125802b240248ec89586df0dfe0adc4758169000a41e4911823f0b8600348158fe7015600740fe8765003201bc01981a7025e00ec1c882fa807700149118019131e47640fd813d107a21a406c81c90356208c3cb4033800a505c0ec81b703550036002823f00663ce48d6800d041900e61838706806708fc0194035800a1312019c0050032219c262402981e22ad2013c05105fe53fa012c05105fe54e2011d501247500862ac84db00420f141e495cb06710086720871907863bfa00ec00501a1006e125804f05d6214200cc005003203448d6810d098a491ca8486890b3e168423a81f5245a020c06a80dc8033001465f84c4802b11a4911400f800a08d2006c00504960994895907b2475002e12483831f0900260de800580160064004806f000a035c2908025001a003c0fc868f0aa20054bc984790e62076a00cc009000a01bc06b8eb3059600840614015800a01bc06b800d0186065a007cfad059a0a9cb07400580160054004800d024a003c23c8019043e19dc002863b02a1001600784790afe49fc0a98019000a01ac029974d268a054400784790d0a17f43e4939918c200ec0c994a0803306ec0dc8685001e0014006806b001211e409280391f4e4cfc2578183021e15fc0ff97212a1e0fdc19f8363215615643e983df273a429a007c00f002b01bc004400f801a028c00680c30249002e04e8004801301ac1648005803200140378009076e02140074009800a01bc2908009053a0804061800480130024002806f001a0074169800b006a4622005c009000a01bc0138069054e00f2004c01900120014037800b001f007404c80210595002e004900500320014037804b00d9002600c800501ae01ba002c009000a002c76f812d1f8900260058009001e401478f8ff30322001476f8019002a05047f04015801e00240059005000a3b7c123813b0171002e00c800b01ca00240a5800f000a003420380151e1a3d5c00d80ad25e23c7c7928f4703123c6c3678127252e08b403f83fd0cfd00560908015004600240078a2310c601048e74023847e005400580e50012052c007800d080e008c9788f1f0052453c8cc91bb047202b4019852680530054004800f001608fc0118f1f005603940068029009e019c8bc852b0b6e1364001918110c2091c42a95d522c900a600a8009001e002c11f80231e3e003401480ad220e45e413685b709b20122014c0150012003c005823f00463c7c97880e50296001400684070052441c05a911d011616dc019c07f09ae0ff44d44029802a0024007800b047e008c78f813b04da00a49fa8527241900a600481910281008e0069189239e017c039921d260a11c4454833a802b039400e400b81ca00147aa91cb0012003c00681230032010cafd8099230a49e478f80731446498c430885d047e224442a8549001644f409d826d243249cc0c684d900f5002e02782df00450026002800d0f3600240058055002a3d548c291cb227a01cc16f824b009e218442e88910a92008e42d8224802b0154005800f00461e6c00c805f0012003402288632d8e5aec01980290f1e019409180771cc6441c89a8015015a2e7c89d40778f36002400c800b00aa003c011804510c6))) (q (ReplayFast.packedGroup 6 0x405f801b1b790046344800b8022002a009c031002602dca64816c802707a40184011882600c2006c0110d1253240068082802300440c28042802301d401380b7002a079c0088012802b00c401681e5001d004e0f381ef13aa310400980028023313c0b78c4c801b0434006400f8076000a006c003016e2bfc0ee8030800f003c0d7887b000e009c0204007835e21ec209800a800b077405b4003801a02dc5988007006a00142448a9d0006001401a848917fe2a6a003cb31000a53240248aa8800700d45988007000600d4244800502fa2aba006c04b0069001601a800d000a04dc00881ed02fa02dc00a800f16350056bba8b2702e60e0459883c52aaa47a4b2e814b00720022008c005002210ac00a9775016e0fd4598401588f62c9a008c7fd165d00160d78015280a00d400881ed106a05f405b8afd2b0a00145934011802200d200ac037002a013c05b4015806e5324572817d15d6003401b4011800e2cc2006c0031661001e0238489155206bca0288b915ee2cbc3b7880d08164ef44b88b27122e5dd40a280b6800700fc00194050022008a001c03f0826001c40c8061000600543d4800d08264b4c00e803d005e2c9c1e7801915b61ee48f487e714563b140a5852529222bc200cc61908061fb42ee9121004a052c33b803915be2b82008c1ed016e079c1e78015002200fc2098007280a017454e840915321ea493e8421003225a41f088d507962a5201fc4890111008e2448aa8802b014441b868903da079c00a80b7079e5844204804c802b1a24028883703da02dcad38413004600fcac292d30f520052028c46b1bce0182027c1ed0ffa2b92025c04b0ffa023a025c04b1555013654e8aa9155e186462e404b966201262448034808f1ff4a6482f4808b18a4004400d801a03fa021c00d03950106006859a807f003410c403d801a5e3a01dc00d00f900e60069680806f003456e4035801a2c0a019c00d1b4900c60068c1e805f003422d402d801a36d2014c00d1b5100860068d5c803f00346cf4009805200240108d6b185a37640168559083e007c05b94c92eea379c10d8dcf2a920824680401f804200a400f8c2c805b00240149405185900a6010802900575324069400194b61054000401f8ffa00ca004c01f00420024015802c8013007c01084bf003e293c010803518620024236802e805753245d581df0ffa30c2014c0310041007e00f88290041007e01b801f0ce21a54a64802100721644015848900522ea201cc01f0d1253241f69509004200a46178c07184a598461440378ffa007e010801f1bb100d60f380208053077c010c00d1b2d007e016817d005a079c010802902e65ab400f4021801a00b40f381ed1346182459f802102de2e8a019c1ed005900c60f3802d9ad200340168c2b1b2a12246ea402d801a36540168d3508063752016c02d280a375a016cdd5001a29246ca802d161a00cc6158021006100ce006802d161a3654b368dd4805b3754006802d1b2a00cc0f18c2a806700346ca977500633734aa480f4805b00346ca81e9174900ae617801f803e00ac615802d18521e7430c8833180e494c89089670aea018c481816b184900b600f802b185600b40f68b3e805b273400981ef154100a64e6816f185207b40be8013167d007e0158029005a007c6eb8031083a10ac8ed8d3480630fd45d2401f805200ac016801f005f07b45d5402daeea509420e802f005a20cc07d80051ad900be6e68dd71ad2102c9de402d803e3742014c02b106600a4016977506b600bc00780311a6634646978579224100c6007977510660f143dc84031ace1c3c6b1402f9ad234d4b188dcc805b00ac01694051a6a07b45b9402d880635a40f68b8280571ff461640018ea20002014c0291b8a00ac3fe8c26805700346c880291b8a53240ef8ba0805335940068d91106a00a46138dc90c3200ac0f78b0a805700345228d910042003c6e18dbb24a61e74b3089651b96245ca0287e11a6100a600681e71b21009e00682c88037191c32d801a801b01c40064005800a0332012c00510f9004e0028012804700140584021800a153a003c005000d00760029226803700140e14019800a481200ac005249900360378417001700140174003800a5b3a000c00b000a00d40008019248e000c119400b800a002c41992468017000400c8b30800703545814001800a46b40058005000646b40009243004e2d4c4498f38801704748154003800a3f9c09492348003008c0028001003246b400182f105ca0bbc0bf902b22d208149114003800a46b400c8ad7000a000c91a800b001a007400c8ab904d609a413682291e724804010923a80170014006912b235a008c0058f390e6a0054002801b225646b401182eb00320094013c005041900961858ad6803700148958023000648d4006902b004a02ac7f3400b800a44ac011801b235a0bac000801d003200fc16882752476480456b800b2446009c019902a804f0014185820c80170bac233800a804700148d680030261006e00291ad000648d4011812b1fcd00060028003246a3f9c09480050002006c8954001800a3f9c00691ad05d60cd445388a51122217c13980010de5006e8d68005003601bc00e8019041a0c1c56b82ef2446471c1bb8b02803700147f38003246a003400e8765003240ac0558553022a) (q (ReplayFast.packedGroup 2 0x2400a4001801200040168005001e000c01040058002532400240038ce24f9c34a9509008a002c00180290066053400f40038b3e000a005c59900050026000802b0346000601880010ab2004403a94c9189a03bc41987b90026000ca2b85ef001230d4b2e8017188100060058013000600c400685ef186a) (ReplayFast.packedGroup 0 0x1c000802700ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36958 : (runProg 6 (evenMask 217) (s36958,get4 s36958 0) p36958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 57] [40] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6711 := (m.poolC false [57, 63] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h56 h62 h70 h78 h88 h90 h93 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36958 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 Z3182 62),(R (R Z7033 u70 70) u128 128),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4366,Z7737,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1488,(R Z5255 u124 124),Z1488,Z1488⟩,⟨(R u107 Z2235 107),(R (R Z5849 u56 56) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z173,Z3471,(R Z7271 u128 128),Z173⟩,⟨(R Z1038 u88 88),(R Z4740 u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z5391,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6456 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z347,Z3712,Z7490,Z347⟩,⟨Z1168,Z4863,Z1168,Z1168⟩,⟨Z1886,(R (R Z5555 u56 56) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2612 113),Z6801,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4002,(R Z7626 u128 128),(R u107 Z558 107)⟩,⟨Z1360,(R Z5002 u93 93),Z1360,Z1360⟩,⟨Z2058,(R (R Z5740 u93 93) u124 124),Z2058,Z2058⟩,⟨(R Z2837 u120 120),(R Z6937 u70 70),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3262 u128 128),(R Z7127 u128 128),(R u65 Z30 65)⟩,⟨Z957,(R Z4518 u93 93),Z7770,Z957⟩,⟨Z1574,(R Z5274 u124 124),Z1574,Z1574⟩,⟨(R u43 Z2252 43),(R Z6028 u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z190,Z3543,(R Z7411 u88 88),Z190⟩,⟨Z1095,Z4775,Z1095,Z1095⟩,⟨Z1771,Z5447,Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R Z6565 u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3763,Z7523,(R u16 Z364 16)⟩,⟨(R Z1199 u88 88),(R Z4886 u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1950,(R (R (R Z5659 u56 56) u93 93) u120 120),Z1950,Z1950⟩,⟨(R (R Z2675 u120 120) u124 124),Z6835,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4084,(R Z7648 u88 88),(R Z614 u80 80)⟩,⟨Z1397,Z5022,Z1397,Z1397⟩,⟨Z2093,(R Z5765 u124 124),Z2093,Z2093⟩,⟨(R u26 Z2962 26),(R Z6960 u70 70),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,Z7192,(R u65 Z65 65)⟩,⟨Z990,Z4586,(R Z7790 u128 128),Z990⟩,⟨Z1590,(R (R Z5299 u56 56) u120 120),Z1590,Z1590⟩,⟨(R u109 Z2313 109),Z6227,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3579,(R Z7430 u88 88),(R Z268 u14 14)⟩,⟨Z1111,(R Z4802 u93 93),Z1111,Z1111⟩,⟨(R u107 Z1827 107),(R (R Z5477 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z6693,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3818,(R Z7567 u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1258 26),Z4929,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z1991 u70 70),Z5686,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2718 113),Z6857,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4192,(R Z7678 u88 88),(R (R u78 Z720 78) u80 80)⟩,⟨Z1418,(R Z5048 u124 124),Z1418,Z1418⟩,⟨Z2176,Z5795,Z2176,Z2176⟩,⟨(R u43 Z3019 43),(R (R Z6979 u70 70) u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,(R Z7234 u88 88),(R u65 Z127 65)⟩,⟨Z1006,(R (R Z4660 u56 56) u120 120),Z7828,Z1006⟩,⟨(R Z1622 u93 93),Z5362,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 Z2330 45),(R Z6399 u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z328,Z3642,Z7457,Z328⟩,⟨Z1150,Z4841,Z1150,Z1150⟩,⟨Z1862,(R Z5500 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2553 113),(R Z6736 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3874,Z7593,(R Z509 u90 90)⟩,⟨(R u26 Z1315 26),(R (R Z4962 u56 56) u120 120),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2026,(R Z5716 u93 93),Z2026,Z2026⟩,⟨(R Z2785 u126 126),(R Z6895 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z784 16),Z4294,(R Z7711 u128 128),(R u16 Z784 16)⟩,⟨Z1447,Z5217,Z1447,Z1447⟩,⟨(R u43 Z2213 43),Z5822,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3075,(R (R Z7000 u70 70) u128 128),Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3229,(R Z7070 u88 88),(R u1 Z18 1)⟩,⟨(R u26 Z897 26),(R (R Z4408 u56 56) u120 120),(R Z7747 u128 128),(R u26 Z897 26)⟩,⟨(R u26 Z1520 26),(R Z5260 u93 93),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2240 107),(R (R (R Z5857 u56 56) u120 120) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z178,Z3495,Z7288,Z178⟩,⟨Z1045,Z4744,Z1045,Z1045⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5408 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2435,(R Z6480 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z351,Z3719,(R Z7501 u88 88),Z351⟩,⟨Z1187,Z4868,Z1187,Z1187⟩,⟨Z1890,(R (R Z5573 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2617 113),Z6812,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4020,(R Z7632 u128 128),(R u16 Z577 16)⟩,⟨Z1382,(R Z5007 u93 93),Z1382,Z1382⟩,⟨Z2067,(R Z5746 u93 93),Z2067,Z2067⟩,⟨(R u49 Z2902 49),(R Z6941 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z35,(R u62 Z3268 62),Z7140,Z35⟩,⟨Z967,(R Z4534 u93 93),(R Z7775 u128 128),Z967⟩,⟨Z1578,Z5279,Z1578,Z1578⟩,⟨(R u107 Z2273 107),(R (R Z6054 u70 70) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z194,Z3550,Z7415,Z194⟩,⟨Z1099,Z4779,Z1099,Z1099⟩,⟨Z1777,Z5453,Z1777,Z1777⟩,⟨(R u113 Z2509 113),Z6569,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3773,Z7534,(R u16 Z368 16)⟩,⟨Z1207,(R Z4891 u124 124),Z1207,Z1207⟩,⟨Z1959,(R (R Z5668 u56 56) u120 120),Z1959,Z1959⟩,⟨(R (R Z2679 u120 120) u124 124),Z6841,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z618,Z4098,(R Z7654 u88 88),Z618⟩,⟨Z1404,(R Z5026 u124 124),Z1404,Z1404⟩,⟨(R Z2099 u120 120),(R (R Z5775 u56 56) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z6964 u70 70),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3328,Z7200,(R Z87 u70 70)⟩,⟨Z994,Z4602,Z7794,Z994⟩,⟨Z1604,(R Z5304 u124 124),Z1604,Z1604⟩,⟨(R u109 Z2317 109),(R Z6304 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3591,Z7434,(R Z272 u14 14)⟩,⟨Z1115,(R (R Z4809 u56 56) u120 120),Z1115,Z1115⟩,⟨Z1838,Z5483,Z1838,Z1838⟩,⟨(R u49 Z2525 49),(R Z6710 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3830,(R Z7571 u88 88),Z455⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z4934 u124 124),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R Z1995 u70 70),(R Z5695 u124 124),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2726 113),Z6869,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z724,Z4214,(R Z7683 u88 88),Z724⟩,⟨Z1423,(R Z5055 u124 124),Z1423,Z1423⟩,⟨Z2195,(R Z5799 u124 124),Z2195,Z2195⟩,⟨(R u107 Z3044 107),(R Z6983 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z141,Z3384,Z7239,Z141⟩,⟨Z1017,(R Z4684 u124 124),(R Z7836 u128 128),Z1017⟩,⟨(R u16 Z1633 16),(R Z5367 u93 93),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6410,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z332,Z3656,Z7466,Z332⟩,⟨Z1154,(R Z4846 u124 124),Z1154,Z1154⟩,⟨Z1867,(R Z5507 u124 124),Z1867,Z1867⟩,⟨(R u113 Z2557 113),Z6758,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3879,Z7601,(R u43 Z522 43)⟩,⟨(R u26 Z1319 26),(R (R Z4975 u56 56) u120 120),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2041,(R Z5720 u93 93),Z2041,Z2041⟩,⟨(R Z2809 u56 56),(R (R Z6905 u70 70) u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 Z794 16),Z4322,Z7719,(R u16 Z794 16)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5223,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),Z5827,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3105,(R Z7006 u70 70),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3236,(R Z7081 u128 128),(R u65 Z22 65)⟩,⟨Z922,Z4492,(R Z7758 u128 128),Z922⟩,⟨(R u62 Z1528 62),(R (R (R Z5264 u56 56) u93 93) u120 120),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u43 Z2244 43),(R (R Z5865 u56 56) u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z182,Z3501,(R Z7399 u88 88),Z182⟩,⟨Z1067,(R Z4748 u124 124),Z1067,Z1067⟩,⟨Z1731,Z5419,Z1731,Z1731⟩,⟨(R Z2483 u80 80),Z6494,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u16 Z355 16),Z3735,(R Z7508 u88 88),(R u16 Z355 16)⟩,⟨Z1191,(R Z4873 u124 124),Z1191,Z1191⟩,⟨(R u45 Z1905 45),Z5580,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2648,(R Z6820 u88 88),Z2648,Z2648⟩⟩,⟨⟨Z594,(R (R Z4036 u56 56) u120 120),(R Z7636 u88 88),Z594⟩,⟨Z1388,Z5012,Z1388,Z1388⟩,⟨Z2077,Z5754,Z2077,Z2077⟩,⟨(R u113 Z2930 113),(R (R Z6945 u70 70) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 Z3276 62),(R Z7144 u128 128),(R u1 Z39 1)⟩,⟨Z971,(R (R Z4542 u93 93) u124 124),(R Z7781 u128 128),Z971⟩,⟨Z1582,Z5284,Z1582,Z1582⟩,⟨(R u45 Z2297 45),(R (R Z6097 u70 70) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3564,(R Z7422 u128 128),(R u1 Z207 1)⟩,⟨Z1103,(R Z4788 u93 93),Z1103,Z1103⟩,⟨Z1781,(R (R (R Z5460 u56 56) u93 93) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R Z6599 u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3795,(R Z7538 u128 128),(R u16 Z373 16)⟩,⟨Z1222,(R (R (R Z4898 u56 56) u120 120) u124 124),Z1222,Z1222⟩,⟨Z1967,Z5673,Z1967,Z1967⟩,⟨(R u49 Z2687 49),(R Z6847 u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4106 u56 56) u120 120),(R Z7658 u88 88),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1410,(R Z5033 u124 124),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5780 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2999,(R (R Z6971 u70 70) u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,(R Z7215 u88 88),(R u1 Z100 1)⟩,⟨Z998,Z4624,Z7806,Z998⟩,⟨Z1608,(R Z5311 u124 124),Z1608,Z1608⟩,⟨(R u109 Z2322 109),Z6336,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z309,Z3613,Z7442,Z309⟩,⟨Z1139,(R Z4815 u93 93),Z1139,Z1139⟩,⟨Z1847,Z5489,Z1847,Z1847⟩,⟨(R u49 Z2529 49),(R Z6716 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u26 Z479 26),Z3860,Z7578,(R u26 Z479 26)⟩,⟨(R Z1306 u93 93),(R (R Z4948 u56 56) u120 120),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2003,Z5701,Z2003,Z2003⟩,⟨(R u62 Z2754 62),(R Z6877 u128 128),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z764,Z4224,Z7693,Z764⟩,⟨(R u26 Z1428 26),Z5203,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2202,Z5806,Z2202,Z2202⟩,⟨Z3061,(R Z6988 u70 70),Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z159,Z3433,(R Z7247 u128 128),Z159⟩,⟨Z1024,(R Z4700 u124 124),Z7844,Z1024⟩,⟨(R u16 Z1642 16),Z5377,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6430,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z336,Z3680,Z7479,Z336⟩,⟨Z1158,(R Z4851 u93 93),Z1158,Z1158⟩,⟨Z1876,(R Z5532 u93 93),Z1876,Z1876⟩,⟨(R u49 Z2577 49),(R Z6781 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3883,Z7608,(R u107 Z542 107)⟩,⟨(R u26 Z1323 26),Z4992,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2047,(R Z5727 u93 93),Z2047,Z2047⟩,⟨Z2828,(R Z6913 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4334,(R Z7726 u128 128),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1467,(R (R Z5231 u56 56) u120 120),Z1467,Z1467⟩,⟨(R u107 Z2226 107),(R (R (R Z5832 u56 56) u120 120) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),(R (R Z7015 u70 70) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3255,(R Z7109 u88 88),(R u65 Z26 65)⟩,⟨Z932,(R (R Z4500 u56 56) u120 120),(R Z7765 u128 128),Z932⟩,⟨(R u78 Z1559 78),Z5269,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2248 43),Z5993,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z186,Z3519,Z7406,Z186⟩,⟨(R Z1090 u93 93),Z4770,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1755,Z5430,Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z6530 u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z359,Z3758,Z7517,Z359⟩,⟨(R Z1195 u88 88),(R Z4880 u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1939,(R Z5654 u93 93),Z1939,Z1939⟩,⟨(R Z2653 u56 56),(R Z6827 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z607,Z4064,(R (R Z7642 u88 88) u128 128),Z607⟩,⟨Z1392,(R (R Z5017 u56 56) u120 120),Z1392,Z1392⟩,⟨Z2084,(R Z5758 u124 124),Z2084,Z2084⟩,⟨Z2946,(R Z6950 u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,(R Z7172 u128 128),(R u1 Z44 1)⟩,⟨Z985,(R (R Z4574 u56 56) u120 120),(R Z7786 u128 128),Z985⟩,⟨Z1586,Z5291,Z1586,Z1586⟩,⟨(R u45 Z2306 45),(R Z6124 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3572,(R Z7426 u88 88),(R u65 Z237 65)⟩,⟨Z1107,(R (R Z4795 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1807,Z5473,Z1807,Z1807⟩,⟨(R u113 Z2517 113),(R Z6652 u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3811,Z7559,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1226 u56 56),Z4925,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1981,Z5681,Z1981,Z1981⟩,⟨(R u113 Z2708 113),Z6852,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4110 u124 124),(R Z7669 u88 88),(R u78 Z703 78)⟩,⟨(R u26 Z1414 26),(R (R Z5043 u56 56) u120 120),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5787 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),(R (R Z6975 u70 70) u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,Z7225,(R u65 Z116 65)⟩,⟨Z1002,(R (R Z4636 u56 56) u120 120),(R Z7817 u128 128),Z1002⟩,⟨Z1618,(R Z5337 u124 124),Z1618,Z1618⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z321,Z3632,Z7449,Z321⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4823 u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1853,(R (R Z5495 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2549 113),(R Z6724 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3864,Z7586,(R u78 Z496 78)⟩,⟨(R u26 Z1311 26),(R Z4955 u93 93),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2018,(R Z5711 u93 93),Z2018,Z2018⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6886 u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4242 u124 124),Z7701,(R Z775 u80 80)⟩,⟨Z1432,(R Z5211 u93 93),Z1432,Z1432⟩,⟨Z2206,(R (R (R Z5811 u56 56) u120 120) u124 124),Z2206,Z2206⟩,⟨Z3070,(R Z6995 u70 70),Z3070,Z3070⟩⟩⟩,⟨⟨⟨Z164,Z3460,Z7261,Z164⟩,⟨Z1031,(R Z4726 u124 124),(R Z7851 u128 128),Z1031⟩,⟨Z1652,Z5382,Z1652,Z1652⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6445 u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z343,Z3694,(R Z7485 u128 128),Z343⟩,⟨Z1163,(R (R (R Z4855 u56 56) u93 93) u120 120),Z1163,Z1163⟩,⟨Z1881,(R Z5541 u93 93),Z1881,Z1881⟩,⟨(R u113 Z2602 113),(R Z6792 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3976,(R Z7617 u128 128),(R u107 Z551 107)⟩,⟨(R u26 Z1327 26),Z4997,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2051,(R Z5732 u93 93),Z2051,Z2051⟩,⟨Z2833,(R Z6933 u70 70),Z2833,Z2833⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4354 u56 56) u120 120),(R Z7732 u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1480,Z5249,Z1480,Z1480⟩,⟨(R u107 Z2230 107),(R (R Z5839 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3176 62),(R Z7029 u70 70),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 Z3183 62),(R (R Z7035 u70 70) u128 128),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4368,Z7738,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1489,Z5257,Z1489,Z1489⟩,⟨(R u107 Z2237 107),(R (R Z5853 u56 56) u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z174,Z3488,(R Z7277 u128 128),Z174⟩,⟨(R Z1040 u88 88),Z4741,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u128 128),(R (R Z5393 u56 56) u120 120),(R (R (R Z1676 u80 80) u88 88) u128 128),(R (R (R Z1676 u80 80) u88 88) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6460 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z348,Z3713,Z7492,Z348⟩,⟨Z1172,(R (R Z4864 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1887,Z5561,Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R Z6805 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z559,Z4010,Z7628,Z559⟩,⟨Z1365,(R Z5003 u93 93),Z1365,Z1365⟩,⟨Z2060,(R Z5742 u93 93),Z2060,Z2060⟩,⟨(R Z2838 u120 120),(R Z6938 u70 70),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3263,(R Z7136 u128 128),(R u65 Z31 65)⟩,⟨Z958,(R Z4520 u93 93),Z7772,Z958⟩,⟨Z1575,Z5276,Z1575,Z1575⟩,⟨(R u107 Z2269 107),(R Z6042 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z191,Z3545,Z7412,Z191⟩,⟨Z1096,Z4776,Z1096,Z1096⟩,⟨Z1772,Z5449,Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z6566 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z365,Z3765,Z7526,Z365⟩,⟨Z1203,Z4888,Z1203,Z1203⟩,⟨Z1953,(R (R Z5660 u93 93) u124 124),Z1953,Z1953⟩,⟨(R (R Z2676 u120 120) u124 124),Z6837,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z615,Z4086,(R Z7650 u88 88),Z615⟩,⟨Z1399,Z5023,Z1399,Z1399⟩,⟨(R Z2096 u120 120),Z5767,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z6961 u70 70),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3322,Z7193,(R u65 Z69 65)⟩,⟨Z991,Z4592,Z7791,Z991⟩,⟨Z1591,(R Z5300 u124 124),Z1591,Z1591⟩,⟨(R u109 Z2314 109),(R Z6232 u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3583,(R Z7431 u88 88),(R Z269 u14 14)⟩,⟨Z1112,Z4804,Z1112,Z1112⟩,⟨(R u107 Z1828 107),(R Z5478 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z6695,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3820,(R Z7568 u88 88),(R u65 Z440 65)⟩,⟨(R u26 Z1260 26),Z4931,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R Z1992 u70 70),(R (R Z5689 u56 56) u120 120),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2719 113),(R Z6862 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4194,(R Z7680 u88 88),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1419,Z5050,Z1419,Z1419⟩,⟨Z2177,Z5796,Z2177,Z2177⟩,⟨(R u107 Z3037 107),(R (R Z6980 u70 70) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3378,(R Z7236 u88 88),(R u65 Z128 65)⟩,⟨Z1007,(R (R Z4678 u56 56) u120 120),(R Z7829 u128 128),Z1007⟩,⟨(R Z1624 u93 93),(R Z5363 u93 93),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 Z2331 45),(R Z6400 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z329,Z3652,Z7459,Z329⟩,⟨Z1151,Z4842,Z1151,Z1151⟩,⟨Z1863,Z5502,Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z6739,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z512,Z3875,Z7595,Z512⟩,⟨(R u26 Z1316 26),(R Z4963 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2028,(R Z5717 u93 93),Z2028,Z2028⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6900 u70 70) u128 128),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4300 u56 56) u120 120),Z7714,(R u16 Z785 16)⟩,⟨Z1456,(R (R Z5218 u56 56) u120 120),Z1456,Z1456⟩,⟨(R u43 Z2214 43),Z5823,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3076,(R Z7002 u70 70),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3232,Z7071,(R u65 Z19 65)⟩,⟨(R u26 Z900 26),(R Z4410 u124 124),Z7752,(R u26 Z900 26)⟩,⟨(R u62 Z1523 62),(R Z5261 u93 93),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2241 107),(R (R Z5859 u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z179,Z3496,(R Z7289 u128 128),Z179⟩,⟨Z1063,Z4745,Z1063,Z1063⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5411,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u16 Z2455 16),(R Z6484 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z352,Z3722,(R Z7502 u88 88),Z352⟩,⟨Z1188,Z4869,Z1188,Z1188⟩,⟨(R u45 Z1892 45),(R Z5574 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,Z6814,Z2626,Z2626⟩⟩,⟨⟨Z579,Z4032,(R Z7633 u88 88),Z579⟩,⟨Z1383,(R (R (R Z5008 u56 56) u93 93) u120 120),Z1383,Z1383⟩,⟨(R Z2074 u56 56),(R (R (R (R Z5747 u56 56) u93 93) u120 120) u124 124),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u113 Z2921 113),(R Z6942 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3270,Z7141,(R u1 Z36 1)⟩,⟨Z968,(R Z4536 u93 93),Z7776,Z968⟩,⟨Z1579,Z5280,Z1579,Z1579⟩,⟨(R u107 Z2275 107),(R (R Z6056 u70 70) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3551,Z7418,(R u1 Z195 1)⟩,⟨Z1100,(R (R Z4780 u56 56) u120 120),Z1100,Z1100⟩,⟨Z1778,(R Z5455 u93 93),Z1778,Z1778⟩,⟨(R u113 Z2510 113),Z6586,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z369,Z3774,Z7535,Z369⟩,⟨Z1209,(R (R Z4894 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1962,(R Z5669 u124 124),Z1962,Z1962⟩,⟨(R (R Z2680 u120 120) u124 124),Z6842,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4100,(R Z7655 u88 88),(R u45 Z634 45)⟩,⟨Z1407,Z5028,Z1407,Z1407⟩,⟨(R Z2100 u120 120),(R Z5776 u124 124),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6967 u70 70),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3335,(R Z7201 u128 128),Z88⟩,⟨Z995,(R (R Z4608 u56 56) u120 120),(R Z7795 u128 128),Z995⟩,⟨Z1605,Z5306,Z1605,Z1605⟩,⟨(R u109 Z2319 109),Z6306,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3593,Z7435,(R Z273 u14 14)⟩,⟨Z1126,(R Z4810 u124 124),Z1126,Z1126⟩,⟨Z1840,(R (R Z5484 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u49 Z2526 49),(R Z6711 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3854,(R Z7574 u88 88),Z459⟩,⟨(R (R Z1302 u90 90) u93 93),Z4936,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z1996,Z5697,Z1996,Z1996⟩,⟨Z2734,Z6870,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z730 16),Z4216,(R (R Z7684 u88 88) u128 128),(R u16 Z730 16)⟩,⟨(R u26 Z1424 26),(R Z5197 u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2197,Z5801,Z2197,Z2197⟩,⟨(R u107 Z3045 107),(R Z6984 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z150,Z3388,Z7240,Z150⟩,⟨Z1018,(R (R Z4694 u56 56) u120 120),(R Z7839 u128 128),Z1018⟩,⟨Z1634,(R Z5368 u93 93),Z1634,Z1634⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6418,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z333,Z3671,(R Z7467 u128 128),Z333⟩,⟨Z1155,Z4848,Z1155,Z1155⟩,⟨Z1869,(R Z5521 u93 93),Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z6760,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3880,Z7602,(R u43 Z528 43)⟩,⟨(R u26 Z1320 26),(R Z4976 u124 124),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2043,(R (R (R Z5721 u56 56) u93 93) u120 120),Z2043,Z2043⟩,⟨(R Z2810 u56 56),(R Z6906 u70 70),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 Z795 16),Z4324,Z7721,(R u16 Z795 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5224 u93 93),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2223 43),(R (R Z5828 u56 56) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7007 u70 70),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3237,Z7086,(R u65 Z23 65)⟩,⟨Z925,Z4494,Z7761,Z925⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (R Z5265 u93 93) u124 124),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u43 Z2245 43),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z183,Z3505,Z7400,Z183⟩,⟨Z1071,Z4750,Z1071,Z1071⟩,⟨Z1742,(R Z5420 u93 93),Z1742,Z1742⟩,⟨(R (R Z2484 u80 80) u128 128),Z6520,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z356,Z3737,(R Z7510 u88 88),Z356⟩,⟨Z1192,Z4875,Z1192,Z1192⟩,⟨(R u109 Z1918 109),(R (R (R Z5581 u56 56) u120 120) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2649 u56 56),(R Z6823 u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z599,Z4048,(R Z7637 u88 88),Z599⟩,⟨Z1389,Z5013,Z1389,Z1389⟩,⟨Z2079,Z5755,Z2079,Z2079⟩,⟨(R u113 Z2934 113),(R Z6946 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u62 Z3277 62),(R Z7157 u128 128),(R u1 Z40 1)⟩,⟨Z979,Z4566,Z7782,Z979⟩,⟨Z1583,Z5287,Z1583,Z1583⟩,⟨(R u45 Z2299 45),(R (R Z6099 u70 70) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3566,(R Z7423 u88 88),(R u65 Z231 65)⟩,⟨Z1104,Z4789,Z1104,Z1104⟩,⟨Z1782,(R (R Z5461 u93 93) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R Z6600 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z386,Z3799,(R Z7545 u128 128),Z386⟩,⟨(R Z1223 u56 56),(R (R Z4900 u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1969,Z5674,Z1969,Z1969⟩,⟨(R u49 Z2688 49),Z6849,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4107 u56 56) u120 120),(R (R Z7659 u88 88) u128 128),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1411,Z5035,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5782,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3002 43),(R (R Z6972 u70 70) u88 88),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,Z7216,(R u1 Z101 1)⟩,⟨Z999,Z4628,Z7810,Z999⟩,⟨Z1615,(R (R Z5323 u56 56) u120 120),Z1615,Z1615⟩,⟨(R u109 Z2323 109),Z6342,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z310,Z3616,(R Z7443 u128 128),Z310⟩,⟨(R (R Z1142 u70 70) u88 88),Z4816,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1849,(R (R Z5490 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R Z6718 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z481 u14 14),Z3861,Z7580,(R Z481 u14 14)⟩,⟨(R u26 Z1308 26),(R Z4949 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2006,(R (R (R Z5702 u56 56) u120 120) u124 124),Z2006,Z2006⟩,⟨(R Z2757 u56 56),Z6879,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z772 u80 80),Z4236,Z7695,(R Z772 u80 80)⟩,⟨(R u26 Z1429 26),(R (R Z5204 u56 56) u120 120),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨Z2203,(R (R Z5807 u56 56) u120 120),Z2203,Z2203⟩,⟨Z3063,(R Z6990 u70 70),Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z160,Z3436,Z7253,Z160⟩,⟨Z1025,Z4706,(R Z7845 u128 128),Z1025⟩,⟨Z1643,(R (R Z5378 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u109 Z2360 109),Z6434,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z340,Z3683,Z7481,Z340⟩,⟨Z1159,(R Z4852 u93 93),Z1159,Z1159⟩,⟨Z1878,(R Z5536 u93 93),Z1878,Z1878⟩,⟨(R u49 Z2578 49),Z6786,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3884,Z7610,(R u107 Z545 107)⟩,⟨(R u26 Z1324 26),Z4993,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2048,(R (R (R Z5728 u56 56) u93 93) u120 120),Z2048,Z2048⟩,⟨Z2830,(R Z6915 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4336,Z7728,(R u16 (R Z799 u14 14) 16)⟩,⟨Z1468,Z5234,Z1468,Z1468⟩,⟨(R u107 Z2227 107),(R (R Z5834 u56 56) u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),(R (R Z7021 u70 70) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3258 u128 128),(R Z7112 u88 88),(R u65 Z27 65)⟩,⟨(R Z933 u90 90),(R Z4502 u124 124),(R Z7767 u128 128),(R Z933 u90 90)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z5271,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u43 Z2249 43),Z6006,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z187,Z3521,Z7407,Z187⟩,⟨Z1091,Z4772,Z1091,Z1091⟩,⟨Z1756,(R Z5443 u93 93),Z1756,Z1756⟩,⟨(R u49 Z2491 49),(R Z6532 u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z360,Z3759,Z7518,Z360⟩,⟨(R Z1196 u88 88),Z4882,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,(R Z5655 u93 93),Z1943,Z1943⟩,⟨(R Z2654 u56 56),(R (R Z6828 u88 88) u128 128),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z611,Z4065,(R Z7643 u88 88),Z611⟩,⟨Z1393,(R Z5018 u124 124),Z1393,Z1393⟩,⟨Z2086,Z5760,Z2086,Z2086⟩,⟨Z2949,(R Z6955 u70 70),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,Z7188,(R u1 Z45 1)⟩,⟨Z986,(R (R Z4576 u56 56) u120 120),Z7787,Z986⟩,⟨Z1587,(R (R Z5294 u56 56) u120 120),Z1587,Z1587⟩,⟨(R u45 Z2309 45),Z6140,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3574,(R Z7427 u88 88),(R u65 Z239 65)⟩,⟨Z1108,(R Z4796 u124 124),Z1108,Z1108⟩,⟨(R u107 Z1815 107),Z5474,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),(R Z6670 u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3813,(R Z7560 u128 128),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R Z1227 u56 56),(R Z4926 u93 93),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1983,Z5682,Z1983,Z1983⟩,⟨(R u113 Z2712 113),Z6853,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4111 u124 124),(R (R Z7672 u88 88) u128 128),(R u78 Z716 78)⟩,⟨(R u26 Z1415 26),(R Z5044 u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5789,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3011 43),(R (R Z6976 u70 70) u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,(R Z7226 u128 128),(R u65 Z117 65)⟩,⟨Z1003,Z4646,(R Z7822 u128 128),Z1003⟩,⟨(R Z1619 u93 93),Z5353,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 Z2327 109),(R Z6356 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z322,Z3635,Z7451,Z322⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4838 u93 93),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1856,(R Z5496 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R Z6725 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3866,(R Z7587 u128 128),(R u78 Z498 78)⟩,⟨(R u26 Z1312 26),Z4957,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2021,(R Z5712 u93 93),Z2021,Z2021⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6889 u70 70) u88 88),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z776,(R Z4244 u124 124),Z7703,Z776⟩,⟨Z1438,Z5213,Z1438,Z1438⟩,⟨(R u43 Z2210 43),(R (R Z5813 u56 56) u120 120),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3072,(R Z6996 u70 70),Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z166,Z3462,Z7263,Z166⟩,⟨Z1035,Z4734,(R Z7852 u128 128),Z1035⟩,⟨(R (R Z1672 u80 80) u88 88),Z5384,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6447 u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z344,Z3707,(R Z7487 u128 128),Z344⟩,⟨Z1164,(R (R Z4856 u93 93) u124 124),Z1164,Z1164⟩,⟨Z1882,Z5546,Z1882,Z1882⟩,⟨(R u113 Z2603 113),(R Z6794 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3984,(R Z7622 u128 128),(R u107 Z554 107)⟩,⟨(R u26 Z1329 26),(R (R Z4998 u56 56) u120 120),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2053,(R (R (R Z5734 u56 56) u93 93) u120 120),Z2053,Z2053⟩,⟨(R Z2834 u120 120),(R (R Z6934 u70 70) u88 88),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4356 u56 56) u120 120),Z7734,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1483,Z5252,Z1483,Z1483⟩,⟨(R u107 Z2232 107),(R Z5840 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3179 62),(R (R Z7030 u70 70) u128 128),(R u62 Z3179 62),(R u62 Z3179 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u62 Z3184 62),(R (R Z7036 u70 70) u128 128),(R u1 Z8 1)⟩,⟨Z883,Z4374,Z7739,Z883⟩,⟨Z1490,(R Z5258 u93 93),Z1490,Z1490⟩,⟨(R u107 Z2238 107),(R Z5854 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z175,Z3489,(R Z7282 u128 128),Z175⟩,⟨Z1042,Z4742,Z1042,Z1042⟩,⟨(R (R (R Z1677 u80 80) u88 88) u128 128),Z5403,(R (R (R Z1677 u80 80) u88 88) u128 128),(R (R (R Z1677 u80 80) u88 88) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6464 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z349,Z3715,Z7497,Z349⟩,⟨Z1185,(R Z4865 u124 124),Z1185,Z1185⟩,⟨Z1888,(R (R Z5562 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u113 Z2614 113),(R Z6806 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z565,Z4012,(R Z7629 u128 128),Z565⟩,⟨Z1371,(R Z5004 u93 93),Z1371,Z1371⟩,⟨Z2062,(R (R (R Z5743 u56 56) u93 93) u120 120),Z2062,Z2062⟩,⟨Z2839,(R Z6939 u70 70),Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 Z3265 62),Z7138,(R u65 Z32 65)⟩,⟨Z959,(R Z4524 u93 93),Z7773,Z959⟩,⟨Z1576,Z5277,Z1576,Z1576⟩,⟨(R u107 Z2270 107),(R Z6044 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z192,Z3546,Z7413,Z192⟩,⟨Z1097,Z4777,Z1097,Z1097⟩,⟨Z1774,(R (R Z5450 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R Z6567 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z366,Z3767,(R Z7530 u128 128),Z366⟩,⟨Z1204,Z4889,Z1204,Z1204⟩,⟨Z1955,(R Z5662 u93 93),Z1955,Z1955⟩,⟨(R Z2677 u120 120),(R Z6838 u128 128),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4088,(R (R Z7651 u88 88) u128 128),(R Z616 u80 80)⟩,⟨Z1400,Z5024,Z1400,Z1400⟩,⟨Z2097,(R (R Z5770 u56 56) u120 120),Z2097,Z2097⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6962 u70 70),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,Z7197,(R u65 Z70 65)⟩,⟨Z992,Z4594,Z7792,Z992⟩,⟨Z1592,Z5302,Z1592,Z1592⟩,⟨(R u109 Z2315 109),Z6298,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z270,Z3585,(R Z7432 u88 88),Z270⟩,⟨Z1113,Z4805,Z1113,Z1113⟩,⟨Z1833,Z5480,Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z6696,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R Z7569 u88 88),(R u65 Z446 65)⟩,⟨(R u26 Z1261 26),Z4932,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R Z1993 u70 70),Z5693,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2720 113),Z6863,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4196,(R (R Z7681 u88 88) u128 128),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1420,(R (R (R Z5051 u56 56) u120 120) u124 124),Z1420,Z1420⟩,⟨Z2178,Z5797,Z2178,Z2178⟩,⟨(R u107 Z3041 107),(R (R (R Z6981 u70 70) u88 88) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3380,(R (R Z7237 u88 88) u128 128),(R u65 Z130 65)⟩,⟨Z1008,(R (R Z4680 u56 56) u120 120),(R Z7831 u128 128),Z1008⟩,⟨Z1625,(R Z5364 u93 93),Z1625,Z1625⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6402 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z330,Z3653,(R Z7460 u128 128),Z330⟩,⟨Z1152,Z4844,Z1152,Z1152⟩,⟨Z1864,(R (R (R Z5503 u56 56) u120 120) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2555 113),Z6742,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3876,(R Z7596 u128 128),(R u43 Z519 43)⟩,⟨(R u26 Z1317 26),Z4965,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2032,(R Z5718 u93 93),Z2032,Z2032⟩,⟨Z2787,(R Z6902 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z786 16),(R Z4304 u124 124),(R Z7717 u128 128),(R u16 Z786 16)⟩,⟨(R Z1460 u90 90),(R Z5219 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2216 43),(R (R Z5824 u56 56) u120 120),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3077,(R Z7003 u70 70),Z3077,Z3077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3234,Z7073,(R u65 Z20 65)⟩,⟨Z906,Z4418,(R Z7753 u128 128),Z906⟩,⟨(R u26 Z1524 26),(R Z5262 u93 93),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨Z2242,(R Z5861 u124 124),Z2242,Z2242⟩⟩,⟨⟨Z180,Z3498,(R Z7292 u128 128),Z180⟩,⟨Z1064,Z4746,Z1064,Z1064⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2456,(R (R Z6490 u88 88) u128 128),Z2456,Z2456⟩⟩,⟨⟨Z353,Z3724,(R Z7503 u88 88),Z353⟩,⟨Z1189,Z4871,Z1189,Z1189⟩,⟨(R u45 Z1899 45),(R (R Z5577 u56 56) u120 120),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2628,(R Z6817 u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4033 u56 56) u120 120),(R Z7634 u88 88),(R u16 Z582 16)⟩,⟨Z1385,(R (R Z5009 u93 93) u124 124),Z1385,Z1385⟩,⟨(R Z2075 u56 56),(R (R (R Z5749 u56 56) u93 93) u120 120),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u113 Z2924 113),(R Z6943 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3271,Z7142,(R u1 Z37 1)⟩,⟨Z969,(R (R (R Z4538 u56 56) u93 93) u120 120),Z7778,Z969⟩,⟨Z1580,(R (R Z5281 u56 56) u120 120),Z1580,Z1580⟩,⟨(R u107 Z2277 107),(R Z6086 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3557,Z7419,(R u1 Z200 1)⟩,⟨Z1101,(R Z4781 u124 124),Z1101,Z1101⟩,⟨Z1779,(R Z5456 u93 93),Z1779,Z1779⟩,⟨(R u113 Z2511 113),Z6588,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3793,Z7536,(R u16 Z370 16)⟩,⟨Z1215,(R Z4895 u124 124),Z1215,Z1215⟩,⟨Z1963,Z5671,Z1963,Z1963⟩,⟨Z2681,Z6844,Z2681,Z2681⟩⟩,⟨⟨(R u45 Z638 45),Z4104,(R Z7656 u88 88),(R u45 Z638 45)⟩,⟨Z1408,Z5031,Z1408,Z1408⟩,⟨(R Z2101 u120 120),Z5778,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6969 u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3337,Z7210,(R u1 Z89 1)⟩,⟨Z996,(R Z4612 u124 124),(R Z7796 u128 128),Z996⟩,⟨Z1606,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1606,Z1606⟩,⟨(R u109 Z2320 109),Z6310,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z300,Z3595,Z7439,Z300⟩,⟨Z1128,Z4812,Z1128,Z1128⟩,⟨Z1841,(R Z5485 u124 124),Z1841,Z1841⟩,⟨(R u49 Z2527 49),(R Z6712 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u26 Z469 26),Z3858,(R Z7576 u88 88),(R u26 Z469 26)⟩,⟨(R Z1304 u90 90),Z4940,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1997,(R (R Z5698 u56 56) u120 120),Z1997,Z1997⟩,⟨(R u62 Z2742 62),Z6871,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u16 Z732 16),Z4218,(R (R Z7686 u88 88) u128 128),(R u16 Z732 16)⟩,⟨(R u26 Z1425 26),Z5198,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2200,Z5802,Z2200,Z2200⟩,⟨(R Z3047 u124 124),(R Z6986 u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z156,Z3415,Z7244,Z156⟩,⟨Z1019,(R (R Z4696 u56 56) u120 120),(R Z7841 u128 128),Z1019⟩,⟨(R u16 Z1637 16),(R (R (R Z5369 u56 56) u93 93) u120 120),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 Z2356 109),Z6422,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z334,Z3672,Z7474,Z334⟩,⟨Z1156,(R Z4849 u93 93),Z1156,Z1156⟩,⟨Z1870,Z5522,Z1870,Z1870⟩,⟨Z2574,(R Z6763 u128 128),Z2574,Z2574⟩⟩,⟨⟨(R u43 Z531 43),Z3881,Z7603,(R u43 Z531 43)⟩,⟨(R u26 Z1321 26),Z4978,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2044,(R Z5724 u93 93),Z2044,Z2044⟩,⟨(R Z2811 u56 56),(R Z6907 u70 70),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4326 u93 93),(R Z7722 u128 128),(R u16 Z796 16)⟩,⟨(R Z1464 u124 124),Z5225,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2224 43),(R Z5829 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7008 u70 70) u128 128),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3248,(R Z7094 u128 128),(R u65 Z24 65)⟩,⟨(R Z930 u90 90),Z4496,(R Z7762 u128 128),(R Z930 u90 90)⟩,⟨(R u62 Z1534 62),(R Z5267 u93 93),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u43 Z2246 43),Z5903,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z184,Z3506,Z7401,Z184⟩,⟨Z1072,Z4768,Z1072,Z1072⟩,⟨Z1745,Z5426,Z1745,Z1745⟩,⟨(R (R Z2485 u80 80) u128 128),Z6525,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z357,Z3739,(R (R Z7511 u88 88) u128 128),Z357⟩,⟨Z1193,Z4878,Z1193,Z1193⟩,⟨(R u109 Z1925 109),(R (R Z5583 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2650 u56 56),(R Z6824 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z605,Z4056,(R Z7639 u88 88),Z605⟩,⟨Z1390,Z5015,Z1390,Z1390⟩,⟨Z2080,Z5756,Z2080,Z2080⟩,⟨(R u113 Z2937 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u62 Z3280 62),Z7159,(R u1 Z41 1)⟩,⟨Z983,Z4568,Z7783,Z983⟩,⟨Z1584,(R (R Z5288 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u45 Z2300 45),(R (R Z6100 u70 70) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3569,(R Z7424 u88 88),(R u65 Z232 65)⟩,⟨Z1105,Z4792,Z1105,Z1105⟩,⟨(R u43 Z1789 43),(R Z5463 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),Z6620,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3800,(R Z7551 u128 128),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R Z1224 u56 56),(R Z4902 u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1972,Z5675,Z1972,Z1972⟩,⟨(R u49 Z2694 49),Z6850,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4108 u56 56) u120 120),(R Z7663 u88 88),(R u109 Z657 109)⟩,⟨Z1412,(R (R Z5038 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5783 u56 56) u120 120) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3005 43),(R (R Z6973 u70 70) u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3353,Z7217,(R u1 Z102 1)⟩,⟨Z1000,Z4630,(R Z7811 u128 128),Z1000⟩,⟨Z1616,Z5335,Z1616,Z1616⟩,⟨(R u109 Z2324 109),(R Z6346 u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z315,Z3619,Z7447,Z315⟩,⟨(R Z1143 u88 88),Z4821,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1850,Z5493,Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R (R Z6719 u70 70) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3862,Z7582,(R u78 Z486 78)⟩,⟨(R u26 Z1309 26),Z4952,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2012,(R (R Z5704 u56 56) u120 120),Z2012,Z2012⟩,⟨Z2770,(R Z6880 u128 128),Z2770,Z2770⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4238 u56 56) u120 120),(R Z7696 u128 128),(R Z773 u80 80)⟩,⟨Z1430,Z5207,Z1430,Z1430⟩,⟨Z2204,(R Z5808 u124 124),Z2204,Z2204⟩,⟨Z3065,(R (R Z6991 u70 70) u128 128),Z3065,Z3065⟩⟩⟩,⟨⟨⟨Z161,Z3437,Z7255,Z161⟩,⟨Z1029,(R (R (R Z4710 u56 56) u120 120) u124 124),(R Z7848 u128 128),Z1029⟩,⟨(R u16 Z1645 16),(R Z5379 u124 124),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6438,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z341,Z3684,(R Z7482 u128 128),Z341⟩,⟨Z1160,(R Z4853 u93 93),Z1160,Z1160⟩,⟨Z1879,(R Z5537 u93 93),Z1879,Z1879⟩,⟨(R u49 Z2579 49),Z6788,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3885,(R Z7611 u128 128),(R u107 Z547 107)⟩,⟨(R u26 Z1325 26),Z4994,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2049,(R (R Z5729 u93 93) u124 124),Z2049,Z2049⟩,⟨Z2831,(R (R Z6916 u70 70) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4348,(R Z7729 u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1471,(R Z5247 u93 93),Z1471,Z1471⟩,⟨(R u107 Z2228 107),(R Z5836 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7023 u70 70),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3260 u128 128),(R Z7114 u88 88),(R u65 Z28 65)⟩,⟨(R Z934 u90 90),Z4510,(R Z7768 u128 128),(R Z934 u90 90)⟩,⟨Z1572,Z5272,Z1572,Z1572⟩,⟨(R u43 Z2250 43),Z6008,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z188,Z3524,Z7409,Z188⟩,⟨(R Z1093 u93 93),(R Z4773 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1768,Z5445,Z1768,Z1768⟩,⟨(R u49 Z2495 49),Z6556,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3760,(R Z7521 u128 128),(R u16 Z361 16)⟩,⟨(R Z1197 u88 88),Z4884,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1944,(R Z5657 u93 93),Z1944,Z1944⟩,⟨Z2664,Z6831,Z2664,Z2664⟩⟩,⟨⟨(R Z612 u80 80),Z4074,(R Z7646 u88 88),(R Z612 u80 80)⟩,⟨Z1394,Z5020,Z1394,Z1394⟩,⟨Z2088,Z5763,Z2088,Z2088⟩,⟨(R u62 Z2958 62),(R (R Z6958 u70 70) u128 128),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,(R Z7190 u88 88),(R u65 Z63 65)⟩,⟨Z988,(R Z4578 u124 124),Z7788,Z988⟩,⟨Z1588,Z5297,Z1588,Z1588⟩,⟨(R u45 Z2311 45),Z6160,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z244 u70 70),Z3575,(R Z7428 u88 88),(R Z244 u70 70)⟩,⟨Z1109,Z4798,Z1109,Z1109⟩,⟨(R u107 Z1818 107),Z5475,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),(R Z6672 u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R Z7563 u128 128),(R u1 Z414 1)⟩,⟨Z1254,Z4927,Z1254,Z1254⟩,⟨Z1986,(R (R Z5683 u56 56) u120 120),Z1986,Z1986⟩,⟨(R u113 Z2713 113),Z6854,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4112 u124 124),(R Z7674 u88 88),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u26 Z1416 26),Z5046,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2155,Z5791,Z2155,Z2155⟩,⟨(R u43 Z3015 43),(R (R Z6977 u70 70) u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,(R Z7227 u88 88),(R u65 Z118 65)⟩,⟨Z1004,Z4648,Z7825,Z1004⟩,⟨(R Z1620 u93 93),Z5355,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 Z2328 109),Z6372,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z323,Z3639,(R Z7452 u128 128),Z323⟩,⟨Z1148,Z4839,Z1148,Z1148⟩,⟨Z1858,Z5498,Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R Z6727 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z500,Z3868,Z7589,Z500⟩,⟨(R u26 Z1313 26),Z4958,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2022,(R (R (R Z5713 u56 56) u93 93) u120 120),Z2022,Z2022⟩,⟨(R Z2783 u120 120),(R Z6890 u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z782 16),Z4268,(R Z7704 u128 128),(R u16 Z782 16)⟩,⟨Z1444,Z5214,Z1444,Z1444⟩,⟨(R u43 Z2211 43),(R Z5815 u124 124),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3073,(R Z6997 u70 70),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z167,Z3463,(R Z7264 u128 128),Z167⟩,⟨(R Z1036 u88 88),Z4736,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z5386 u56 56) u120 120),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6448 u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z345,Z3708,(R Z7488 u128 128),Z345⟩,⟨Z1166,(R Z4858 u93 93),Z1166,Z1166⟩,⟨Z1884,(R (R Z5547 u56 56) u120 120),Z1884,Z1884⟩,⟨(R u113 Z2604 113),Z6797,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3989,Z7623,(R u107 Z556 107)⟩,⟨(R u26 Z1330 26),(R Z4999 u124 124),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2054,(R Z5738 u93 93),Z2054,Z2054⟩,⟨(R Z2835 u120 120),(R Z6935 u70 70),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4358 u124 124),Z7735,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1484,Z5253,Z1484,Z1484⟩,⟨(R u107 Z2233 107),(R (R Z5843 u56 56) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3180 62),(R Z7031 u70 70),(R u62 Z3180 62),(R u62 Z3180 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3211,(R Z7052 u128 128),(R u1 Z11 1)⟩,⟨(R u26 Z894 26),Z4402,(R Z7740 u128 128),(R u26 Z894 26)⟩,⟨Z1519,(R Z5259 u93 93),Z1519,Z1519⟩,⟨(R u107 Z2239 107),Z5856,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z176,Z3491,(R Z7286 u128 128),Z176⟩,⟨Z1044,Z4743,Z1044,Z1044⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5404 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6478 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z350,Z3716,(R Z7500 u128 128),Z350⟩,⟨Z1186,Z4867,Z1186,Z1186⟩,⟨Z1889,Z5572,Z1889,Z1889⟩,⟨(R u113 Z2616 113),Z6809,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4016,(R Z7631 u128 128),(R u16 Z576 16)⟩,⟨Z1381,(R Z5006 u93 93),Z1381,Z1381⟩,⟨Z2064,(R (R Z5744 u93 93) u124 124),Z2064,Z2064⟩,⟨Z2893,(R Z6940 u70 70),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u62 Z3267 62),Z7139,(R u65 Z34 65)⟩,⟨Z960,(R Z4532 u93 93),Z7774,Z960⟩,⟨Z1577,Z5278,Z1577,Z1577⟩,⟨(R u107 Z2272 107),(R Z6050 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z193,Z3547,Z7414,Z193⟩,⟨Z1098,Z4778,Z1098,Z1098⟩,⟨Z1775,(R Z5451 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2508 113),(R Z6568 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3769,Z7531,(R u16 Z367 16)⟩,⟨Z1206,(R (R Z4890 u56 56) u120 120),Z1206,Z1206⟩,⟨Z1956,Z5666,Z1956,Z1956⟩,⟨(R Z2678 u124 124),Z6839,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4092,(R Z7653 u88 88),(R Z617 u80 80)⟩,⟨Z1403,(R (R Z5025 u56 56) u120 120),Z1403,Z1403⟩,⟨(R Z2098 u120 120),Z5774,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z6963 u70 70),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,Z7198,(R u65 Z71 65)⟩,⟨Z993,Z4596,(R Z7793 u128 128),Z993⟩,⟨Z1603,(R (R Z5303 u56 56) u120 120),Z1603,Z1603⟩,⟨(R u109 Z2316 109),(R Z6302 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z271 u14 14),Z3589,(R (R Z7433 u88 88) u128 128),(R Z271 u14 14)⟩,⟨Z1114,Z4806,Z1114,Z1114⟩,⟨Z1837,Z5481,Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R Z6709 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3825,(R Z7570 u88 88),(R u65 Z449 65)⟩,⟨Z1280,(R (R Z4933 u56 56) u120 120),Z1280,Z1280⟩,⟨(R Z1994 u70 70),(R (R Z5694 u56 56) u120 120),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2725 113),(R Z6868 u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4212 u93 93),(R Z7682 u88 88),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1421,(R (R Z5053 u56 56) u120 120),Z1421,Z1421⟩,⟨Z2179,(R (R Z5798 u56 56) u120 120),Z2179,Z2179⟩,⟨(R u107 Z3042 107),(R Z6982 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z139,Z3382,Z7238,Z139⟩,⟨Z1009,(R Z4682 u124 124),(R Z7832 u128 128),Z1009⟩,⟨Z1630,(R Z5365 u93 93),Z1630,Z1630⟩,⟨(R u45 Z2334 45),Z6406,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z331,Z3654,Z7464,Z331⟩,⟨Z1153,(R (R Z4845 u56 56) u120 120),Z1153,Z1153⟩,⟨Z1866,(R (R Z5505 u56 56) u120 120),Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z6747 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3878,Z7597,(R u43 Z521 43)⟩,⟨(R u26 Z1318 26),Z4970,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2035,(R Z5719 u93 93),Z2035,Z2035⟩,⟨Z2807,(R Z6904 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z787 16),Z4314,Z7718,(R u16 Z787 16)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5221,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2217 43),(R Z5825 u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3078,(R Z7005 u70 70),Z3078,Z3078⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3235,Z7078,(R u65 Z21 65)⟩,⟨Z921,Z4474,Z7754,Z921⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5263 u93 93),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u43 Z2243 43),(R (R (R Z5863 u56 56) u120 120) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z181,Z3500,Z7398,Z181⟩,⟨Z1065,(R (R Z4747 u56 56) u120 120),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5414 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u128 128),(R (R Z6492 u88 88) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z354,Z3733,(R Z7507 u88 88),Z354⟩,⟨Z1190,(R (R Z4872 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u45 Z1904 45),(R Z5578 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2636,(R Z6819 u88 88),Z2636,Z2636⟩⟩,⟨⟨Z589,(R (R Z4035 u56 56) u120 120),(R Z7635 u88 88),Z589⟩,⟨Z1387,(R Z5011 u93 93),Z1387,Z1387⟩,⟨Z2076,(R (R Z5751 u93 93) u124 124),Z2076,Z2076⟩,⟨(R u113 Z2928 113),(R Z6944 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3274,Z7143,(R u1 Z38 1)⟩,⟨Z970,(R (R (R Z4540 u56 56) u93 93) u120 120),Z7780,Z970⟩,⟨Z1581,(R Z5282 u124 124),Z1581,Z1581⟩,⟨(R Z2294 u124 124),(R Z6088 u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3563,Z7421,(R u1 Z206 1)⟩,⟨Z1102,Z4783,Z1102,Z1102⟩,⟨Z1780,(R Z5459 u93 93),Z1780,Z1780⟩,⟨(R u113 Z2512 113),(R Z6597 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z372,Z3794,Z7537,Z372⟩,⟨Z1218,Z4897,Z1218,Z1218⟩,⟨Z1964,Z5672,Z1964,Z1964⟩,⟨(R u49 Z2682 49),Z6846,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4105 u56 56) u120 120),(R Z7657 u88 88),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1409,(R (R Z5032 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2102,(R (R Z5779 u56 56) u120 120),Z2102,Z2102⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z6970 u70 70) u128 128),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,(R Z7214 u128 128),(R u1 Z91 1)⟩,⟨Z997,Z4618,(R Z7802 u128 128),Z997⟩,⟨Z1607,(R (R Z5309 u56 56) u120 120),Z1607,Z1607⟩,⟨(R u109 Z2321 109),Z6334,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z308,Z3596,Z7440,Z308⟩,⟨Z1130,Z4814,Z1130,Z1130⟩,⟨Z1843,Z5487,Z1843,Z1843⟩,⟨(R u49 Z2528 49),(R Z6713 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u26 Z475 26),Z3859,(R (R Z7577 u88 88) u128 128),(R u26 Z475 26)⟩,⟨(R (R Z1305 u90 90) u93 93),Z4942,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2000,(R Z5699 u124 124),Z2000,Z2000⟩,⟨(R u62 Z2751 62),Z6872,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z750,Z4220,(R (R Z7687 u88 88) u128 128),Z750⟩,⟨(R u26 Z1426 26),Z5202,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2201,(R (R Z5803 u56 56) u120 120),Z2201,Z2201⟩,⟨Z3057,(R Z6987 u70 70),Z3057,Z3057⟩⟩⟩,⟨⟨⟨Z158,Z3432,Z7246,Z158⟩,⟨Z1023,(R Z4698 u124 124),(R Z7842 u128 128),Z1023⟩,⟨(R u16 Z1639 16),Z5376,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u109 Z2357 109),Z6426,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z335,Z3675,(R Z7478 u128 128),Z335⟩,⟨Z1157,(R Z4850 u93 93),Z1157,Z1157⟩,⟨Z1875,(R (R Z5528 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z6779,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3882,(R Z7604 u128 128),(R u43 Z532 43)⟩,⟨(R u26 Z1322 26),(R Z4991 u93 93),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2046,(R Z5726 u93 93),Z2046,Z2046⟩,⟨(R Z2812 u56 56),(R Z6912 u70 70),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4328 u93 93),Z7723,(R u16 Z797 16)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5230,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2225 43),Z5831,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3121 45),(R Z7012 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3252,Z7098,(R u65 Z25 65)⟩,⟨(R Z931 u90 90),(R (R Z4498 u56 56) u120 120),Z7764,(R Z931 u90 90)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5268,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u43 Z2247 43),Z5978,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z185,Z3517,Z7402,Z185⟩,⟨(R Z1089 u93 93),Z4769,(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1754,(R (R Z5427 u56 56) u120 120),Z1754,Z1754⟩,⟨(R (R Z2486 u80 80) u128 128),Z6526,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u16 Z358 16),Z3756,Z7514,(R u16 Z358 16)⟩,⟨Z1194,(R (R Z4879 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u109 Z1931 109),(R Z5653 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2651 u56 56),(R Z6825 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z606,Z4062,(R Z7641 u88 88),Z606⟩,⟨Z1391,Z5016,Z1391,Z1391⟩,⟨Z2082,(R (R Z5757 u56 56) u120 120),Z2082,Z2082⟩,⟨Z2942,(R Z6948 u70 70),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3283,(R Z7169 u128 128),(R u1 Z42 1)⟩,⟨Z984,Z4572,Z7785,Z984⟩,⟨Z1585,(R Z5289 u124 124),Z1585,Z1585⟩,⟨(R u45 Z2301 45),Z6118,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3570,(R Z7425 u88 88),(R u65 Z233 65)⟩,⟨Z1106,Z4794,Z1106,Z1106⟩,⟨(R u43 Z1793 43),(R (R Z5469 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2516 113),(R Z6628 u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3810,(R Z7556 u128 128),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1225 u56 56),Z4922,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1975,(R (R Z5676 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u49 Z2699 49),Z6851,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4109 u124 124),(R (R Z7666 u88 88) u128 128),(R u109 Z659 109)⟩,⟨Z1413,Z5042,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5785 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3007 43),(R (R Z6974 u70 70) u88 88),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3355,Z7223,(R u65 Z115 65)⟩,⟨Z1001,Z4632,(R Z7814 u128 128),Z1001⟩,⟨Z1617,(R (R Z5336 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u109 Z2325 109),(R Z6348 u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z320,Z3620,Z7448,Z320⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R Z4822 u56 56) u120 120),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1852,Z5494,Z1852,Z1852⟩,⟨(R u49 Z2532 49),(R Z6722 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3863,Z7584,(R u78 Z492 78)⟩,⟨(R u26 Z1310 26),Z4954,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2017,(R Z5709 u93 93),Z2017,Z2017⟩,⟨Z2779,(R Z6883 u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4240 u56 56) u120 120),Z7697,(R Z774 u80 80)⟩,⟨Z1431,Z5210,Z1431,Z1431⟩,⟨Z2205,Z5810,Z2205,Z2205⟩,⟨Z3067,(R Z6992 u70 70),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z162,Z3439,(R Z7256 u128 128),Z162⟩,⟨Z1030,(R (R (R Z4712 u56 56) u120 120) u124 124),(R Z7850 u128 128),Z1030⟩,⟨Z1647,Z5381,Z1647,Z1647⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6442,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z342,Z3688,Z7484,Z342⟩,⟨Z1161,(R Z4854 u93 93),Z1161,Z1161⟩,⟨Z1880,(R (R (R Z5538 u56 56) u93 93) u120 120),Z1880,Z1880⟩,⟨(R u49 Z2588 49),Z6789,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3886,Z7614,(R u107 Z548 107)⟩,⟨(R u26 Z1326 26),Z4996,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2050,(R Z5731 u93 93),Z2050,Z2050⟩,⟨Z2832,(R Z6932 u70 70),Z2832,Z2832⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4352,(R Z7731 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1477,Z5248,Z1477,Z1477⟩,⟨(R u107 Z2229 107),Z5838,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z3169 62),(R (R Z7026 u70 70) u128 128),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3261 u128 128),(R (R Z7117 u88 88) u128 128),(R u65 Z29 65)⟩,⟨Z941,(R Z4514 u93 93),Z7769,Z941⟩,⟨Z1573,(R (R Z5273 u56 56) u120 120),Z1573,Z1573⟩,⟨(R u43 Z2251 43),Z6023,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z189,Z3525,(R Z7410 u128 128),Z189⟩,⟨(R Z1094 u93 93),Z4774,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1770,Z5446,Z1770,Z1770⟩,⟨(R u49 Z2500 49),Z6562,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z363,Z3762,Z7522,Z363⟩,⟨(R Z1198 u88 88),(R (R Z4885 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1949,(R Z5658 u93 93),Z1949,Z1949⟩,⟨Z2670,Z6833,Z2670,Z2670⟩⟩,⟨⟨(R Z613 u80 80),Z4082,(R Z7647 u88 88),(R Z613 u80 80)⟩,⟨Z1395,Z5021,Z1395,Z1395⟩,⟨Z2090,(R (R Z5764 u56 56) u120 120),Z2090,Z2090⟩,⟨(R u62 (R u26 Z2959 26) 62),(R (R Z6959 u70 70) u88 88),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,Z7191,(R u65 Z64 65)⟩,⟨Z989,(R Z4580 u124 124),Z7789,Z989⟩,⟨Z1589,Z5298,Z1589,Z1589⟩,⟨(R u45 Z2312 45),Z6182,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z263,Z3578,(R Z7429 u88 88),Z263⟩,⟨Z1110,Z4801,Z1110,Z1110⟩,⟨(R u107 Z1819 107),Z5476,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2520 113),Z6681,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R Z7566 u128 128),(R u65 Z434 65)⟩,⟨(R u26 Z1255 26),Z4928,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1990,(R Z5684 u124 124),Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R Z6855 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4118,(R (R Z7677 u88 88) u128 128),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u26 Z1417 26),(R (R Z5047 u56 56) u120 120),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2175,(R (R Z5792 u56 56) u120 120),Z2175,Z2175⟩,⟨(R u43 Z3018 43),(R (R Z6978 u70 70) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3373,(R Z7228 u88 88),(R u65 Z126 65)⟩,⟨Z1005,(R (R Z4658 u56 56) u120 120),(R Z7826 u128 128),Z1005⟩,⟨(R Z1621 u93 93),(R Z5360 u124 124),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2329,(R Z6397 u128 128),Z2329,Z2329⟩⟩,⟨⟨Z324,Z3641,Z7456,Z324⟩,⟨Z1149,Z4840,Z1149,Z1149⟩,⟨Z1859,(R (R Z5499 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2552 113),(R (R Z6730 u70 70) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3873,Z7591,(R u78 Z503 78)⟩,⟨(R u26 Z1314 26),Z4959,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2025,(R (R Z5714 u93 93) u124 124),Z2025,Z2025⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6892 u70 70),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4272 u93 93),Z7710,(R u16 Z783 16)⟩,⟨Z1445,Z5215,Z1445,Z1445⟩,⟨(R u43 Z2212 43),(R (R Z5819 u56 56) u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3074,(R Z6999 u70 70),Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z172,Z3465,Z7270,Z172⟩,⟨(R Z1037 u88 88),Z4739,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1674 u80 80) u128 128),(R Z5387 u124 124),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6452 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z346,Z3710,(R Z7489 u88 88),Z346⟩,⟨Z1167,Z4860,Z1167,Z1167⟩,⟨Z1885,Z5550,Z1885,Z1885⟩,⟨(R u113 Z2605 113),Z6800,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3991,Z7625,(R u107 Z557 107)⟩,⟨(R u26 Z1333 26),Z5001,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2056,(R (R (R Z5739 u56 56) u93 93) u120 120),Z2056,Z2056⟩,⟨(R Z2836 u120 120),(R Z6936 u70 70),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4360 u124 124),Z7736,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1487,(R (R Z5254 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u107 Z2234 107),(R (R (R Z5847 u56 56) u120 120) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z3181 62),(R Z7032 u70 70),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36958 ok36958)
