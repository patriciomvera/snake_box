import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s22658 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 86871082516496) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 11543085096) (lf 59926672416811) (lf 59926672416811)) (node (lf 1777815) (lf 134150351650836) (lf 1777815) (lf 1777815)) (lf 3522875)) (node (node (lf 900803498022609028) (lf 8264852997332330070040) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 34638307680295) (lf 139649520484396) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443613413) (lf 7674638259462424887334) (lf 16443613413) (lf 16443613413)) (lf 3473785)) (node (node (lf 7674638247921714299016) (lf 327708) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 565315) (lf 8264979113515059462196) (lf 565315) (lf 565315)) (lf 7449944113) (lf 138551552344092)) (node (node (lf 3959676955) (lf 1008922871206674460) (lf 3959676955) (lf 3959676955)) (node (lf 15906480325) (lf 9371954912317672259668) (lf 15906480325) (lf 15906480325)) (lf 1720444884563640382) (lf 918841538581725238))) (node (node (node (lf 7158066364012550996100) (lf 6715389541134645952528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 918833285130780712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101272277) (lf 96768432144426) (lf 15101272277) (lf 15101272277)) (lf 3408201)) (node (node (lf 95117487743115) (lf 100065759117336) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953510041) (lf 139650057355316) (lf 12953510041) (lf 12953510041)) (node (lf 860263) (lf 8560226095687728234544) (lf 860263) (lf 860263)) (lf 3473791)) (node (node (lf 46732801187861) (lf 12214255644) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172895966150788) (lf 9371900851529957670964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8389566579) (lf 123156241842216)) (node (node (lf 104464276177038) (lf 1134993975837786142) (lf 104464276177038) (lf 104464276177038)) (node (lf 1712209) (lf 90169080578056) (lf 1712209) (lf 1712209)) (lf 3285391) (lf 1144021520219095098))) (node (node (node (lf 13221798021) (lf 7527091316375616405520) (lf 13221798021) (lf 13221798021)) (node (lf 12886352044) (lf 1008908577555300392) (lf 12886352044) (lf 12886352044)) (node (lf 138553499222220) (lf 1900648) (lf 138553499222220) (lf 138553499222220)) (lf 3490133)) (node (node (lf 113809185431691) (lf 7084369463003828371480) (lf 113809185431691) (lf 113809185431691)) (node (lf 35738356244535) (lf 139650460008506) (lf 35738356244535) (lf 35738356244535)) (lf 8389501035) (lf 1144021517400522768)) (node (node (lf 2080579607) (lf 954862082686615580) (lf 2080579607) (lf 2080579607)) (node (lf 128107132035271) (lf 7822347328837284118582) (lf 128107132035271) (lf 128107132035271)) (lf 1040503) (lf 12215148598)) (node (node (lf 1026915284114751620) (lf 139648580960286) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416017) (lf 96766418878476) (lf 5436416017) (lf 5436416017)) (lf 3522841) (lf 1008918479804039244))) (node (node (node (lf 22541666230281) (lf 83565568294936) (lf 22541666230281) (lf 22541666230281)) (node (lf 8929043885775664726162) (lf 1135020364117164072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990887) (lf 6494001601647080685604) (lf 1990887) (lf 1990887)) (lf 3195235)) (node (node (lf 44533509398543) (lf 8265096191712208519192) (lf 44533509398543) (lf 44533509398543)) (node (lf 140200686117047) (lf 116562057658446) (lf 140200686117047) (lf 140200686117047)) (lf 9298226494919463764140) (lf 10939072540)) (node (node (lf 1253401) (lf 1135009369000722460) (lf 1253401) (lf 1253401)) (node (lf 8560262142083443753096) (lf 7600977398250670227520) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8389615675) (lf 16912769148)) (node (node (lf 26940786647049) (lf 9297978755151535980574) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 8707800028486463782924) (lf 1744981) (lf 1744981)) (lf 3211559) (lf 83572547584016)))) (node (node (node (node (lf 1106053) (lf 8264852992934283558928) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 12885426216) (lf 26941055082509) (lf 26941055082509)) (node (lf 135254427353238) (lf 134150351650836) (lf 135254427353238) (lf 135254427353238)) (lf 3408193)) (node (node (lf 9597722763) (lf 810731499300388888) (lf 9597722763) (lf 9597722763)) (node (lf 12819292339) (lf 9371756731943835041836) (lf 12819292339) (lf 12819292339)) (node (lf 16443547813) (lf 96768432144426) (lf 16443547813) (lf 16443547813)) (lf 3219847)) (node (node (lf 3422724115) (lf 109955994943516) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 7527136372163099492404) (lf 1613893) (lf 1613893)) (lf 7315529777) (lf 819744752982736926)) (node (node (lf 156132597514252) (lf 1144037459110920220) (lf 156132597514252) (lf 156132597514252)) (node (lf 61028197523471) (lf 6493884492663606050824) (lf 61028197523471) (lf 61028197523471)) (lf 17114833121) (lf 1135007169977434147))) (node (node (node (lf 4630618117) (lf 105562780467216) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 1144013269854748712) (lf 1450033) (lf 1450033)) (node (lf 15101272217) (lf 1441840) (lf 15101272217) (lf 15101272217)) (lf 3391821)) (node (node (lf 112711552835717) (lf 112160387203096) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886392984) (lf 112162400469046) (lf 12886392984) (lf 12886392984)) (node (lf 7047028777) (lf 130854635290686) (lf 7047028777) (lf 7047028777)) (lf 878285499884830736)) (node (node (lf 99516071190675) (lf 13690830876) (lf 99516071190675) (lf 99516071190675)) (node (lf 13893181639) (lf 7379535399074901999670) (lf 13893181639) (lf 13893181639)) (lf 8389566549) (lf 138551552344104)) (node (node (lf 352291) (lf 6862963501421172195358) (lf 352291) (lf 352291)) (node (lf 44535523155985) (lf 9002758780282980319240) (lf 44535523155985) (lf 44535523155985)) (lf 3547567) (lf 1008911880586788928))) (node (node (node (lf 4764803079) (lf 9297978747454954586128) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 927847081589604392) (lf 1466419) (lf 1466419)) (node (lf 23623114840) (lf 114362363281476) (lf 23623114840) (lf 23623114840)) (lf 3359067)) (node (node (lf 113810124955787) (lf 9371765728147973521432) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823350956087) (lf 116561118134336) (lf 69823350956087) (lf 69823350956087)) (lf 8389500973) (lf 878300893584719896)) (node (node (lf 2080563207) (lf 837769590141796380) (lf 2080563207) (lf 2080563207)) (node (lf 128107132035269) (lf 9371900852629469298742) (lf 128107132035269) (lf 128107132035269)) (lf 17114783987) (lf 12483584058)) (node (node (lf 10847144904496058220550) (lf 7527082316872943042590) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912858316945) (lf 129751768203276) (lf 114912858316945) (lf 114912858316945)) (lf 3473693) (lf 1008922877850550356))) (node (node (node (lf 79791760605864921497911300) (lf 819738698689249304) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 29140480991253) (lf 1135030259721961512) (lf 29140480991253) (lf 29140480991253)) (node (lf 1925315) (lf 93469494558756) (lf 1925315) (lf 1925315)) (lf 3375473)) (node (node (lf 10035389090457605750796) (lf 9372080980121890029592) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 140200551866527) (lf 139652204838996) (lf 140200551866527) (lf 140200551866527)) (lf 69826438291535) (lf 107214463729692)) (node (node (lf 10330573011789929414664) (lf 954868679756480540) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 42336231399437) (lf 8265096213702441074752) (lf 42336231399437) (lf 42336231399437)) (lf 1711436586065756268) (lf 878307492533633076)) (node (node (lf 10920940892388331929608) (lf 9297996769550045495326) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1531287650886656020) (lf 114358739402766) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 3244331) (lf 9371630615761105649680)))) (node (node (node (node (lf 1597573) (lf 810727101253877776) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 14227767336) (lf 97318390292621) (lf 97318390292621)) (node (lf 729173) (lf 1343524) (lf 729173) (lf 729173)) (lf 3522881)) (node (node (lf 15944059559947) (lf 1134990677302902808) (lf 15944059559947) (lf 15944059559947)) (node (lf 12819292327) (lf 102266661453876) (lf 12819292327) (lf 12819292327)) (node (lf 16040927463) (lf 130853293113386) (lf 16040927463) (lf 16040927463)) (lf 3441021)) (node (node (lf 1220629) (lf 123151745089564) (lf 1220629) (lf 1220629)) (node (lf 112713432342661) (lf 9371810779537410097204) (lf 112713432342661) (lf 112713432342661)) (lf 1657385143260282928) (lf 1335336)) (node (node (lf 1288046537603203086) (lf 819741997224230942) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12322920481182758518798) (lf 90169080578056) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 17047716064) (lf 1144021519950659638))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 954863182198259752) (lf 4362477613) (lf 4362477613)) (node (lf 1007643) (lf 129754184122416) (lf 1007643) (lf 1007643)) (lf 3408207)) (node (node (lf 918828891648401546) (lf 138548666662936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11585104751532957909018) (lf 139650191573046) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638249672) (lf 130855843250256) (lf 15638249672) (lf 15638249672)) (lf 107212047712272)) (node (node (lf 117110136316053) (lf 16912449564) (lf 117110136316053) (lf 117110136316053)) (node (lf 1646665) (lf 9297996782744185028662) (lf 1646665) (lf 1646665)) (lf 7852433461) (lf 918841537910636588)) (node (node (lf 1400995) (lf 100066161770526) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 127552476479496) (lf 53331750412305) (lf 53331750412305)) (lf 3522833) (lf 918844288233209928))) (node (node (node (lf 11208302727) (lf 9371783738148436525072) (lf 11208302727) (lf 11208302727)) (node (lf 92487031319406406334308386) (lf 1008916274136809512) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 15101272273) (lf 130855843250256) (lf 15101272273) (lf 15101272273)) (lf 3375457)) (node (node (lf 927820697673220230) (lf 8264979098121896673304) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 69823216705567) (lf 116561655005256) (lf 69823216705567) (lf 69823216705567)) (lf 130307900154029) (lf 900827138058944536)) (node (node (lf 10268893319) (lf 954863182198259740) (lf 10268893319) (lf 10268893319)) (node (lf 119311039013001) (lf 8265060181606887161914) (lf 119311039013001) (lf 119311039013001)) (lf 1693418338862825560) (lf 13087801408)) (node (node (lf 1035927981061849222) (lf 9297969747952281223198) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085556937) (lf 6494001588452941152268) (lf 123709085556937) (lf 123709085556937)) (lf 3408159) (lf 1144030866671910996))) (node (node (node (lf 84122371432581) (lf 1134990677302804504) (lf 84122371432581) (lf 84122371432581)) (node (lf 1387172460461703188) (lf 100067101294636) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8929278100447367282850) (lf 97867541135396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506545)) (node (node (lf 114908697059465) (lf 810734797835190300) (lf 114908697059465) (lf 114908697059465)) (node (lf 175926223028272) (lf 6863008549512073887796) (lf 175926223028272) (lf 175926223028272)) (lf 139654017663206) (lf 107215269134364)) (node (node (lf 10268876937) (lf 954873077803057180) (lf 10268876937) (lf 10268876937)) (node (lf 12249124497688531386436) (lf 9371900862525073948744) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16980549869) (lf 1135006070465789987)) (node (node (lf 129205167038635) (lf 9371810767442782191646) (lf 129205167038635) (lf 129205167038635)) (node (lf 974937) (lf 90169885884436) (lf 974937) (lf 974937)) (lf 3277107) (lf 810727101253779472)))) (node (node (node (node (lf 1204363) (lf 900799095143464976) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 819754091852234792) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510288921) (lf 96768163708966) (lf 6510288921) (lf 6510288921)) (lf 3260741)) (node (node (lf 24740957921293) (lf 6862963498122637312024) (lf 24740957921293) (lf 24740957921293)) (node (lf 16577388711) (lf 113261777895476) (lf 16577388711) (lf 16577388711)) (node (lf 16040911015) (lf 127555160834096) (lf 16040911015) (lf 16040911015)) (lf 3359103)) (node (node (lf 29139004497941) (lf 810742494416699420) (lf 29139004497941) (lf 29139004497941)) (node (lf 125908377182341) (lf 8265060178308352278580) (lf 125908377182341) (lf 125908377182341)) (lf 16443662515) (lf 109964249595944)) (node (node (lf 10551816850382935736334) (lf 918821190502776862) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 114363102445710) (lf 114358336749576) (lf 114363102445710) (lf 114363102445710)) (lf 16913268928) (lf 1008913531397734458))) (node (node (node (lf 11074117765) (lf 9371756716550672252944) (lf 11074117765) (lf 11074117765)) (node (lf 3288670225) (lf 864793387331960872) (lf 3288670225) (lf 3288670225)) (node (lf 2072801) (lf 127555295051826) (lf 2072801) (lf 2072801)) (lf 3375445)) (node (node (lf 43432789811215) (lf 8264952076524132401176) (lf 43432789811215) (lf 43432789811215)) (node (lf 12752216242) (lf 113262180548666) (lf 12752216242) (lf 12752216242)) (node (lf 16040960235) (lf 134156257230956) (lf 16040960235) (lf 16040960235)) (lf 900827137522073616)) (node (node (lf 954862087049461892) (lf 864790088797028380) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99135164195684672269221896) (lf 9298059833138968330294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1135041812513980596) (lf 12080930868)) (node (node (lf 88255274414894044026257412) (lf 113260301500446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6510223437) (lf 78074720927756) (lf 6510223437) (lf 6510223437)) (lf 3375385) (lf 1135017070347386952))) (node (node (node (lf 11208417415) (lf 9298023783451228373008) (lf 11208417415) (lf 11208417415)) (node (lf 100617462112403) (lf 1135019264605519912) (lf 100617462112403) (lf 100617462112403)) (node (lf 1990885) (lf 134155988795496) (lf 1990885) (lf 1990885)) (lf 3490145)) (node (node (lf 26939175854093) (lf 9371810764144247308312) (lf 26939175854093) (lf 26939175854093)) (node (lf 106115691405495) (lf 116561923440716) (lf 106115691405495) (lf 106115691405495)) (lf 1135037413930598604) (lf 1135014318682636312)) (node (node (lf 10671546503) (lf 900822184887795740) (lf 10671546503) (lf 10671546503)) (node (lf 7969930299079227113608) (lf 9298167921729048674362) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 206716105719896) (lf 14228414548)) (node (node (lf 57727112241189) (lf 7527091324072197799966) (lf 57727112241189) (lf 57727112241189)) (node (lf 1008921229322191048) (lf 8560081960708442816524) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3522847) (lf 1144052856904466556))) (node (node (node (lf 7379382255801213173892) (lf 86871619387416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12148056213) (lf 112161729380396) (lf 12148056213) (lf 12148056213)) (node (lf 15906709733) (lf 134151425392676) (lf 15906709733) (lf 15906709733)) (lf 3375481)) (node (node (lf 114910844559501) (lf 954849988058529820) (lf 114910844559501) (lf 114910844559501)) (node (lf 21475369008) (lf 9297978767246163886132) (lf 21475369008) (lf 21475369008)) (lf 7449976937) (lf 116559171977244)) (node (node (lf 1946378251) (lf 1135019264605519900) (lf 1946378251) (lf 1946378251)) (node (lf 130306155323589) (lf 9372081008709192351820) (lf 130306155323589) (lf 130306155323589)) (lf 2089087) (lf 878304194132918326)) (node (node (lf 1053944578863022218) (lf 9298113863140357341214) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 974871) (lf 104463537258516) (lf 974871) (lf 974871)) (lf 3506487) (lf 918813493921284112))))) (node (node (node (node (node (lf 155653) (lf 6641539514444890226704) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 12080021544) (lf 24741897609229) (lf 24741897609229)) (node (lf 2023623) (lf 90169885884436) (lf 2023623) (lf 2023623)) (lf 3244351)) (node (node (lf 1006739467) (lf 9297870665461944008728) (lf 1006739467) (lf 1006739467)) (node (lf 11437512784544503578646) (lf 6862999537914772619308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15906676933) (lf 8560081975002093977638) (lf 15906676933) (lf 15906676933)) (lf 3506553)) (node (node (lf 936845489248256140) (lf 98959536488476) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 614467) (lf 9297996781644673400884) (lf 614467) (lf 614467)) (lf 7449747505) (lf 139648916504604)) (node (node (lf 15944730714125) (lf 1135023662652096540) (lf 15944730714125) (lf 15944730714125)) (node (lf 130305886822541) (lf 9372081013107238862932) (lf 130305886822541) (lf 130305886822541)) (lf 14093884496544902529086) (lf 954870335600754742))) (node (node (node (lf 872488965) (lf 98965710602256) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 954862082686615592) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564368585) (lf 1392682) (lf 14564368585) (lf 14564368585)) (lf 3424585)) (node (node (lf 95117487743109) (lf 102264782405656) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953493657) (lf 102266795671606) (lf 12953493657) (lf 12953493657)) (node (lf 7047274537) (lf 134152364916786) (lf 7047274537) (lf 7047274537)) (lf 3506559)) (node (node (lf 83417800140907063963435012) (lf 12482723868) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1630279) (lf 9298167918430513791028) (lf 1630279) (lf 1630279)) (lf 7852679253) (lf 123151745310760)) (node (node (lf 104464276177038) (lf 1144001175226744862) (lf 104464276177038) (lf 104464276177038)) (node (lf 44535523156041) (lf 8560027915313891016712) (lf 44535523156041) (lf 44535523156041)) (lf 3293443) (lf 918839888039215168))) (node (node (node (lf 7231862348606289805445) (lf 7600878292670588829712) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879678096) (lf 1135009369000722472) (lf 11879678096) (lf 11879678096)) (node (lf 1843297) (lf 1933420) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 87420906365063) (lf 7527091320773662916632) (lf 87420906365063) (lf 87420906365063)) (node (lf 35738356244511) (lf 109964048269376) (lf 35738356244511) (lf 35738356244511)) (lf 7315742797) (lf 107212584484888)) (node (node (lf 1677910023) (lf 1008905279020367900) (lf 1677910023) (lf 1677910023)) (node (lf 114912455614601) (lf 9298086854736732602422) (lf 114912455614601) (lf 114912455614601)) (lf 974951) (lf 12214362166)) (node (node (lf 1026919682161262724) (lf 6862999530218191224862) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6510223377) (lf 1146892) (lf 6510223377) (lf 6510223377)) (lf 3375389) (lf 1135019269370642508))) (node (node (node (lf 40133852274697) (lf 774702701744455704) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061900174174208146) (lf 1008922871206674472) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1892547) (lf 91270471270436) (lf 1892547) (lf 1892547)) (lf 3260771)) (node (node (lf 26939175837705) (lf 9298113859841822457880) (lf 26939175837705) (lf 26939175837705)) (node (lf 140200686117023) (lf 123159127523406) (lf 140200686117023) (lf 140200686117023)) (lf 1135037413527748780) (lf 13086556188)) (node (node (lf 1261021641035644936) (lf 1144016568389681180) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5302231115) (lf 7822338327135587500096) (lf 5302231115) (lf 5302231115)) (lf 8523833451) (lf 16913031292)) (node (node (lf 57727649128485) (lf 9371765731446508404766) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327135043605) (lf 8707908114877520871436) (lf 64327135043605) (lf 64327135043605)) (lf 3309863) (lf 6641512492847125954576)))) (node (node (node (node (lf 1138821) (lf 9297870661063897497616) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 13422362664) (lf 59926672416805) (lf 59926672416805)) (node (lf 1777753) (lf 91270471270436) (lf 1777753) (lf 1777753)) (lf 3440961)) (node (node (lf 11476770955) (lf 819738698689347608) (lf 11476770955) (lf 11476770955)) (node (lf 12282388647) (lf 8264979109117012951084) (lf 12282388647) (lf 12282388647)) (node (lf 15369543845) (lf 114360618450986) (lf 15369543845) (lf 15369543845)) (lf 3375485)) (node (node (lf 10109040946669330530323) (lf 112155286634524) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 46734412161093) (lf 7600923348458071916596) (lf 46734412161093) (lf 46734412161093)) (lf 7047094321) (lf 878301993499017246)) (node (node (lf 1279038238836817932) (lf 1144052852273938460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12322920481182758551622) (lf 8559919828922833928200) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 17114833089) (lf 1135007172595253302))) (node (node (node (lf 2483200005) (lf 109960827043856) (lf 2483200005) (lf 2483200005)) (node (lf 26941055115281) (lf 837769590141796392) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564270233) (lf 104465416306736) (lf 14564270233) (lf 14564270233)) (lf 3457357)) (node (node (lf 774698310208405636) (lf 113259898847256) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12886376600) (lf 116560447045686) (lf 12886376600) (lf 12886376600)) (node (lf 7047028777) (lf 134153170223166) (lf 7047028777) (lf 7047028777)) (lf 107212047613968)) (node (node (lf 117108257235091) (lf 13825064988) (lf 117108257235091) (lf 117108257235091)) (node (lf 15503794375) (lf 7527109351664846848054) (lf 15503794375) (lf 15503794375)) (lf 8389566517) (lf 11543085091)) (node (node (lf 417827) (lf 7527046288075924013086) (lf 417827) (lf 417827)) (node (lf 53331750412361) (lf 96766150443016) (lf 53331750412361) (lf 53331750412361)) (lf 3178761) (lf 1008913531800387648))) (node (node (node (lf 4764852231) (lf 9371765723749927010320) (lf 4764852231) (lf 4764852231)) (node (lf 32439284441139) (lf 1008911876090232872) (lf 32439284441139) (lf 32439284441139)) (node (lf 23623114832) (lf 134153572876356) (lf 23623114832) (lf 23623114832)) (lf 3391835)) (node (node (lf 113810124955783) (lf 7084387477402337886232) (lf 113810124955783) (lf 113810124955783)) (node (lf 69823350956063) (lf 123158187999296) (lf 69823350956063) (lf 69823350956063)) (lf 7315497005) (lf 878301993096364056)) (node (node (lf 3691241495) (lf 900819985864507420) (lf 3691241495) (lf 3691241495)) (node (lf 114912455598217) (lf 9298167919530025418806) (lf 114912455598217) (lf 114912455598217)) (lf 17114783975) (lf 12482797626)) (node (node (lf 100066766635142) (lf 7600869293167915466782) (lf 100066766635142) (lf 100066766635142)) (node (lf 123709085573321) (lf 130851279847436) (lf 123709085573321) (lf 123709085573321)) (lf 3490077) (lf 1135023662652096547))) (node (node (node (lf 84122371432583) (lf 837753097467166744) (lf 84122371432583) (lf 84122371432583)) (node (lf 64324987412517) (lf 1144037459110920232) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925283) (lf 96768029491236) (lf 1925283) (lf 1925283)) (lf 3441009)) (node (node (lf 79724190736521) (lf 86864103194652) (lf 79724190736521) (lf 79724190736521)) (node (lf 140200551833759) (lf 138553498501216) (lf 140200551833759) (lf 140200551833759)) (lf 140203773485263) (lf 100066497314844)) (node (node (lf 1261056275853262856) (lf 1008911876090232860) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 44535388872717) (lf 9372081002112122585152) (lf 44535388872717) (lf 44535388872717)) (lf 208915598884980) (lf 918841538447507508)) (node (node (lf 10994736873683535806474) (lf 7527136360068471586846) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 134704470204565) (lf 130851414065166) (lf 134704470204565) (lf 134704470204565)) (lf 3162419) (lf 79167521783824)))) (node (node (node (node (lf 1138823) (lf 819734300642836496) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 15033172008) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973385241) (lf 107763145932836) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 24740957888523) (lf 1143997876691861528) (lf 24740957888523) (lf 24740957888523)) (node (lf 12819292311) (lf 105565196386356) (lf 12819292311) (lf 12819292311)) (node (lf 16577798375) (lf 104465416306736) (lf 16577798375) (lf 16577798375)) (lf 3473789)) (node (node (lf 15944596496403) (lf 138546786926620) (lf 15944596496403) (lf 15944596496403)) (node (lf 125908377215173) (lf 7822320306140008218676) (lf 125908377215173) (lf 125908377215173)) (lf 1657385142991847472) (lf 1597480)) (node (node (lf 1288063580369010710) (lf 837756396002148382) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12322920480632667160590) (lf 91268592222216) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 17047716032) (lf 918841538850160698))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (node (lf 3288702993) (lf 1008906378532012072) (lf 3288702993) (lf 3288702993)) (node (lf 190223699492890) (lf 130853695766576) (lf 190223699492890) (lf 190223699492890)) (lf 3440975)) (node (node (lf 918828891447050372) (lf 139648178307096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11585104751532957843482) (lf 105565599039546) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638233288) (lf 129757942218856) (lf 15638233288) (lf 15638233288)) (lf 13087408144)) (node (node (lf 810731505810817156) (lf 17046683676) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 57729259986953) (lf 9371783759039157452854) (lf 57729259986953) (lf 57729259986953)) (lf 68727329169461) (lf 954870334929666092)) (node (node (lf 1466531) (lf 102265185058846) (lf 1466531) (lf 1466531)) (node (lf 5436465169) (lf 134149546344456) (lf 5436465169) (lf 5436465169)) (lf 3391763) (lf 927851487487967304))) (node (node (node (lf 13355786375) (lf 7379562399781945344016) (lf 13355786375) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 1135017065582231592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 106994141370981130044981282) (lf 134154378182736) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408225)) (node (node (lf 927828394254614662) (lf 9297996766251510611992) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823216672799) (lf 123158724870216) (lf 69823216672799) (lf 69823216672799)) (lf 139104127590573) (lf 918841536568459288)) (node (node (lf 12282175639) (lf 1008906378532012060) (lf 12282175639) (lf 12282175639)) (node (lf 128107132035209) (lf 7822347331036307374138) (lf 128107132035209) (lf 128107132035209)) (lf 206716105818216) (lf 13423370312)) (node (node (lf 1035927981061849222) (lf 9371756724247253647390) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724066449) (lf 8560036924712169029644) (lf 114912724066449) (lf 114912724066449)) (lf 3440927) (lf 1135030264486920288))) (node (node (node (lf 110510650499205) (lf 1143997876691763224) (lf 110510650499205) (lf 110510650499205)) (node (lf 12148170917) (lf 102266124582956) (lf 12148170917) (lf 12148170917)) (node (lf 7315693637) (lf 114360215797796) (lf 7315693637) (lf 7315693637)) (lf 3539313)) (node (node (lf 114910844559503) (lf 819741997224149020) (lf 114910844559503) (lf 114910844559503)) (node (lf 21475369022) (lf 7527091336166825705524) (lf 21475369022) (lf 21475369022)) (lf 131407344877774) (lf 109964249595932)) (node (node (lf 14563877001) (lf 1135017065582231580) (lf 14563877001) (lf 14563877001)) (node (lf 12248998395249496195084) (lf 9298167929425630068808) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2072821) (lf 1135014320561684532)) (node (node (lf 837764100167843978) (lf 8265060166213724373022) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 729111) (lf 91269397528596) (lf 729111) (lf 729111)) (lf 3506485) (lf 819734300642738192)))) (node (node (node (node (lf 1597579) (lf 1008885487810969616) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 837768490630152232) (lf 130303739076749) (lf 130303739076749)) (node (lf 729161) (lf 1359910) (lf 729161) (lf 729161)) (lf 3342661)) (node (node (lf 42333143965709) (lf 7527046284777389129752) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653868811560468630) (lf 116560312827956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577781927) (lf 129754184122416) (lf 16577781927) (lf 16577781927)) (lf 3383707)) (node (node (lf 46731190542357) (lf 918828887084204060) (lf 46731190542357) (lf 46731190542357)) (node (lf 8412670172896167502018) (lf 7822347327737772490804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577880243) (lf 112163272884264)) (node (node (lf 10671538318) (lf 927828389891735582) (lf 10671538318) (lf 10671538318)) (node (lf 130855844044942) (lf 127552476479496) (lf 130855844044942) (lf 130855844044942)) (lf 3162371) (lf 1135009369000722467))) (node (node (node (lf 13221601413) (lf 6863008529720864587792) (lf 13221601413) (lf 13221601413)) (node (lf 4362477585) (lf 900822184887795752) (lf 4362477585) (lf 4362477585)) (node (lf 1745101) (lf 1556542) (lf 1745101) (lf 1745101)) (lf 3391829)) (node (node (lf 43432789794827) (lf 9297969744653746339864) (lf 43432789794827) (lf 43432789794827)) (node (lf 12752216234) (lf 116560715481146) (lf 12752216234) (lf 12752216234)) (node (lf 15906726059) (lf 8560226106682844512324) (lf 15906726059) (lf 15906726059)) (lf 918841536031588368)) (node (node (lf 954862087250813060) (lf 900818886352863260) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 99135754527527676485877768) (lf 7822338321638029361206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1135041812513849524) (lf 12080144436)) (node (node (lf 99517413499013) (lf 116558836432926) (lf 99517413499013) (lf 99517413499013)) (node (lf 53331750395921) (lf 81373255860236) (lf 53331750395921) (lf 53331750395921)) (lf 3408153) (lf 1144024269602144328))) (node (node (node (lf 13356032135) (lf 9371954874934276915216) (lf 13356032135) (lf 13356032135)) (node (lf 102816485367955) (lf 1144026463994478632) (lf 102816485367955) (lf 102816485367955)) (node (lf 1876163) (lf 130857722298476) (lf 1876163) (lf 1876163)) (lf 3514795)) (node (node (lf 44531361898509) (lf 7822320290746845429784) (lf 44531361898509) (lf 44531361898509)) (node (lf 106115691405471) (lf 123158993305676) (lf 106115691405471) (lf 106115691405471)) (lf 1135037413930598572) (lf 1144021517937393688)) (node (node (lf 12282224791) (lf 918836583665713180) (lf 12282224791) (lf 12282224791)) (node (lf 8560226109437932765320) (lf 9371954898024021098554) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 206715971502168) (lf 14228676692)) (node (node (lf 26940786663433) (lf 7600878300367170224158) (lf 26940786663433) (lf 26940786663433)) (node (lf 941365585509941392) (lf 114358605185036) (lf 941365585509941392) (lf 941365585509941392)) (lf 3178789) (lf 684626310076760080))) (node (node (node (lf 900799099506311300) (lf 6715326495137909162008) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16443154597) (lf 116559775957036) (lf 16443154597) (lf 16443154597)) (node (lf 16443580645) (lf 8560226089090658467876) (lf 16443580645) (lf 16443580645)) (lf 3408249)) (node (node (lf 114910844559497) (lf 1008893184392282140) (lf 114910844559497) (lf 114910844559497)) (node (lf 1581247) (lf 9371765743541136310324) (lf 1581247) (lf 1581247)) (lf 7449976913) (lf 116561319460892)) (node (node (lf 3959660571) (lf 1144026463994478620) (lf 3959660571) (lf 3959660571)) (node (lf 114912724033677) (lf 9298113889528636407886) (lf 114912724033677) (lf 114912724033677)) (lf 1720444884832141422) (lf 864791194952532022)) (node (node (lf 1417261) (lf 9298167906335885885470) (lf 1417261) (lf 1417261)) (node (lf 1540295949652901910) (lf 107762072190996) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 3522871) (lf 1008885487810871312))))) (node (node (node (node (node (lf 155659) (lf 6715326490739862650896) (lf 155659) (lf 155659)) (node (lf 59926403964965) (lf 12214255656) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630359) (lf 97866467393556) (lf 1630359) (lf 1630359)) (lf 3350935)) (node (node (lf 2885787659) (lf 9371657641756916432920) (lf 2885787659) (lf 2885787659)) (node (lf 11437512780695877238806) (lf 7527082324569524437036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15906676901) (lf 134151559610406) (lf 15906676901) (lf 15906676901)) (lf 3539321)) (node (node (lf 936845489248256136) (lf 100059182333980) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1614019) (lf 9371783757939645825076) (lf 1614019) (lf 1614019)) (lf 7315726417) (lf 139651063988252)) (node (node (lf 1279038238836817932) (lf 1144030862041055260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15906480269) (lf 76974940848136) (lf 15906480269) (lf 15906480269)) (lf 17114783935) (lf 1008906383028650038))) (node (node (node (lf 1409359877) (lf 100065222246416) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 1008905279020367912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564368537) (lf 127554758180906) (lf 14564368537) (lf 14564368537)) (lf 3457353)) (node (node (lf 112709673787525) (lf 105563317338136) (lf 112709673787525) (lf 112709673787525)) (node (lf 12886393012) (lf 105565330604086) (lf 12886393012) (lf 12886393012)) (node (lf 860233) (lf 107764890763326) (lf 860233) (lf 860233)) (lf 3539327)) (node (node (lf 83418980840614172431630340) (lf 12885426204) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 5302198343) (lf 9371954894725486215220) (lf 5302198343) (lf 5302198343)) (lf 7852679221) (lf 123158389325864)) (node (node (lf 303139) (lf 94568603549726) (lf 303139) (lf 303139)) (node (lf 53331750412365) (lf 6494001586253917896712) (lf 53331750412365) (lf 53331750412365)) (lf 3326211) (lf 918841539252813888))) (node (node (node (lf 1006706695) (lf 7822239221555506102288) (lf 1006706695) (lf 1006706695)) (node (lf 105564995944592) (lf 1144016568389681192) (lf 105564995944592) (lf 105564995944592)) (node (lf 193520556769360) (lf 1949806) (lf 193520556769360) (lf 193520556769360)) (lf 3424599)) (node (node (lf 113809185431687) (lf 8264961083723387158552) (lf 113809185431687) (lf 113809185431687)) (node (lf 69823350956091) (lf 112163071557696) (lf 69823350956091) (lf 69823350956091)) (lf 7315693645) (lf 107212584583192)) (node (node (lf 3691192343) (lf 1135006070465789980) (lf 3691192343) (lf 3691192343)) (node (lf 128106595147913) (lf 8265096208204882935862) (lf 128106595147913) (lf 128106595147913)) (lf 974903) (lf 13087719478)) (node (node (lf 8412526040113556504708) (lf 7084360459103108497438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912858317001) (lf 107761535320076) (lf 114912858317001) (lf 114912858317001)) (lf 3391773) (lf 1144026468625399884))) (node (node (node (lf 40134926016521) (lf 10200776728) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929061901273685835922) (lf 1135023662652096552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892515) (lf 7674593222366639472676) (lf 1892515) (lf 1892515)) (lf 3309923)) (node (node (lf 44533509398541) (lf 9298167903037351002136) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015911309471) (lf 123159530176596) (lf 105015911309471) (lf 105015911309471)) (lf 1957999) (lf 1335324)) (node (node (lf 10330573011789929414664) (lf 918839882200645660) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7181279307) (lf 8265060184905422045248) (lf 7181279307) (lf 7181279307)) (lf 8523833403) (lf 17047249022)) (node (node (lf 57727112224777) (lf 7084387480700872769566) (lf 57727112224777) (lf 57727112224777)) (node (lf 1531287650886656068) (lf 96766553096206) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3457321) (lf 6715299469142098378768)))) (node (node (node (node (lf 1204357) (lf 9371657637358869921808) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 13690830888) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510288981) (lf 93469494558756) (lf 6510288981) (lf 6510288981)) (lf 3473729)) (node (node (lf 11476787339) (lf 837753097467265048) (lf 11476787339) (lf 11476787339)) (node (lf 12282388631) (lf 9371954890327439704108) (lf 12282388631) (lf 12282388631)) (node (lf 7449944167) (lf 127554758180906) (lf 7449944167) (lf 7449944167)) (lf 3391869)) (node (node (lf 12013707411) (lf 113254932480028) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 7822284277342989189172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1657385143260479568) (lf 954849988058570782)) (node (node (lf 156132597465100) (lf 10603528222) (lf 156132597465100) (lf 156132597465100)) (node (lf 12322785372643846045710) (lf 78074452492296) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 17114603713) (lf 1135014320695902262))) (node (node (node (lf 4630683653) (lf 116557896908816) (lf 4630683653) (lf 4630683653)) (node (lf 3288703017) (lf 864791188308672552) (lf 3288703017) (lf 3288703017)) (node (lf 1007691) (lf 114361021104176) (lf 1007691) (lf 1007691)) (lf 3490125)) (node (node (lf 918813498284261508) (lf 116558433779736) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1531963) (lf 123157516910646) (lf 1531963) (lf 1531963)) (node (lf 128108541542600) (lf 127557308317776) (lf 128108541542600) (lf 128108541542600)) (lf 79167521841168)) (node (node (lf 99516071190661) (lf 14227767324) (lf 99516071190661) (lf 99516071190661)) (node (lf 13490512007) (lf 7822257256844736544822) (lf 13490512007) (lf 13490512007)) (lf 7852564565) (lf 11544059948)) (node (node (lf 1351843) (lf 8264916051025648255006) (lf 1351843) (lf 1351843)) (node (lf 5436465225) (lf 8560081958509419560968) (lf 5436465225) (lf 5436465225)) (lf 3178765) (lf 1135014321366990912))) (node (node (node (lf 9597689991) (lf 8264979093723850162192) (lf 9597689991) (lf 9597689991)) (node (lf 32439284424723) (lf 918844280247222312) (lf 32439284424723) (lf 32439284424723)) (node (lf 193520556769360) (lf 127557308317776) (lf 193520556769360) (lf 193520556769360)) (lf 3490139)) (node (node (lf 711647915559436422) (lf 7527109335172172431384) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638576148511) (lf 138551351017536) (lf 34638576148511) (lf 34638576148511)) (lf 68726792233005) (lf 878304192119652376)) (node (node (lf 10268893331) (lf 918834384642424860) (lf 10268893331) (lf 10268893331)) (node (lf 128107668906181) (lf 9371954895824997842998) (lf 128107668906181) (lf 128107668906181)) (lf 17114783927) (lf 13087752250)) (node (node (lf 126456052375714) (lf 7822230222052832739358) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912858284177) (lf 134149814779916) (lf 114912858284177) (lf 114912858284177)) (lf 3522845) (lf 1135023662652096579))) (node (node (node (lf 110510650499207) (lf 918817891967795224) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987412501) (lf 1144052852273938472) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990851) (lf 7674638258362913259556) (lf 1990851) (lf 1990851)) (lf 3457393)) (node (node (lf 114908697059469) (lf 774706000279355420) (lf 114908697059469) (lf 114908697059469)) (node (lf 1144019871287689398) (lf 139653010145376) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 140203773452495) (lf 107214597963804)) (node (node (lf 1261056275853246472) (lf 1135012667535654940) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 59928820162573) (lf 7822347338732888768584) (lf 59928820162573) (lf 59928820162573)) (lf 208915598884972) (lf 954870335466537012)) (node (node (lf 90068884532266470469812234) (lf 7822284265248361283614) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1098997070629994644) (lf 96766553096206) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195187) (lf 774698303697944592)))) (node (node (node (node (lf 1204359) (lf 837748699420753936) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 16912449576) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510288969) (lf 127554355527716) (lf 6510288969) (lf 6510288969)) (lf 3178821)) (node (node (lf 42333143932939) (lf 94568200896536) (lf 42333143932939) (lf 42333143932939)) (node (lf 16577454263) (lf 109963242962996) (lf 16577454263) (lf 16577454263)) (node (lf 15638257863) (lf 107763951239216) (lf 15638257863) (lf 15638257863)) (lf 3506557)) (node (node (lf 46731190509587) (lf 139646432772124) (lf 46731190509587) (lf 46731190509587)) (node (lf 117111478853765) (lf 9371846808334429126708) (lf 117111478853765) (lf 117111478853765)) (lf 1657384043480219696) (lf 102265520603176)) (node (node (lf 1288063580369010702) (lf 864777994169024542) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 131405666967695) (lf 96766150443016) (lf 131405666967695) (lf 131405666967695)) (lf 139654889996480) (lf 954870335869190202))) (node (node (node (lf 13221568645) (lf 7084360451406527102992) (lf 13221568645) (lf 13221568645)) (node (lf 35737416572945) (lf 1135007169977434152) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843413) (lf 134152230699056) (lf 1843413) (lf 1843413)) (lf 3457359)) (node (node (lf 918828891648401540) (lf 6862999526919656341528) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11585104749883086422042) (lf 109963645616186) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7315742763) (lf 130857453863016) (lf 7315742763) (lf 7315742763)) (lf 878301992559493136)) (node (node (lf 954846693886673028) (lf 819754091852234780) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 57729259970569) (lf 7600959378354602573878) (lf 57729259970569) (lf 57729259970569)) (lf 112434676543674628493180980) (lf 1135014320024813612)) (node (node (lf 1351717) (lf 105563719991326) (lf 1351717) (lf 1351717)) (node (lf 53331750395977) (lf 8560226073697495678984) (lf 53331750395977) (lf 53331750395977)) (lf 3227925) (lf 954873085252239432))) (node (node (node (lf 10134610055) (lf 7527136352371890192400) (lf 10134610055) (lf 10134610055)) (node (lf 92487031319405306755432466) (lf 954875276826345512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1892581) (lf 129757942218856) (lf 1892581) (lf 1892581)) (lf 3440993)) (node (node (lf 1187857) (lf 9371783742546483036184) (lf 1187857) (lf 1187857)) (node (lf 11732696719620923932726) (lf 138551887888456) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 130307497500845) (lf 954870333587488792)) (node (node (lf 10671546515) (lf 1135007169977434140) (lf 10671546515) (lf 10671546515)) (node (lf 128107668906121) (lf 8265096210403906191418) (lf 128107668906121) (lf 128107668906121)) (lf 206716105818200) (lf 13691805772)) (node (node (lf 26940786663461) (lf 6863008537417445982238) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085556881) (lf 93467883945996) (lf 123709085556881) (lf 123709085556881)) (lf 3473695) (lf 1144037463741677664))) (node (node (node (lf 110511187435657) (lf 711652306692849688) (lf 110511187435657) (lf 110511187435657)) (node (lf 12148170901) (lf 105564659515436) (lf 12148170901) (lf 12148170901)) (node (lf 7315693605) (lf 127554355527716) (lf 7315693605) (lf 7315693605)) (lf 3277173)) (node (node (lf 97316510998665) (lf 837756396002066460) (lf 97316510998665) (lf 97316510998665)) (node (lf 175926223028272) (lf 7822239241346715402292) (lf 175926223028272) (lf 175926223028272)) (lf 139654017663182) (lf 112161125400604)) (node (node (lf 972861642219094152) (lf 1144024264971190300) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12249124497688531386380) (lf 9372081006510169096264) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2072813) (lf 1144021519816441908)) (node (node (lf 1053936882281627786) (lf 9298077834343338311710) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 974919) (lf 96766955749396) (lf 974919) (lf 974919)) (lf 3359031) (lf 837748699420655632)))) (node (node (node (node (lf 1335443) (lf 1134986279256391696) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 864790088797028392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973286937) (lf 127554489745446) (lf 5973286937) (lf 5973286937)) (lf 3293511)) (node (node (lf 42334217805837) (lf 9371720692151699734552) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953510069) (lf 123157382692916) (lf 12953510069) (lf 12953510069)) (node (lf 15503777959) (lf 130853695766576) (lf 15503777959) (lf 15503777959)) (lf 3408255)) (node (node (lf 46732801155093) (lf 1144008871808172060) (lf 46732801155093) (lf 46732801155093)) (node (lf 7822338331541218279556) (lf 8265096207105371308084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 135256306770098) (lf 116561319460904)) (node (node (lf 12751986838) (lf 954849988058611742) (lf 12751986838) (lf 12751986838)) (node (lf 1071971074416623758) (lf 6125057697579801018376) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3227907) (lf 1135009369000796218))) (node (node (node (lf 11074183301) (lf 7084369458605781860368) (lf 11074183301) (lf 11074183301)) (node (lf 106114751766673) (lf 918836583665713192) (lf 106114751766673) (lf 106114751766673)) (node (lf 2072789) (lf 1605700) (lf 2072789) (lf 2072789)) (lf 3424597)) (node (node (lf 43432789794823) (lf 9371756720948718764056) (lf 43432789794823) (lf 43432789794823)) (node (lf 12550815914) (lf 123157785346106) (lf 12550815914) (lf 12550815914)) (node (lf 16040943787) (lf 8707908152260916215888) (lf 16040943787) (lf 16040943787)) (lf 1008913528579162128)) (node (node (lf 1237015) (lf 918833285130780700) (lf 1237015) (lf 1237015)) (node (lf 114912455614661) (lf 9298077847537477845046) (lf 114912455614661) (lf 114912455614661)) (lf 1135041811574325428) (lf 13087703092)) (node (node (lf 810742502000967812) (lf 123155906297886) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436448785) (lf 7674512144379207122956) (lf 5436448785) (lf 5436448785)) (lf 3424537) (lf 927853686511222860))) (node (node (node (lf 7305658333200028598407) (lf 9372080975723843518480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213615283) (lf 954876376337989672) (lf 133603213615283) (lf 133603213615283)) (node (lf 1876131) (lf 134156257230956) (lf 1876131) (lf 1876131)) (lf 3539297)) (node (node (lf 26939175854089) (lf 9298077831044803428376) (lf 26939175854089) (lf 26939175854089)) (node (lf 140200686117051) (lf 138552156323916) (lf 140200686117051) (lf 140200686117051)) (lf 1067481769849749676) (lf 107212987154460)) (node (node (lf 12282159239) (lf 927843783054671900) (lf 12282159239) (lf 12282159239)) (node (lf 8560262138234951729288) (lf 7527172407557188288576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8523849851) (lf 15033983072)) (node (node (lf 57727649128487) (lf 7822239229252087496734) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008921229322190992) (lf 127552744914956) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227941) (lf 5829855753602429288464))) (node (node (node (lf 900803497552822404) (lf 6862900447727854010392) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1098977826827436180) (lf 123156845821996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15638241477) (lf 93469628776486) (lf 15638241477) (lf 15638241477)) (lf 3424633)) (node (node (lf 792713258540826760) (lf 1134993975837704220) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1581233) (lf 7527109350565335220276) (lf 1581233) (lf 1581233)) (lf 7449976881) (lf 123156241842204)) (node (node (lf 2080595987) (lf 1135020364117164060) (lf 2080595987) (lf 2080595987)) (node (lf 15906513101) (lf 9371900865823608832078) (lf 15906513101) (lf 15906513101)) (lf 1720444884832141374) (lf 878307492667850806)) (node (node (lf 26941055131685) (lf 9371954882630858309662) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777863) (lf 127553281785876) (lf 1777863) (lf 1777863)) (lf 3359035) (lf 1143993478645252112))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6862900443329807499280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 12482723880) (lf 59926403964941) (lf 59926403964941)) (node (lf 2023575) (lf 104463537258516) (lf 2023575) (lf 2023575)) (lf 3375425)) (node (node (lf 2885804043) (lf 10200875032) (lf 2885804043) (lf 2885804043)) (node (lf 11437512784544503480342) (lf 8264952087519248678956) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16443547845) (lf 8560226090190170095654) (lf 16443547845) (lf 16443547845)) (lf 3187075)) (node (node (lf 936845489248239752) (lf 102258474024988) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1630403) (lf 7379562419573154644020) (lf 1630403) (lf 1630403)) (lf 7315726385) (lf 13087522846)) (node (node (lf 156132597514260) (lf 1135030259721961500) (lf 156132597514260) (lf 156132597514260)) (node (lf 1062963875027648652) (lf 6124949611188743929864) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 140204243271870) (lf 1008913531129298998))) (node (node (node (lf 1409392645) (lf 102264245534736) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693858444) (lf 1135006070465789992) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272265) (lf 129753781469226) (lf 15101272265) (lf 15101272265)) (lf 3490121)) (node (node (lf 112711552868493) (lf 109961363914776) (lf 112711552868493) (lf 112711552868493)) (node (lf 12215287960) (lf 109963377180726) (lf 12215287960) (lf 12215287960)) (node (lf 860201) (lf 129755123646526) (lf 860201) (lf 860201)) (lf 107214597963811)) (node (node (lf 83418980840616371454885892) (lf 13422362652) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 98531217785703672605851654) (lf 9372080995515052818484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389566565) (lf 138549404860456)) (node (node (lf 319523) (lf 6641602572536254922782) (lf 319523) (lf 319523)) (node (lf 5436465229) (lf 8560036922513145774088) (lf 5436465229) (lf 5436465229)) (lf 3514795) (lf 954870336271843392))) (node (node (node (lf 2617319431) (lf 8264961079325340647440) (lf 2617319431) (lf 2617319431)) (node (lf 12886352016) (lf 900825483422728232) (lf 12886352016) (lf 12886352016)) (node (lf 193520556769360) (lf 1998964) (lf 193520556769360) (lf 193520556769360)) (lf 3490135)) (node (node (lf 113810124972175) (lf 9297978751853001097240) (lf 113810124972175) (lf 113810124972175)) (node (lf 35738356211743) (lf 113262583201856) (lf 35738356211743) (lf 35738356211743)) (lf 8389501005) (lf 13087473688)) (node (node (lf 2080563219) (lf 1144013269854748700) (lf 2080563219) (lf 2080563219)) (node (lf 119311039013061) (lf 9298113876334496874550) (lf 119311039013061) (lf 119311039013061)) (lf 8523800631) (lf 12482723875)) (node (node (lf 1368103) (lf 7379508364282998194206) (lf 1368103) (lf 1368103)) (node (lf 123709085573325) (lf 114358605185036) (lf 123709085573325) (lf 123709085573325)) (lf 3440925) (lf 1008919579315667022))) (node (node (node (lf 40134926082057) (lf 810731499300290584) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 1144030862041055272) (lf 1482805) (lf 1482805)) (node (lf 1990891) (lf 8560036937906308562980) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 44533509398537) (lf 9371954879332323426328) (lf 44533509398537) (lf 44533509398537)) (node (lf 140200551866551) (lf 138552693194836) (lf 140200551866551) (lf 140200551866551)) (lf 8523735119) (lf 1597468)) (node (node (lf 1261056275853262868) (lf 927847081589604380) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1679437) (lf 9298077853035035983936) (lf 1679437) (lf 1679437)) (lf 2072701) (lf 878301994975412276)) (node (node (lf 57727649128457) (lf 8264979101420431556638) (lf 57727649128457) (lf 57727649128457)) (node (lf 1531272257522401300) (lf 1163278) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162411) (lf 9297843639466133225488)))) (node (node (node (node (lf 1335429) (lf 9664004112) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 13825065000) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973385289) (lf 96768029491236) (lf 5973385289) (lf 5973385289)) (lf 3506497)) (node (node (lf 1155085) (lf 1008889885857480728) (lf 1155085) (lf 1155085)) (node (lf 16577388723) (lf 100067638165556) (lf 16577388723) (lf 16577388723)) (node (lf 7047274535) (lf 129753781469226) (lf 7047274535) (lf 7047274535)) (lf 3416479)) (node (node (lf 97866602414227) (lf 116553870016540) (lf 97866602414227) (lf 97866602414227)) (node (lf 97926681115941660810297348) (lf 8265006135112823734324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1657385143260479536) (lf 954849988058832926)) (node (node (lf 1302559) (lf 810734797835272222) (lf 1302559) (lf 1302559)) (node (lf 12322920481182758551566) (lf 78074452492296) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16980385985) (lf 1144014371850010678))) (node (node (node (lf 9463472261) (lf 123154966773776) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605713) (lf 900819985864507432) (lf 35737416605713) (lf 35737416605713)) (node (lf 614427) (lf 127555160834096) (lf 614427) (lf 614427)) (lf 3359055)) (node (node (lf 7527046280383705464964) (lf 123155503644696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638576115755) (lf 138550679928886) (lf 34638576115755) (lf 34638576115755)) (node (lf 15638249700) (lf 129756331606096) (lf 15638249700) (lf 15638249700)) (lf 79169333821456)) (node (node (lf 117108257235077) (lf 15033171996) (lf 117108257235077) (lf 117108257235077)) (node (lf 13893165191) (lf 8264979114614571089974) (lf 13893165191) (lf 13893165191)) (lf 7852564533) (lf 11543273516)) (node (node (lf 1368227) (lf 98966650126366) (lf 1368227) (lf 1368227)) (node (lf 6510223439) (lf 114358336749576) (lf 6510223439) (lf 6510223439)) (lf 3457297) (lf 1144021520621748288))) (node (node (node (lf 10134560903) (lf 9297996761853464100880) (lf 10134560903) (lf 10134560903)) (node (lf 92484965266054652776169490) (lf 954873077803057192) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1843409) (lf 129756331606096) (lf 1843409) (lf 1843409)) (lf 3318163)) (node (node (lf 7600770206283894702214) (lf 7822257240352062128152) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 69823216705591) (lf 139650862661696) (lf 69823216705591) (lf 69823216705591)) (lf 139104127639725) (lf 878307490654584856)) (node (node (lf 10671562903) (lf 927841584031383580) (lf 10671562903) (lf 10671562903)) (node (lf 128107668971721) (lf 9372080996614564446262) (lf 128107668971721) (lf 128107668971721)) (lf 1144050111280365750) (lf 12886237248)) (node (node (lf 126455045701766) (lf 8264952079822667284510) (lf 126455045701766) (lf 126455045701766)) (node (lf 123709085573265) (lf 90169349013516) (lf 123709085573265) (lf 123709085573265)) (lf 3359007) (lf 1135023667417153620))) (node (node (node (lf 110511187370119) (lf 1008889885857382424) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987297813) (lf 98967589650476) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990819) (lf 8560081973902582349860) (lf 1990819) (lf 1990819)) (lf 3482023)) (node (node (lf 97316511015049) (lf 10603446300) (lf 97316511015049) (lf 97316511015049)) (node (lf 1581121) (lf 139654889193596) (lf 1581121) (lf 1581121)) (lf 1144045712696983758) (lf 107214866432028)) (node (node (lf 10268893321) (lf 918844280247222300) (lf 10268893321) (lf 10268893321)) (node (lf 59928551661581) (lf 9298113886230101524552) (lf 59928551661581) (lf 59928551661581)) (lf 208915598835820) (lf 1008913530995081268)) (node (node (lf 102815948431499) (lf 8265006123018195828766) (lf 102815948431499) (lf 102815948431499)) (node (lf 729159) (lf 114358739402766) (lf 729159) (lf 729159)) (lf 3227955) (lf 9663905808)))) (node (node (node (node (lf 1597575) (lf 864770297587630096) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 17046683688) (lf 130303739125901) (lf 130303739125901)) (node (lf 794713) (lf 134151425392676) (lf 794713) (lf 794713)) (lf 3227973)) (node (node (lf 15944059559941) (lf 6715389545532692463640) (lf 15944059559941) (lf 15944059559941)) (node (lf 12282290327) (lf 112162266251316) (lf 12282290327) (lf 12282290327)) (node (lf 15638257831) (lf 114361021104176) (lf 15638257831) (lf 15638257831)) (lf 3539325)) (node (node (lf 15944596496389) (lf 11543085084) (lf 15944596496389) (lf 15944596496389)) (node (lf 125907840311429) (lf 7822338320538517733428) (lf 125907840311429) (lf 125907840311429)) (lf 7852679219) (lf 107214866432040)) (node (node (lf 1288063580368977934) (lf 900806791724859422) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 130855844044998) (lf 1114120) (lf 130855844044998) (lf 130855844044998)) (lf 17047486656) (lf 1008908582051905594))) (node (node (node (lf 10000375941) (lf 9297969740255699828752) (lf 10000375941) (lf 10000375941)) (node (lf 4362477609) (lf 1144014369366392872) (lf 4362477609) (lf 4362477609)) (node (lf 1843405) (lf 1458226) (lf 1843405) (lf 1843405)) (lf 3490127)) (node (node (lf 1171471) (lf 7084360455804573614104) (lf 1171471) (lf 1171471)) (node (lf 104466155454634) (lf 112162668904506) (lf 104466155454634) (lf 104466155454634)) (node (lf 7449960491) (lf 134155988795496) (lf 7449960491) (lf 7449960491)) (lf 878307490117713936)) (node (node (lf 954862087250813074) (lf 837768490630152220) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 99135754527527676485877828) (lf 7822320307239519846454) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1135041812513980628) (lf 12080021539)) (node (node (lf 29140078370853) (lf 112160789856286) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436448841) (lf 78074720927756) (lf 5436448841) (lf 5436448841)) (lf 3277077) (lf 1008916280780783688))) (node (node (node (lf 11208351879) (lf 8265006115321614434320) (lf 11208351879) (lf 11208351879)) (node (lf 102816619602099) (lf 1008918473160097832) (lf 102816619602099) (lf 102816619602099)) (node (lf 1925349) (lf 130857453863016) (lf 1925349) (lf 1925349)) (lf 3473761)) (node (node (lf 9346855575561) (lf 7527136356769936703512) (lf 9346855575561) (lf 9346855575561)) (node (lf 11732696719070832541726) (lf 113263388508236) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 139104127393965) (lf 1008913529116033048)) (node (node (lf 12282159251) (lf 1144014369366392860) (lf 12282159251) (lf 12282159251)) (node (lf 8560262142083443769540) (lf 9298113878533520130106) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1693418338862825560) (lf 13826023502)) (node (node (lf 22542605918217) (lf 7084369466302363254814) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085524113) (lf 96766418878476) (lf 123709085524113) (lf 123709085524113)) (lf 3490079) (lf 1144052854756982908))) (node (node (node (lf 684626317392527492) (lf 6346391613663047041048) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16443154611) (lf 109962706092076) (lf 16443154611) (lf 16443154611)) (node (lf 7852564549) (lf 129753378816036) (lf 7852564549) (lf 7852564549)) (lf 3252619)) (node (node (lf 114908697043081) (lf 918821190502694940) (lf 114908697043081) (lf 114908697043081)) (node (lf 175926223028272) (lf 8264961099116549947444) (lf 175926223028272) (lf 175926223028272)) (lf 139654017630414) (lf 112163272884252)) (node (node (lf 2080612379) (lf 1008918473160097820) (lf 2080612379) (lf 2080612379)) (node (lf 12249124497688531337228) (lf 9298113888429124780108) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16980549869) (lf 837769597188259894)) (node (node (lf 8633913990596238000266) (lf 8265096195010743402526) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 581655) (lf 1212436) (lf 581655) (lf 581655)) (lf 3424567) (lf 900799095143366672)))) (node (node (node (node (lf 1597587) (lf 94567664025616) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907620) (lf 900818886352863272) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 729113) (lf 134151559610406) (lf 729113) (lf 729113)) (lf 3375433)) (node (node (lf 81000834017446539126980612) (lf 98966247473176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405017) (lf 138550545711156) (lf 12282405017) (lf 12282405017)) (node (lf 1908841) (lf 134152230699056) (lf 1908841) (lf 1908841)) (lf 3441023)) (node (node (lf 29139004465157) (lf 12080021532) (lf 29139004465157) (lf 29139004465157)) (node (lf 8412634141899923931268) (lf 9298113875234985246772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007157) (lf 123151745089571)) (node (node (lf 12751986830) (lf 1008893184392364062) (lf 12751986830) (lf 12751986830)) (node (lf 130855776862350) (lf 6493992579054663139336) (lf 130855776862350) (lf 130855776862350)) (lf 3260675) (lf 1135014320964337722))) (node (node (node (lf 13221666949) (lf 7379517363785671557136) (lf 13221666949) (lf 13221666949)) (node (lf 105564995944592) (lf 954865381221548072) (lf 105564995944592) (lf 105564995944592)) (node (lf 2072781) (lf 1704016) (lf 2072781) (lf 2072781)) (lf 3473749)) (node (node (lf 87420906365067) (lf 6863008534118911098904) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564735) (lf 138550948364346) (lf 1564735) (lf 1564735)) (lf 1941613) (lf 1135014318145765392)) (node (node (lf 1677910035) (lf 927840484519739420) (lf 1677910035) (lf 1677910035)) (node (lf 128106595147973) (lf 9371864823832450269238) (lf 128106595147973) (lf 128106595147973)) (lf 2023543) (lf 12214255651)) (node (node (lf 1026919682631049378) (lf 138549069316126) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6510223433) (lf 93467883945996) (lf 6510223433) (lf 6510223433)) (lf 3490073) (lf 954875284275494988))) (node (node (node (lf 1122313) (lf 711652306021744664) (lf 1122313) (lf 1122313)) (node (lf 102816619585683) (lf 1008919572671741992) (lf 102816619585683) (lf 102816619585683)) (node (lf 1925351) (lf 134156391448686) (lf 1925351) (lf 1925351)) (lf 3162467)) (node (node (lf 44531361898505) (lf 9371864807339775852568) (lf 44531361898505) (lf 44531361898505)) (node (lf 106115691372703) (lf 139651667968076) (lf 106115691372703) (lf 106115691372703)) (lf 1135037413930401964) (lf 2684641308)) (node (node (lf 6715326495144419672198) (lf 1008908577555300380) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8560262142083443769480) (lf 7822320312737077985344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8389615723) (lf 16912449571)) (node (node (lf 57727112241161) (lf 8264961087021922041886) (lf 57727112241161) (lf 57727112241161)) (node (lf 1008921229322158224) (lf 129751768203276) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162407) (lf 684626310882066448))) (node (node (node (lf 900803498022609030) (lf 7822131139562495524888) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1499191) (lf 138550008840236) (lf 1499191) (lf 1499191)) (node (lf 15638241445) (lf 96768163708966) (lf 15638241445) (lf 15638241445)) (lf 3449251)) (node (node (lf 936828446616682632) (lf 1144001175226662940) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1597507) (lf 7822257255745224917044) (lf 1597507) (lf 1597507)) (lf 7449944145) (lf 123158389325852)) (node (node (lf 2080595979) (lf 1144027563506122780) (lf 2080595979) (lf 2080595979)) (node (lf 130306155323533) (lf 9298167936022699835476) (lf 130306155323533) (lf 130306155323533)) (lf 1720444884832075838) (lf 900827140072210486)) (node (node (lf 26941055131661) (lf 9372080983420424912926) (lf 26941055131661) (lf 26941055131661)) (node (lf 2023641) (lf 130851816718356) (lf 2023641) (lf 2023641)) (lf 3391803) (lf 711647908646338576))))))
set_option maxRecDepth 524288 in
private def p22658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58a70bcd6f0cd1385621881869c27059c6cf860a9c2310440908e0f8a620fa2706c61105f1370616482f299fb144c336c66f0cd91cb60a28da28beb1cb44d28a7d05d20ae40d98cfd0bea0aea18bc317008517d61248a011b8236fc32a867f0b7a196432d86830ca21a6c2fa8a01082e29c444a85451c1215626e0c1b305d2053c0d1808d1b7e196432d8683082e07d425e8d990a7e129c2ac4cfd8a9a33f46cc49ad88263702396ca8114ea1cb44d28d691359382e6df8d918cb2196c30782f8935b3494154472d8e5a0b944d2472d857e1cb44d68d779aee36fa396c2bf0e5a29f46c888948e5b0afc0a78a0103361cb440f8a7d046a2e4e6ba8dbe8e5b15040618a010e5a29f40e584171b7e196432d860f0d060bdc2ac84ab03ce077453b8075172538260a2828503be05aa6f6c5610a8238026aac5550d1b37b43464d2f858605041798d2f1aa9381e6ac86089c0b04646d685bb02cd33f61738cfd1be5380e2b28e0185a233726ffc41f023637f62948dfb87d237e66ec85549bef15746f84df5823637826f9c15b034537c62958d3c9bdf05ec6d64d37882e332c2988d369bdb1a3c33d4deb8b96196c34a463b8aba150420885290c7537a608d81411a89379e2b08de58a5615aa66eccdd0325378e2588c409bc314a41f44d87883e14a46c34ddf8a820b146b14ddd8bae064a696cd2d05e918ee1f4863b0c821a3c32d867b0d3a1a546edc5510af613e42b44dd999da19ea6ebc07100d600826eac5310aa9374e2638cbc9ba315046a44d3d882e34f22ffc68f0bfd02be01780ae9b9f1a6c2fa4dcd8cf615526e5cccb0a62355a685cd0b0be937266b786788c871a6c32183fa8a9315242a584709aeb35d417b4dc7886235aa308c6130c21371635086358cde18d26e1c11b0a5235126e0c11b02cd336e1698cda99a315146684dbf882e11226dec5450aca0b3c2be8d71089133f667e82ba9b770b041794db9849633626dbc4a5098e32ca6dac2e9033936ce20d8db1894a1562222c415077e11126d7c55d1ad536b608c81869b5711fc0df4cdb8aba336c6644da9880e369e16d819c9b4b35940a0865d0326176630985d88bef19fc2fb4da3883235940b38da18caa367e33f85bc99b7336c6b54d319a62064a6cec68f0d1a15b26cdc60f0cb619642244d61859235846b64d2d9a5a1a626bfc60705e135ce6bf85ce8baf175c6b982f49b330ba42c34d97818e0e626cac08f01f9364e32d86589b2310646c7cd77089136360bd81869b17061c2ddc5c50b7534a60bb81411a52064a6c4c1411aa902060ac832d081101fe03f80090101361e08d8d409b0b095c15b4d838ac215aa6c0c257057135fe34d86509afb0b7c6b34d7b8892194434d85cf0d32338a6bcc0bf033535162098d448bf7184c2fd4d7785e635d632c8d738cb6183a6b8c6511adf1a6c34c4d6d8a8e0b242be4d6b8a8e0b4c2be4d6985ca359e0ad819c9acb10642244d638afa358634c869b1abf181c1794d5d830215840a5824b059a0ac42ff868f0ba2064a6adc32906bd3566347868c9aaf33bc1f44d55858606040c94d538d2218f41f44d518c82196c34a856a9a9f18ec310c68f0c4118f633f863c9a9b10346a5c3e919de332a6a4c55d1a5615f46a3c68d0d1e1a726a2c3e902ce350e31d868f0b75338e67181929a830fa431e867f1a7f171c0c34d3d8ad6112431bc6370d1934ee32d85d69a7333940c345c58d1e171269bc5551a6b196432d86829a670b1c6698d3185e634be2e78d2d8d36181a695c55d0ad534a60c38d278b9e1a6c2e14d25829e0672691c41f02d5348604584e28bbf01a42ef86870b55127624e849b0811347e25e84f083a306bc24e81d09a3706bc15282990812127468d4d1d8d0616fe32d85be816b17ac2ed4003834a093c00181b8816302c400580b49a37016c0e74d19811a07d228cc1b304ee14641304d17870a02ca68ac10d006e04ca689c32d00410c3e18083e3061d344608681389a1f11e42574d0d88f612ba0e8c05b03a10fae01f83ea9a171a6c33c459b8b36001a684c48509b50c861828383064117ae34385ea8b8305ac2d4c5a90b81341e18283208ceb199c33a4d0580ae073a681c1cb039a004c22f81f89a0306b4020848b038517c624884ae8bcf12ec0fa45a18b4217c22d6c5ad0d0e179a2f6c5e10d1217b230bc6770c2d33fe0d68041091607022eec6770bb900ae23a802b037133f604684e3897a07d226fc4df08ae138a67dc69b0b9d33e624884ac99ef0fec2e9867f0c8932f61db84a519790726023848f039133d604684bb03f133ce2a0855919e30bdc5d1c67d0cfe182a312c4a5094e265a259c66f0c4912c625984550961121e2108408869b07740ea8ba2867f0d3419f840886c312f4279435b86c20ff41ad43eb860a0fac243832099df194c676c68f0c7533ae0c2863d0cfe171a674c18519cf111c672c5c50c6f1a3c329437386c60dca2d3c5a70c6d338e1fc857c99c30ca41e28398873b0f2c194839c99bf0ca41e5839889ef10d421c89f889eb13dc22f84f499bb15f466dc5d70cb61a8a66cc17b0561335e11d83bd19ab026c0744cd382ee3332267c4cf09a611c2668c24b0505333e20f8554999b0b1c6644ccb881a1122664c14b0325331e1e18cc588321112661c46b08ae00f40e24cc1821a098265fc0370159) (q (ReplayFast.packedGroup 6 0x3bfe20381a29dfb018c2528e9a99930b340c0865119f633226edc55d0a82376a760c0b91d820e3a740c0b90321246e263891a89db018474044eb89da13ac2384efb8192066a710c1771c413be6317838c9def05dc0c94ef58d1615a2779c62d0d453bc673483e49ddf14ec776c533024230222d2c5a50d053b1e76381908c03118429c42b18562180434b4eeb8bb21a12774ced91dcf33942244ee58c521552771c3cd1dc30ca41cb4edf894e156a76ec6531b9b17146ac8dcc9db710b41ba4ed982ee061a76bc6951b26112a76ac3630c353b4e1ff840702e93b4619286668ce310341da830b0ce13b3e2558e2e9d9b35cc2234ecb8916341a764c6350cad3b1e1fb838c9d8b0e943334ec3859a06046644ec1885e064275fc32907b93af61ac830907cd3aee15f84e50b0d3ae60a289ac9d6f153417585869d6b18ac2e44eb38aba3aae2a08eaa9d6315742bd4eaf82ce3ab61fc85549d57139c2bd4ea9893e0d72753c035005e0e1a752ce110a6237e2751c42d0af5371e67d8d6f1b8e3882750c69d1ab2360a72dc41f1cb53a7e2ae8e9d8a8215ea6b5cd6b1b92333a74dce8f1a3a38ba74cc4610a6d09660ab825889c702342714e97897e144274ac5651d2715042be4e9186520e621b7c36f0a213a3e0a2816a9d1b00d418e464f87ea15420aec15d0c9d3a2e0a0817703213a2667783e49c8b11240bb865119f60642693cd270321355e2988d568ce30f9c6768653088d1966185865907cd169e1c5850d0b4e19c2310c3370c420dc271dc155004137b62a0855d0af9373670a856a9b7b131c288425984b2043a29ecdd907c914ee29e84590a753516209852907d2351467683f91b99355e6ab84469b5b168c3234d0388fa0c7a34dcd9f0c52107c71d89ac8d1f350c0b246778cee1542344c4c70a191a1e2948cce8cff010424581c48cfb34d4226467787ea0cda337c33707ea1562333c363071519962e28dac8cc7139c1c5405380a61022330c51f0cbf04441f6465b807a0fb2327c157004119360c08dec8c9706047224613882e36f21a6c1b11a0507260ed834c834b077c0e4402b834a00aa129c1ab04a509460d5825084ab06ac12a424f8356093a0f5c1a903d507b60d481ec861b0c0418641b9834a06e2300c6130c0110ce32d84328b4b196c2d245cb8cb6172a313c65b0c4d167633b859c8b6b19dc2da46458d121912315c66f0c5516be33785ae8bcb19bc2f243fb8cfe0fea314c67f0cf916ce34785b282171a3c085461d8d1e18a230dc69b0c3917f634d85fc8c0b181430d43278c9e0c9a2dbc6670b6d192634386488b371a1c2cd44538cc6114a324c65f08a5191e33284528c8b198422944338c9a10ca30ec649086516ce325843287f719141fd45a58c8e0fea193c61d064d042e2d9810a800f1694003459f8b3e001a2cec59d000d38062b281811c01333e2a28cce9c9f10ac7274d1983623462682c1af1a0934860d88d2099eb06c467a4e8789320d820e2c1ad0389070e0d681c286370c1418d41bf835a06fa0e0c1ad038106f60d681bc83a706bc0e941f3836207ca0e7c1af039d07360d781cc839706bc0e5431d860a0c7218fc305063d07e60d881f883ef06c40fb41f5836207d2131c1b304c509960d9826484c306cc1304cc1836633026f9c2e51be53a160a681749d0710bc1c64e81828a368620c816b1b4233122e0c5c10cb939fe6e485549cfb0bac6b34e7b88f614dc73cc461095d38fe08e8e3e9cef0ca42044e7580be0c241ac4d4f8a66353a739c2390a2539c62998e349cdf05dc66d4e6d8d2a18b632d862c9aa7190434a46218c4218a26a7c56b0242354a32ccd4f066d16f66b286590caa196c33f86830b7a3942735c41f0a5237d4734cdd90aad399e05f80c3004137d620f8df49ca3107c03384ab1ca139960a78db49cc715142aa4d3d8ac234f26f6c1411bd9398620f80670956397e0b58e5d9a3a156272dc5410aba14ac6aa856a9c5b19ec2a84e2b8282064a6d5c11b1b192a360d68daa8bcf29d42f38e2b0b1229f22e7c4a70b9d179e53a85e71c5a377c21c8a8c9cb30b0c69883f30b9d2a2e2538c408bcf38b42f384391515188e33f86229caf36840b14e558cba36342e6c6130b99394e08d81630b763632728ce3b02d5393e0a7807502e9377e2b28dde9c9b156433c86998d361a642be4e4b858a363a2f7c6770bdd392669a85589c8f159416785470af935ee2b2817b05a233766bd83f307e233726dcc565059e36e25e3c09b178d391620b856505a235ea6cbc329079a365a717c5450ab1187e317861e8beb026c0c445e78bea29d47178177140216242f38a809c870464709ce1305f1179e16582371bba0fcc2f34e41823238fe2988d449c7b046c6a245cf85ee181c305869b0cfe173c33e81931c770fe42ac4e398b8a182219dc325067519ae28a867d0cfe19aa71bc23705ed38d60908d409c670c2c19b4e3184da061a717ce2d14f9168e003864f0b4538b653a8e2b8c1e2802271c1b109c538a60a081668c1f36fc32c865b0c1e389e11b82f89c4b01840b54e238222061a710c2d31991387e0ba8153054938762158075020e041404480b3007600dc1ac8e1b880a05d22fac4390be938662ac84e719fb33f434046418cb619022d8c6130b6118be34d862e8bcf129c679416d8362179a0b1c16d07e6) (ReplayFast.packedGroup 6 0x40361dd8377201a3f426a7ce710862353a80bc40d1dd13f2e1b18fca8e6b0c14183846308b6108c80b47318e621cd426587c28ee740743b685290ee5407e231845b095d4076298852b0f9d35462998d508e63131c2648730a0371a746ac85689de70e9c779501188d20c1c23183cf20214066182830708c6116c21383d7202f12bc1ab501587a6320a809cd530add4046278839698cf13c41cf4bad894a1b425d3c4e70ec907265ce8bad0392319c0f08ba6a01f0c14183842b06b9338e1688ce2a0170fe40c947bd860e1ece2a6900a87570eac1d283b50f650eae3de83ab0f614036315865699070c141838c6f80ea10ac1ac4bad973a2eb463781d71905402e0a98408a013342c66850078f8a1eec18587d0a00b150469b40c181820e626dec3bd1b79400e6b28d711c8d40062258d7303293cc620f8f311c5d3ffe20f8545028a38bc33c8dcf05090c8601d848306413ff600487618016034a15ec7610ec611c20d3c1f5057905b6045816c834b069c0d2423f81ea08fa3e3c0390f8d3fee23f8ff9807207027fbc49703993fd628b82549fe7078c1048a009fe3125c14881cc8b6b16d42f44fef830238aa7f6c03303813fae22f84dc9fd3125c6874e5f892e01440e941eb896a07aa0dcc1411cbd02d612780b50371126624c81cc9fcf0b4c5574fe580ae072a7f1c051039d3f8602881ca9fbf0cc41ec4fdd8932073a7edc2ef0b2d12de25b81ea9fb303540564fd78ace1642268c4d108e13f560bb81849fa7105c2264fd1881a111a7e7c4991a093f3602d805707313f2e19283ab07193f2625c84d89f8f10542264fc580ae3e621f7c15b05be06821c5c6a10d4618d46c9838b07de111a7e1c42500e204bc0ba4c9b97ae31ac1078c9a9f83129c2528a509f7f316c62bcc330a0e315a7dec213007202ca379c4a50de53e1e2a08f869f7719b432b4ecd887a10fc6834c61866212b25d2c4a712112e7e2528a1e973b2e7c0f181dd03ce2e725cfcb9f03ca07645d24b9f98c22e7a646cc8d18ea07f464c4c8f98ea2f741048c9897ab2e6c60e81d71829080e1018c8f17aa08145e74c8f840e3b32101cbdf18ee080c6474fb98012005409a4fb7882e0ee479f4fb583b2077463547c7890a07023dbc67d077e0ee43d8467d8f6e0eb43e34557882e19f42ab4fb3891206fa766c20f18d1064676681909f6333940c44c6183be31827d7c417094e39242244def9e1637ba7d6c22d036e303a7d5c485037d3ea6249854e9f4f15e479e4fa585c6191a065c3b9088d032606580c900413e8e17e8c289f43022c0564f9f88c611a42794f9d9c92111a7cdc45709e53e660e9854b0932161a7cbc4171e0b3c142244db1882e0efc33e8db09f2b069c0d582849ea33d443294f93883e059a77ec41f1df93e46216838a9f1f18a46d94ef386c6139c1ba8ef30af53e3624085389f1714046224f898aba3e1e2aa8dc90af5399e22f84ac8c8f0554733819e86cb0224068432786c60d94321864700920c9a199c3b50832368419986429f0b1004202835c9f07333c69a8d649e6730dc5fb8269182135360a585fb9c8e17ec799415582aa067269dc5331a9917e6166814b19a206042fc8d3b03313e0616d819e9eff05546d34f7d8aaa1a342b74f7b82820242003c097000d09c67088121049609c27bcc02f01593dde1b1838e9d4b10447524f759dca174a7b9ccd11ed73dac7614e3b82b238ea331c3b706c60c943314db99b7217fc34e8e4691b7104420d88da92af15142a089568b4b16942ac4df98a5237e2735c5451cd539a673483e89ee3051471e4f6f898e15842b64f6d8a8237fa6fccdf907c933460a58cd09ed734ec2fc4f698a5634f2668c2cd19a13d9e21986948b4f131c1b185a69aa335441f445f381a60f3c06642718be609c27b2c4cd0ad933d610e8cf5044d3d8e2a28541169d35562958d549ec314ac2948b1c9eb73d6c7b18f6119113d8e0fe820917a93d861018bd69eb731ac7ad8c689ebf07f41058c8e9ebb081464d4f5b83fe2f3a7accf5913620b445514f59859e0b4c4d948e1882e23827abc03f1a0d3d566e4855891c3104420f88e0892b125424984089ea737641f44f518c3a0dd210bc217188d3c7678e84469e9f15042a2884a9e9b05140b34f4b88223d262988dfa9e8f0c2c1f348378a6220da7a2c2d315553d0e2958e7f8aba39fc2be4f418a8215145a44f3f8cfa155279ec5410a8a232279dc5410a8a2d3279cc41f0c52367c2ac83f902cd3cde00581f4842f30dc1358c1082db085c0b64f35806e089a2fdc5fb0d4937f62088dfc8be719042f94f33859e3342471c5310a56238a798cdc91c8d3cbe2948af89aab35546f34f2d8a8a37fa795c5451cfe391a794c17b03112e365db8b8d01c62f92793c3c308953c961638d8e9e4736fc790cce51db13c0e78183569e3f04640b34e038a8205040bb8e029e3b1a6432848998c96226278dccef1c2104ee0308162826f04ec00681369e330eec04d8ce89e2f046c6d14f158a521552789c5290ad518166c18d590ba10c366ac856a812304646d14007813602441868605000d02ae01c80aa9e2302340104f0f9996194c6768df49e1b131c1ba4d098976342269cc11b02ee34e46b24f0b99ca3592784c629199d3c1e04581f49e0b371c3284f03806a341a780c52b0aa91a1e3438d351995))) (q (ReplayFast.packedGroup 6 0x1f2c3e6854105963b9482b82f31ac6149429781470292181c30485631ade05fc82885c50b022dec0c384e90176047c6d64cfd99fa14a47bac53b188d33f6880841119fa43b44a28af919a615147ba50ed88224424876895499fb10ac0a98a9f082244244898ee513160b9c2a685871cee13944be83a719f944260bb8e34a20f0bbc882c4430b31440e2a282c704a944062988a9ea1ff2d5c87ec2c305e53c9620b8f248677131c20d84a506763dba527c4a5149d43ee25384a5148d43d618590f4a1f318bc33344b38616129425950f7894e28ea876c2c721d943d620883e4a1db151420885550d0a18441794f61a1da3d845914235846a284a879c54d05ce161a259c41b0965439605b90e49bab373c6ea4f7d8a8a3df2878c2c70296418a877c329079a4112772c2cb0a82415c17983f31dca182a876c2671ec214c45bf4dd58cf23752875c181058619dc1f98d308cef0b0c0c082f31a624184305417f8a8235bc828817f0b0118fe2658bc889670f9431f8ced096619ec33b50e9894e154a678ccf10aa9439e1618d831c0e0bca1d4c23b05f10dce1d4837282fb06041618d830d1633ec0be81949deb131c1b18ef4a0c318a4756462d85864182313c52920350cee1928363076e1a2c34a86930c5e18b4313866d071a0dd419d8515016e023c02f90e5845203f2871c4a52061438629585291535437e213832907960d62689c3071a2519662528f470cb233b41fa867b1b6541a633c8db2a0bb41a417c50598a82415a781c3cb0652109c781905c9aa341648294cdf894a41b21cec4cb06e905fe05b84e5073905f605b8cde824704746a8404b809605f40bf859f0b6e048a86ec237094e396286dc14b1a61436630582558c52367c2fb9031199e3e4c6918283050e145c08482548bbf069402385dea1af147c81b45ed846e284a12ac2550bda06922a5c54b0b0d43561638aaca1a7151420f86070c16373c3148d9f0506333c1368166a1a312941db8512a19f2b2c866c2c315790ac61588d828a73116c2368538a19712740e9509988aa42622a7c46308da153c82650c988b6118c2564c6788c60c1c2348c66a18f15146fdc4111bf5431602680cc9d97010476550c3894e42fa860c3630b6716cc34e50bf8a8215941688e4ca17b42ac59750bb88ae117c25750b984f200f40e141b980c206e285ac35309613a4e2a090b51d25137622e846b09b942de24a8d0ea16b129c7aa50b38396073402c849ca1630bec15c50af85a62ab2856d0ad05a20b345a650ad96b60b4c59750ab80c242a62538e9aa14f08e42538514949f129c5275021a0421a4a5cfc4a7173d340e1a48d02a14b043413a8260a147043415c50a18822378284fc4792132343a84ec6290ab5426e24281c28c0312ec26c447b88f61804257509988be136284bc4bb03f1424e8498f8ca12b013403b501b8aba406a841c5450a8228da7fcc5610aba2912244c48904323fe280ed09321053a060a08e809deb158480e8ef4a037406c6f6509388b2119c26c50919aba2902847c52b20ed42361d28446a1170314082508983de0aea843cd0106b5421624481c29e8715047a14f099e121a42841c4810a6d38062a08e00a10312ac185853c9f1313947c44e89882e14c4744507f8c6e360a83ec5290a562bd283dc1bb044d41e61688e94a0ef105c22486550c52367c7575075818e067a75fc35d1d7e0d6a190c32106b5030619480c09d130ed41858e89088d41ce7e48586a0e3127c1af506f846e08ec40e506d8a56414c835c68d0aa541a6336860ca0cf14a43854e0182823802832c5310e15418e1798d310c1210c46ac8de49c7f3d241fc8e3ea0c33dbc82fce0705e9417621383cb1ab533ce11b823b0fbd1a66165869907e633ca72cc1811cb1416e11b82311401416670382f89abf0b2c6af84c599f635bc2625057859634c42188d62a0ab3b6c2b646998a820b2c17b8ddd0c0e10c434c50538a561916263856e898b0b2c74984311c55130e26284c30c8934b61628d2d204d414667d8d6f032a10c4749504f883e15620dcc41f03713bc620d830b0a623bc20fbc68d0ad107160fb8457038941361838408a097028405180209d0b10940958e848a7b104429e50499a1e11e47f5432f80ba0cbc1ec4e1b84b632ae0a6810e994b054402e4c07980e32941f18caa87fb0ff470d5047865a0172807c075203e403a822c35f06b2410e23e8d069bab10446ea46f98df21bec01050418dda1bac0104ba5894a2e9270cc5411c31114e2d084528aa7154c1f8855a9dbf150427385811b8a3dda385c4110e1533f62988411046e129c67e8ede8e171294185853d8a7a156a384c7090e160082421c83b108621247b7856103020d8c7b3406f82a201bc0ba503f858a3522748c3cd1d2135262a085291a913d2620f811d1e9140f6294830b1b06354c1f2503b8a8a3eba7c4c5411f113c7e0a28f1ea073107c7125037883e3b7a74dc41f1d35355e20b8d568cb3103c32c503588f617c27aec1fd1eb940ce1738d80a063107c7174e8f883e3a3a6b6c55d1ad940be2488d0e9f7b022c7de502d806606f246dc41f11b507ce04681f285cb0b946c0451b8a36119c230902b89e6161a814c14f1b4d409e2b282c51d2540962088d4ea047139c7c8857ea02f048480b45d78bae0652810c66d0a2940762b081810c35) (q (ReplayFast.packedGroup 6 0x3cfc2f68ddd02ee24ba79fc2bf1b02435277ac04b115e012c86781411a5e34c40bb895e8097012c77a8115113e21946a8843d11593bd677a804b0b2e36fc3288cfb2066228466988649deb012c20b855b11453b9605b8ce09bc3129c11b85128097012c08a8d650282105c32a8d9f1c5210f46f080911e2e2a6a6f0c91f023a24b2262c1b303620ada025cde1098a050408a804b087a24cc78b8ae8809704546df8267055a050432a843d009640cc5558f17124137866978141022a10f44918f17157533f61e98cfc92bb25741d2895a822b3b9408a84370b31361e29586291cc51c2e2e28ed8822b00ac56285991b0e3bd429481150e163cfa08ac52908520f5c03a84c71bc20ff483881149bc310442948de0822b0ff408a83589e7f3bd4767802b098e3cfa6f0c1112026378279fc5290962291c2538c59203a315278ad0e90a4a19ea19cc32507460ce2767c4350b31396625385451c91361e767802b159a39640bb8d871deb3bd4015843515913ad620f85450b4937ae6f585db1d6a3b6a77ac02b220a2b2a6f5c4cd0bb637ac2b64ee580562b32767c02b1149396601589249c7315145524daf859a36926c7cccd0d0535066f384ab20d533366c98dbe967714a469e4b379b5e0c3434e4659876e196259ac4111e292b7620885291cc612ce3468d8288a7106c767433b88a6094a04ac2f51c720622015ced10966025419d8181005639644228843894e28d2259c09506760b0c0c0802b1a62052c11b8a34812b025414f833b005634bc458433b867612cc0158842908b0b1c0a58ddc908734cc55744b3896600ac5779033012918b621b8adc8bb702740c4455b8586363a259c02b157d0cee015893082fb14a46c1404b8282440a015c14702fa00ac2ad8161012a099c772804b053e252429490e682fb00ac21b8d3302ee156c04a833b082214a414f84b30bb62cd47038843107605f481e883e8bb734cc2ed84c70c5a15bc5158691094e42722edcd33108912ce04a855b067614a40bb829f1a660e842ed8b351c0e12cc1e58842966b2cac42082c31b0608ec82f44b38a52381c259883e8bb70e84294829f1a660f5c1e785db108b439c59545db8a5212cc5948ef516690cee69981770bb60cec21a8b3b1c0e211219dcd33067610d4596862d16750cee1eb83cf086a2cb459d8b3706762d022edc55b053e0252015c55b02c202541338ee50056012c14f8920809714a42088545058e052c7318df91bfa19e4180802d19f6373c3218ccd032e3e54025402b886e00aa127cb13145d00ae04a8ee502ee34cc0154115861214f2015c3e10a5210446a08115055a311c133901d04ee09ec61b8c111886093c2f585db099200aa772c435125a10d42ad80951a660a7c5554ed18af20a222adc4370ab53ab65d28de29cef02640c4455b8ab60a22118c23105f138c6264856e8ab738c42ad89289c63156c2638c43213e2a2c480455b82ee10d42ad8e311b0e2b62718c55b1151381e263809b077a06242e485cd0c561a5c82a462d82ee0b0c3168f6f04521a2c34a8cfb0b9606540c480b7011e040a2adc4351c0e156a0bfc17f1059381e0bb8d871a5e34cc04a8abb20662aaa467c3a31da1156e21a84c71c62381c4678529082215bc34886290ab6129c4464e07a1fa381c7b74e319a66025481988a09c1b33cc17c4e059c5216ec76c44c5882e13143288448949b129c2528a4c99fb029c0834095812a051a4b8c43521c1025621b8971012a2a5a4b8c971028d2dde20b8f3e92e310dc4b88095086a2ddc6a8897899bf38343424b13894a3102527c2f9174643a24c1c3f31d5925c629584351ee925061618d768f9b12946f147cb85862afa33bc4c7188519ce26385638ada10b41b8452f8886165204ac095086a051a292cd5920a512362959063091a0bca274c1770282107c702448d8c160fcc830428985de164a0bfc09b031205262e286090751025604a81490a762a6c2958c46812b02540a48b57163e0b0c0c089831a6643fc8758c3b168e182414485c51c6230da0a4c53b029214a46234149812a2a7c20885310cee35444b04095a20e02520a3c2ef0b31025667e817f012a051c699814916262bd42748b2105ce15342c383b7098e1294272850d0ce618447138a22829314ec0bf8cfd012a14ac2588a4f18b1051e4b88cdf1281025667e817f16de1f343e58b1f1306106c6998b47012a2e0c173854d0b0e1394532823720ba434208fc4b118b102560bb854105963b9482c82f31ac6149429781470292181c304860b0ac635bc2e286290b02061c0c48559091a047c04a4cfd882205fc29d8cfd0a5239dc6a784b1173e316273bc53b19fa05fc73b5057894a316273bc52909622e9462c4cfd82fe39dc67e4095812a36b273bca9f1aa31044298910899fb25cc832894498a7362c7c9417f82fe0db252ec91f0a1f046c44f436d85de0aaa0bfc17f19fa0db44a08d3315ea288c2748b2105ce15342c384c7094e08dc272905d0a1d13a62a082cb0aba358a1b6c17f19fa14ec29590f115ca0db46a8906d0476142c42283d718a50db617785930856054c173854d0b0e102473b84e50646414c6a8906d094e1a2c28590f914b905fe67e8b7f163e260c0bb8d33168e29940bf8b8305ce15342c384e5094e08dc17c86090c1a171433681890a1e0db4289417f82ee) (ReplayFast.packedGroup 6 0x35562a382869a7f04646944cf78776112a53dc14f033529e6177804a94ef15342c3438f87220e3c1fa8ea294e7031c2c1c399080a066a2bec141029622ec1508af887ef0fdc2be83fb0d3d0fde2188cf703310e4e3288d6f204e19542a08145059209520cbc3b11a7e3c6a0cac197032a0fdc1fc842f08620e4c6e2858294df05ec71a481f858e052c0bb8ddc8e5f207c5408435087229ec53f872f122e18ec53a811b2036225240fc81f0b1229fa40fd0590a52163448b804b20ba269444a8e7d1ee229c2397ca7f0a521044015903f134a29cc6b48d6d14e10916177856714f2207c26f8245098e08ec618472b8476364479345e189763462261c4171aa90cce6e48f9715020ccc2c58a7e866729bc48b85451b7e194c67682a3112a37d453d8333084636c453b4333922e36fc3298ced14de0a8c44a8df514f619546cf814b1f2604447c185270a42147c7478629206235cc5398f9715020b7430e86511b9e105c2a2872b0e5e10ec1f682b914f20c241248285091e069419985e1064e130c1dc83709b93105c830906314fe36fc29586550c52398c6e45063922e387c21e8a7aa0c33dec48b4d739d8635cc6df4dc99b9229c282fc58d20362a026e4c2a1112935b67318dc91ad941762b38a750056269453c84c720be29ec294905d0cf635646c1856914e615747328a80a0bf159c767505d8a5243a4500501ba036416621a8a7aa037163c53f852908220a84538901b134a40a47958a72a0370b4c80d84c7086e29e282aca7b0c76046c48b505189ce2faa81ec11b1a51408e16590509a7f18bc67d8d3ea01710341f24f47881e3d1a037c42b00dd3abe20f8eae9ea741fc2244ce3830235bc67d856519c52ed605c83b11d06112c15f86510b0e33ec31784e517693a0e1d8844b1d061942186c30d0c1115fe67d8d6f0afe1604218900a9e43088c84d821c979f08345e74f1b8ca2112a78bc55d0ad93ba62c083f520453b9e1e184ec9da710647824e838c5e33ec05c8197032a0fdc7414e0f882e383a060c3cd01813b1e1e1844c9d8312942864ebd8a62398a246c2c309193a5e83e8b470a622be2744c5611c7313242b6442d876202e43178cfb086210b47634bb5976a0ec47604d3f817234fa6ecc4e51d2d34fe7608bb587ee0e425b4c5290aa12d8e1e28ee0961f14c47088dd90aa524e612f810e822b3c84223404b822a10fc025466f976a31ec0eb8c868bcf3b9c7ea45a5882215142538f950b4a19ec1918ced1d79012e02581150cde179c21c8b648bcf045421c89390bce19bc0258ed3161e41945b44939822a10e449c466f8bce110c49c8ed3009619bc69f8b6312ca387e78d8cca9a7f012c2218ed31272179c3378e8915912c3625585588cdf105c5848b0d076a0c2c22386550c52188c50e84ab0cdd2c1e71c855892733c5c0258d3f127201d4561493992722c1a5afc4170a623d4c8744b0780962b1249cced300963ba45838d3f1da610ac70f8111082e0ee422386530b8a3b641dc8d3f0856387c088804b16be355c49c4b5f809625a2583c417160e291c5af8b5d0a62111c69a90e89dd334fc2128ed31c3e044420b804b1dd22492764cec9088d404e25585650b9d3b4e0258acb1da640ec0258a089da734fc14f8ed29f2b129c7174f1780962b2a77ac14d025205d2769c04b15493b1628f8fb69c8305047204e5d82363b6269fc115087234fa6e5c41f094e39744d646338a8218ca69fc04b1a7e2292338c11b0ce134fe0258dcb022a05dc21e8ec514962da4253811b0d3634fa762c1411e2e2b22319c663064a0fec3194ebb823a14c483b4e4d8a7e3aea5aec3bf07722d7270dc4831a0d08161028c229b97012c49247cd877e1f32553c951061625323e6c6511f8d012e02583310f9925062218596908b0c947e386510c5e3b122e7c5411c9908c601e81bc8097045421c804a832704a470d404b8462064c02585cf0bce2b946a88a9c8e8303f408383cd01a5179e21e81148b9f05dc14f90d50bda21146ee8a3307e6173a118c92f0327165c0258aa71282372c77a82a51b9636fc3288cfb19a6195c3368177085601d408a8231025a3b4c0ba813d03260afc2c38a0509ca378421f83b9155108c680781151b7e194467d865d0c22194c2e2817700ea08c408882751faa023c2f38b9321ca06522f3c2bf057108c666981770856386c0378175027a064c15f8741004208c415d81ef0bcd3c8e0a582c7032d3bd60258aa71b963c944904dcb885601d408a8153053e05d4088843d1e46105c77a89031b96243a77ac91f1dea332c4964ef58caa18a477a892c954f2b4c7ca89271b7e194467d8cd3154d3e5608a804b087a0a7c56889271aa22a5277ac53121d137562a28dd519a134c607e8107016e0e841c6494180963bd44a08f9500ea404c81e82c3030210ac69882f3027a18240ba85c50222363281ec2c30302436c4a950139f2a0b0c215807502a605d4088901305e618242e28d8ca02743744884f9592be3e548094d6385e615046b186090b8a3852809c95f1a662cba7cac115053e2c046a8843d16a925064a08ef49e7f15047d749419282012c79f8f2515453cfe215807502a605d40888f2312451a6611b84a70d313bd655a894115a5390e7dd85128097045421c804b115e012c20f8ef5028224bc54e85ed1c853bd677a804b0282)))) (q (q (ReplayFast.packedGroup 6 0x15de2bb909a8c9f0d7468081c88aaf162c17d84f50c9e277c4f389fd059e155a388c23d00ea03f45ef8e4e8c9f42b42abcca7192613f4654422180ea08f408383d701fa02dc80782a1054600f40d78cfd0856155c727806f07fa05d40a68389044241842bbc00b0e81088611081cb039108861a4909f00863c4411043898712267a2abc075047a03f41518bde8a3b087425dd097044d11c65d98c9f03ce076c65b8c85092a074a1c4ca33144a17e452040d388220fa4734863d0a8a1a445a58d83165d00f620b8075047a33f409881af201e00f40a8814d2096041c1e683a101fa02dc0a9814f027a034c22386510caa18bc3148389032202dc4c68f9513b627647bb84e70b16278a1c4c417071223ac7ca88f2871302dc49084171f2a162c7cc40d3882e08f408383a1088e195431480d30712100e4f08f9513410e2608383a1082e111c32a86290ca218bc1c48f95094e276c4ee840313b10e2620b84470ca635644ce83210a5215ba069c417047a03f405b90010caa18a406986510c5e08f41c48905129e25344a884a708070d8c294864f1a610e2632a86290a8a3e5459a890e81a7244c7ca8954807b01d411e842b02ea034c051803d044e01d4215817501a6002401e823d0146002c10e84bb06b701d43a0902903f106660468f2081a711c4069840308ae115403a823d19fa10ac09890ef02ea044415082a3027200540cc81d3047a33f428e85791faa0d6c1c48935120a2d7c4a8438985a6052c2a084170af2111c4ae8651094e35bc321890d1f320e242c0451d888614742b384408a3b1c442c5897d20b22552238c075047a33f4098840301a610ac22b82a302ea04e40cc855708e10c864d084c71331066611e8f7f033606645ef80ed064111c6201845505420a8c03a842b02ea04c409c801503a60064069823d0222105c1ad84710bcd0d6e1a081c91a020d6c1d084a712b90d06841899d1e96263a0ccc019047a3dfc0cd8bdf03f203b4843821e81a70a8c1508075085605d42018459047a33f409890ef0222127c09c8015003215dc1a08105020e02dc04780d30a3a162c17d81550332257672c8ea31cb2355c7a04711922a26145af8946833326e43888f5112ba06642ec86a51c8e0ebc4bf47118bce0fcc69340d3a052034a2bbc42b054210247d485578b1614762218440880701d42158175026208f467e8f5708060cac24a835c899f14cc5374471811e1d02201c2a1054601d42158175026204e400a81d3021a070c11e8cfd1eae044480781af0aee023c238821f0aae133c2578f9306b60d741d080ed0806066c28e45578546070c11e8471043e01d42158175026233f47ab844300ea10ac17d8d0f06ba100c839859088e30a8c03a823d19fa10ac0ba81311eae04e40868577054200540e981c321de023c03a823d19fa10ac0ba81311eae044415082a3201e06bc25781c906b60d741d080ed0806066c238871120da155a388d059120911c615082a30a3a11c40f8858b0e2223ac4828903121e3754483471185420a8c20b90830bce2ddc4c7853113391476150851d0a3e1c4420b8b770a8a179c4c84711920a431c4874577838601d411e8cfd0856403c0d782271e4212bc25d835d08e2136420185770a3918ae03a84af1f0917262a284c2826304c40d7c1ad035e119422e8075047a12bc0e487108263403c09843eb8a823eda098c43d00ea3a1480d904b054201bc0988111011e10d44cd83eb1f3a24bc03a901b011e3a14825806f0222266c0bb818b0b9218ac03a84352036023c742904b00de044409882a107d6266c7ce8aeb047a01d467e8e852036023c825806f022204c415089f313360fac7ce843515b62b8c1b18f0c9f3b105c7ce817719d13e7682c89209cb3105c7ce43eb933601d411e8e852036412c4f9842b00de04c405180a11a260444047843519fa0e84082835900ae0fac72c84170bce3f5649583a512513d464a783a5129925f64bc83a512f9349e0bb8d271fa939665758a13153a14ac6428bb303b6327a4cdc075047a3a1480d904b13e610ac03781310146028468982a1011e10d467e9063133626f44dcc9b9074a26da4cdc075133627ce1e6908a9337155c4f989cf13f63c544cf4557933627244cc89d90aae27d24cdce591ea20d8c4ed89cb1336155e2a2852b094e155a72cc41713c239644d0506d9faa1714329844aa0c7030c8598ca4a03701d4742823d19fa10ac07e843d0546406c790808d1a26418411384bb09b20c4c84c8d0f06b9418668081c308fe0d7278ac52b1e29416620b90591226396672c8446a0b3105c2a28b77088e14ac32a89030c523e5280dc07508560c547e1812f07da11ec7c2419182ee105c0c84115882e0452800c4171c893f160bb90009f33105c0a58f971c8a24527c9d0b703913d462638f5108953dc6208841716393a8e2a0854515f534d61d78b768aa3105c25284451a6a154271ac14f05c606726e4c0331b8b11fc0e141998302052c166819899cf026c6738f2899eb011401180d700d12f7e67a803d2136070c1118457011a07e2071c0e3172d2f3e5ef8bce94e33e647e281590345269621c8a7e866729f45388333134935c67e98d71204d36463178d6f071d35b683f8cca993709ec8424bdf9ada326c1048bde9adb083c1058bd6979f31dc5e78c9a9827305c5f883e31825) (q (ReplayFast.packedGroup 6 0x2c5e08d80048ad715ac6ac8e2c813302647d84aff82361d6a57bc18102f61b722d6c7c515ee1c140bd8ed488e702e4239409f8ac23ca46c6856d004e021404f85ad03d52bde2b285610fb1048e209812289672cd429484b295eb3e7c8794951882e2542052c0a500e6041a579c59d0c052a067d783f91b4529f66b281191db929ce558903b142d29be81d8a0694b73e5450b4a55898e24a2523c40f094a2da2518c5f515b11a3e207868f1e8d229e13c8cbf0439187e06c8b84871b249c494830b12590ce6192830b06c60ce430f838c80cb01944438063141501960308065114d288e6f685291d4127de221859093b712ac2e7472f8bee35522ecc4a7075e39622dbc5b71afd0bde0a28545059234b42ec82f6875b0c941d684e71f223a7233ac1191e95186608c8d6285070a0c67b4615813633dc672818c8b770b746c04195876606522dbcd6f0c5e139c1d98ee8832b0b2c0ca45b3874e131c2ae8f1709ce0fd434545358aba0d8c2d98eb28a2f3d9c7b744a3886e0f5c17e8e1c832b139c1c780b90329122620885291ef911ce04d8bb6850733942fa42718a6209c211fcdab040f16ec4d6415f802e007c0af904c840b051471241a982963dac141414d9fca067a093c11d1c1d00b6102802d182104261bd8d02805b00b40fd8cff187900b625f82051822081c01c8c23040230a42398301096a06a40fd81bd1ff612241338c41188e276c5fb83e3005a09cc61b81090a2e08fc198830f0c2a18642f586490b6e19d44dc814d0946049c29a82fd0e5e282211fc517021200b41f18473060207ec17e823f061e185430c85eb0c9216dc33a89b9029a128c09385350e5e291a11fc335047e2e5a4edc1fb007209e40de430f805a0c3a4e7c04f02de01da4dcc1091fe9081e5e18c43040e308a0ffcc29178607fc61149a583f6137a4cdc1fb016126164c2820d040e30824c2cc2703fe30c2352cbc1179208045df45d9a1b2051486945d5823635121c7c5d90d4a175431a80b909ce0e3a131c51b04c525fe71d840892fb14a42a08e7e87cf046c1f3495d808a050c0b249518a52352a4a7ce6d0ad925362ed84311ec9243e08c908e912b004c0564185823606121b9c09b06e510ce2b0852908661a546c1483781020082337c2e9057506d60da8c6503be19ba0dac1b503ca19ba2c0c5410b011d860e684990a951d0623c84d88e5f15840bd82c11b76181c30485fd0b8a0acc10381888e23395c2244667894e39ca331c0d702c918de1d98e188c5718dc315464f938e0c2c4e6433786e213e419b4233a0b629d41168233102d18ae31589d08c6f14ac29889f88c632f0406b8b948c5714a44e645ef8bde20b22fcd0e122022b9a2f7c529106d17761228a7c8b4b08ec17b41b9894e06e2122c437134a169444a872f048a29d42c68a81086a4152178c2c105e1169621b843914fe417c82e433f867e12c20f6c1ed1ebe3d7464441ed98d631dc1008c68816b031c1f740058a52360c6a990a0800742240104001800617a40f68001000a02d2001c5dd0bde000a135c26b21650fd63178d6f0cce0fd42bd457f9a8e3dba2bec637088d15de2b08cd889ef366c17a43c78aba35821cdc3c7073511c602d81ce8563158415843f7882e392a1c4ceff0b0d0d6e165857f1afd0d3e1d284471daa19421a0ca770a9a3f3c14d42af892e3412129c401052e094a137cc3b055e308a135c2971a3509060fd824084d311fc24b84ae84a707440e98059081108866088c2903aa306a0d7c1af180631e41368c70835f06bc602826b181106be137826919450496084812483330d3c258414d8a2e094a098c4c70aba198c6ce8630821b0f3c53940d380160662037c06f2162034a037d00f05420a8c0d7813100ea08f467e842b044204340378175029a098422c846108ce18ac6808d07043a002c1ad410d80ea08f409881af0546403c1108107079a03f40699029054233f4215810d1982116423084af1eae0d741968761027108860518d110711034e807803d035e04c403a823d19fa088404780a306820e2408880d3201e0a8415182fb0c8e11c41fb8af7139e2c745808f710a8a37f4591858b21862c921fbc075085643bc2c783d70b1a041482280b706460fdc57c8af50c762bea1fbcea307ee273457f8b2116360b341d38ede87ef10446fe8b0313a215f459382cd07ed11c603a842b163227245798b1707ae052c2d240d3835e403c1108389022208f403a8cfd026200f404780a301a60d021c4c075085601bc0ba814d2095034e15182a1201e0bec323838909ee162c2388f6101a511c623889f681a7129c06944f78c9e3cec7a58b4516aa35345c04471968a2dfc6ae8b54871301d4215858f07ae14ec0829045016e1014196838909ee14ac23844f789ee2d5c2fc8b46871314c42384341885601d415182a10712163c1eb8105208a163417d80b707fa34940888341144e28a431d8a228aaf296452a863b14b50d061a08557147d0d061a085570bf228c22abd0831e950e265318911144a29040908e1102f633aa110c2a1054600f411e807501fa041c05b83d70e220e2415182210e2201d411e8107079a0f5c07e82a1007a155c5ef85768c9f277c4fb89fd0a8e3d2a2bbc2a100de072c03a842b02ea05341fe806f047a0a8c07e81af201e1c44083864f069215dc10e80431e21) (ReplayFast.packedGroup 6 0x1b1a2d9c4170f4a1bc43d3908d0ca619546768d9f1c221da4172854f027a053c4d686ce878f0e24221843f0b290eae1d587d10fb21c142ea86da875711a4236846308b60af43a883c70e890bc617887b48723105c1c883ab1d9115ee66786611e990e268828417087e10f41c486f70f7e36fc329865519da18a4708876b05ca1e047ca871a87130ba423484630af613cc1c4457b8eae105c84686510c5e0e9405b8f7709ca0fd66cc84071b690e463ab83ab1eee0e4419287b087e316cc3cf438b86c60e2c1fa857b0ca20fc42234551826a15422edc4e70a8e15ea2d6c03d0e9915462738bff15fe1b1a1e8c6650ca50d3e1ee8bbc866f006c00b80d11be50b160888614812b364c065403d8dce1c0404a8757082e0ebc22386511ade1edc01e858b0ec900f6380846308b600f42578a8b066d00f63ab8701007a105c1d784470ca6356421d82c51ede1b7436942c5882e0ebc22386550c52194c2e2817b060a1b640c38111058a108c39490d707d90b163dc85bd0e5100f63ab8701082e0ebc22386511ade1edc3298d590f7a00f43ec85ad1b0610ec1e8403d8f7a1c043ab8417075e111c32a8629060e00f421d82c508561ecc1a78f95066d0d3e35e878c866f1ca459d871c858b1d5c38083af0f7a00f4162843b088643241ef8cad094a1ee459d87b4858b405486485b7188100f63de8757012a1c0401e83370f7a1c043ab8417075e111c32985c508860b1201ec7bd0e021d5c04a8417075e111c32985c508862c6401e82c587ba1f042a8403d884a116c23484d918860b1401e8730866f105c19b834f10890cde20b83af088e194c2e2817b0f861f3c19b85db0f7200f435c484596761efa2a8c44308822c6421282c582f60c140c3811107da0b1428f85451a7a15443dc47c188560c1418388448f7b02542c587010eae105c1d784470ca235bc3b287b78aca3aaa380c75d0022007c00d80170e022c6c04a87010f6e10d42c787ce8f6f1d5c38087b70b1a02523dbc17b086a1f4429a8733886e1efa38cc4e717fd1c0604a87010b1e11a4236846308b60af2380c3e108da116c04a858f0a6e1d5c380858d0a521d5c234846309de1c142738c5e8e0314a42b0817b1b06145c3458d6f1d56163421b87c48df714a43e446f38f023ae43df46dd8ca6171418287c31a7a2cec6c6851f0f7e04441f684230f6216f438d434f82f615841a746bd96761e0a35cca7f16761cca2e3c11b17f516de25284a70e31113605c83350d710f6636a85290db10f463e885290fb10bc629487b8858b0c141f6843d0a3e34f43c6409587b21d443ab8011003e0c1c00d8017012a0b1417883af07a2410422686c308561ecc6b88704889b004400f87570ea20f6404a82c505e2006c00b83af07a2410420b844d1ae219443828cfb1b121b721e8c417089a19543148f950dc50bc66df86530b8a0bc46d5900f0d8d0bc63ad817b1b7e194c2e2818702220c1421183ed087a147c69e8762858b0f6404a90190eb905261b187c0812b0f643a88757060a0c1c17885b7058a05ec04a86bd084e0f440a486a91b56046c72985c71e72017c75443d18d8210dc2b2902721821aea0a4c7bd0b121ad456e86be812b0b140bd841107a208ec0a48d2d0dae1f5421587bd0f0e15141608cf1012a14a404d87d3087e1f021e8c427058a05ec11d83d102921bcc37d870101361edc04a82c10f191c0620887c30f0214a42a282c119e11bee11d8d2d170a1edc1fb87bd0da51bce008801b04760f440568d2d0b120fdc04d8bc2829305246d5443385820252162c6ff0d561044008801f0036005c1e886f706c60b143808b250a52360c21987050d222bdc3148e631cfa41022dbc2f10de61bec21a86fe858b08ec2c48705058a16da379c2f107b21d443ab86f3105a1f2411d8d2d0fa20f443df87b70b121f3a1e8c427060a0c1c1e88845a03e0d5a3dbc17b0a2d1bce21e8ece87ef1f5421b8ade85e30f643a882f107ee1bcc21e8dbf0cba18441d4882c8de736fc32985c51b1a04446ac875b02f60c14211843b07da147c6c186bf0bea1f0a1fbc4170df61aac76386531ab210f43808f6f08761bda178c75107b21d5c008801f0036005c37986ab075e08ec1fb844b0e0a197430887b705e241023dbc54d0eae2ed436ec6dd1f3e3ada379c30702f636fc1fb8b3b0ca619742e286111b5606246dd86f30d521b0442286b48de736fc32e86111b760c1c04d86f30f6e2b7c42286d2970b0c1c3ec86d9108b10ac3d947b7887e1d8a379c78d087e1e022b5cf0b1b550f66379843d0ad621143db83d921921d4c18284a519761d54185875a908b10fc3794337875e3f4432a86230ca6187420a832506c60c2c19b88448de716642b5c751170a15ac21a8589219211b422d85370de62edc5d686d50db22efe2948c58976f2edc25287b90baa1ed25dbcbb70f9e36ac34d85c6976f17543ad46f38de61c0437d8529176741ac6c14709828a3ad22b5c4350ad5145e2b083630a2d15ae18384290f6616242b587b90efe2b743da456b860e10a43d9858908361294384856b0eb51c262c487628ad710a4008801f0036005c2b085290ad614fc2a2802b209a053c3844b8588d2118c277875716d32da42738c4496d31eec25290c918812d560258706964b004400f801b002e40fc58dc4350df12c6618384250f65))) (q (ReplayFast.packedGroup 6 0x116c15e8177017a14e439e8dbf0ca617141828e1f1be2157470a80790fa102f63e987d50ede1574812852b0f9234ac21d868b0292186a05dc2a3002d00f600b82a3002e1b9c01e8dbf0caa18a432985c5082e0b140bb81970eae0c1429c83890176398c3b984251c460fb205dc539060a1d9c70f83af0f06045403cc4250cbd00f600f875c802f007c16286e7032e005c03c829d007a0f6405d86fb0fa502ee6df86551b3e0dcc3c1903b0e3900f62368079053a116c29b803d08b6118c25786c50173129c62c403d9bd200f203cc8e10ee601e405c87c90f9e29f43b640b9872639043b740798dae1b5470f86c8807b14bc3e44017803e00f403c901f08460c140088307002e01dc1ae4079858a063c00b801b019e1d5c182801100f243241ef80b9173231345f4844d189102e63ab83af0cf900f62d682c701720b7400f82c5031e00f4211873507a60a740af853f0cca1d747628754807b16b405c82dd0af2007c16286e705de065c01e87570b6e0e442a6875d075e39646df86551b3e194467d841705fe0fe42a290011dee0b5436586a71b4238a405e80bb0c060094089859c858f16b405c82dd003e065c2d983ff072102e61d2801f88da065c22d801f086a14da00fc197058a063c3ab84690036118c00b801f2032033c16386bf017216343ec84ef20a10b1e2c68757058a065c373801f05e214a4234846308b613bc21b8c5f058e13642638c5c85e3406421a81770f9e20b41d982f10f06163415087d10daa0e3c74042f182ee0eb200fc435058a1b9c0bb81970eae007c15082f10f9e1e0c1d6ccdb0b1a1f42178c6e70eae0b140cb801f054210441788325075a1e342a2814b07f6174c710858d0fb10eb6294858d0eae11a423184ef174e317a178c1770f721dfc2c68cdb0f75007e21a8011003e04d41d686d105e21ed408d8c00875b10d41d683b10022007c09a90c9094a1ccc29486d902362ff21d8d0c920ad0eb6192843511b60eb41d886d509d21db414e87830a8a0d3c83443b1860a0c2c62543ad8022007c09a8305075a14a418585c70db10eb61b3846908b61f3c26c90c91b6d0eae2948552874b065c2c842c789ce1f120cbc5ad0756162c1d282c50eae012c16387ab0de21adc20b819701723914272814b21e61df2163c5ad0756162c1d282c508d2012c3ab84630d6613cc879875d1d060b1c3a243ab8eae0b141d2846908c613bc37387650eba139c008801f082e11240cb86510c5e35bc1d686b30ea6403c21e8550874b11a4231858909de0e94162818f0eae006c00b858f0f5e139c02580cf0d6e02e45f543a5858a1d5c1d282ef0e0a012c0ca86aa874b0b141778443031e1d5c008801b002e012c0678437015a0e94360847307ed0e960ca86b287132bd42d642c5871200f41d286cd0dde0b143cc84350f2a046c008801f026a1d5c1d587a108d2118c277871887571bbc2c486cd0f3e175421a8794874b0ec43838d690e0e006c00b83a5078e0eac1c484390d9e1eb43be86f10a8a37fc21a87a6874b1d5c38383a5080e40647cf8d9916d10f1e0688f80875710e41448707074a101c234846305d240aa1d2c7071b6a1c1c21c854f081610841d28da7033a1eb43d387af057e25f21d2c54f08420e24177843907550e26383814f07120e941d884291ad2153a1d8c2c50eb90e963838e6507131c1c0a782c5007a1e64214904d071216140ce4389807a1e843ab8439086e0fc43c942c58e0e0e2401e82c520521d32162c03d058a1d321a7c545028a190a162c2c505b6067c05b834f1b52110c1c8c46908c640ac2c8434f8eae10fc2c58ba707210b162d682c505b6067c6d38401203e0cde182830706ae03c41ae42c5858a0f1c28f85ad082e1d5c1828011003e006c00b8337069e108c21d83ed02220e9422386550c52367c1d8857b0c2a41021d8c4171e9a1ad21d2c3b1074a1aea1a7c757075e16b4162834f0d560cdc37684ed0dc50d3e2d68337058a0f1c6b286551b3e0d3c4168eb90d690d3e6b286551b3e0cdc221834f06e61e0c276871c86e714a475c878c869f0cdc21f86f30022006c05683dd178d0b161e384430eae004400f801b0d520ec416286d50a523f4436c8653087e187436980ad026a1b0c1b9809b07c60d3a162c51f060a108c21d83ed0d860b1436943c78b5a0f1c21e84230b66108c16d801f1ad2199428c82b88ccb0c141f6866184ea0ae230ac6150f0116ce1828011003e04cc29c83ec878f16b43ab86c71ad20f1c297cf830f050f1e6b4841707261bb42a28d348727046c6a543898e0e16b42218389072610f42ca4393871214bc3a8843f07260e243ab83c70eaa150420b87570022007c00d8017211a194431785b30e8a37cc05b8fcb0cc2199437c466185ca1984363875b0cea1cf2330c42b0ea516ce3ab8417211a19743088dc0878f10fc20b87d10f8a1c141b183a5211a194432986550c5e187467686291b3e38443ba82e50f22151475c85590db610ac80387bb06e213e446743938712105c3ab83c707261f443e2908d0ca619546768d9f0e0a38443ba82e50a9e1e440a78eb90db50e4e1e383890eae150420b8011003e006c00b85b30cc21bdc37c908d0caa18a4332854f0dda053c75e83930d8519961728d370dd119863ad8dbf0ca633b470886551b3e1984172873c8cc3153c09e814f135a) (q (ReplayFast.packedGroup 6 0xe5c00b45ad84b60ae22d3cc7d03fa31fa103c1770282081c0c245a38b4607740ed8b8a8b472e1c0f38bd282732e245e881df17b100765438a8912322a0c6bd89a6801f003c00e81388b430054004813886ef0edc18583768afb15f4514459f94ba2a6a2cecdbf165d161654882cf151d15fe0068d168afb35ec4c7457b88aa3a622a8c27b1f65152e16e84af0be2152a247c2dd187507665ea81d903be2e42246c49d1fc50fa60c885f109ea064478142d39346268431d899c858b11640e142b1940a281c1678a16850b0b4c502407f854601fa136c57f1c8d093671a8047808e26320d2c12107d1045e7b783b91dad011e0238a06808b15147c1903102263a3c022859f0b4616842f1826d034a0a12023ca050ace063c2468911056234cc52582cd008e34a42a840478e461c7c6998a4b0a8a0b340c0856102960b1429085270af619e42dc85c30d1615b476185d10ba617fc2fb85770566093425a82a3111e3a3c81881171e520a1c0428047091e36b22bdccfb1fde1546151888e891b35cc50242b1856215ec2a842b18562240c5138a19131e286c0c0848d19b628a2246ca19131e34cc2c68a1c856316141588a2b1326241c6998a390a5616347fc8b3714890ac615889911bce1a2c6b79079146e16342468a2c856335744758d5d0a56092c0bd8db90562268c160858d132915462a88a248af715ec2be8585948626847b98a348afb105c29584491ea619546c38a2a8af7263c50d8d73143115465198a692122267a2a7c2bd157514e66ac9053152114be6df86570cda08dc7d78de11c9a2e4a28cc3b90d1114361f1856889f33ac470b850c889b0ef404d84c7089a17d2277ce55199513b666f8558897313ec2818c30895b261435240f185d20ae2068c04d072a03c4046c08d01a1037e06f8be488ef0024683447388aa3faa236c0230bbd0a4e149840888bf057449c445b89721d02226c42f0862253c1ba441382f6381a203c2e320e90ffe7d58c1084df09bc61b43fb9b3e0e921fbc3b90afa3dba04fce891ede027a1f8c40d1ce10f9e20b852b1b1e398a1efc1811b5d0f76135829a87b30b046bb43c9864a12a42d343c78a56379434a86910b7e18a475742c390f20b0c451430d861a0ea21e2c4c720423dba169ca1705a626321ddc34b1d190bc62a282f087670a2c24c43b1806a386a1c3c2911fc1064622a845709e103a63148d9f1ca102b611d882e803714a487a401181d2004421b87548023064407485890ec6131c22d846906ce136407480170022006c23186e707660f3c1e586b3015a1d4c256809b094a2f8a129c2fb1a4906460748017060e11a423184f1089e0e5a074c01708d20c1c231875d01d206443a8825309e20dcc3b28397016e031c1e687070ea6408c3e64253802e03a412980c703222d52129c0e903221d441298b550eba005c7488753088a1974308830707320f243aa86e7070e1b1c21e86710eb50e1e732814f0e9a06846dd82eb0e89094e3b180e90eba005c18382530e0e031c6cb839f07321d4c27283a107920ec420a8fc70eaa194c32a86570c3a35646cf866d1ede14343a68a7b05d219cc0d186c7066a04f40b5425383221d44074875d002e0c1c1298753077e0e1c3aa83c907760e64373874d016e0b0c7e2438788b611a43ae876301d206443a882530ea60efc7e386570cda194c6ac865119f6005c18383671ede131c26c874d189e0e1c1cf84e5078d0e1e00b80b7072a3c8c879874484a70e1c00b419181d21d7400b82530e0e06441c3c3cd1d22320c05b86c70832050472286e68323094c383875d0ea60efc20a838706e61d9405b8f050e8a1b9c0c882a102821b1a1c3c75d0ea60efc129870701d2005c183838707920e6437380b7032205040a586c705421d121c3c75301d2116c2348017060e162c26c8387072e0e7c07990c901790e1e272875d0eaa111432b866d077e1d8c2638ec084a703a400b80c705f6067a074c46308b603a43a984ad162503a6359825307b21d7435983c3002e0c147e9865d0cae16c433686e707be162c3b183dd016e03a4047809b0eaa0f145b18dd9070d0f7e00b846908c613c41b98b63016e33543aa43dd802e0c1c1cf8ce109ca36f43aa43d98eba1acc3958750878f378438943bb802e0c1c1cc80c70e0e118c234875d072e13c405b87630dce10ec3ad840d1a9e391439e814b20661d121d9c017060e0e5c231845b1f921d541d99019095a32f43a943b38eaa1b9c008801b0d6602b41de809b17c10ec600b83c9098e1d52129c2390e25034e20382528113022406943ad8776339a1c9c40d07250e9620f8f4c814b0f4c052439188260f9a1c7c06d13e50e2610a8d0884db09b44dc430f88ee0c3a015c56700550dce633801686bb404400b43278066326a10cc2191ff5086e10d87c68623341422f8d1886030c0c19340078602001a17fc4110cb10bc62088df885ab106c58642c7883e3c02162c6051d850af60a78fc30c8d07ce45e811b128d065e214859882bf0bec1764149862a0c442204115822a052463681dd18f505260ec81d5194104566438c8103c63192067c1f3033d02f67df80bb817613f42808c54817730c427c8c2e80f3116473c403d85b641d200fc2cd1a7d005e00f80170ea1007e16281970055005e16286e7032e1d5c00f8017007a02ec234846d08c6) (ReplayFast.packedGroup 6 0x656092819504ab10e42c94195832a07ae08689ba832b10dc56c858915ce284457089bb046e129c1d38d69078a2aea092c04b105a07ac11d8ae9059606540928ae0849b2aec6968ae883d7162416b412582ee0d6c17a85d709ca182405b85c5073628c202ec0c300b9025e0bd8432810b0ea430485c51ab2181430385fd02f60b042b08d8d1bce3ca42bb82b30ada025c04281eb0b6a04920bfc8ad07160f240bc817f049a0ab420e85890a8a051457482c905ee186412a823b0d3e20b42c0810d07f5107669989ba871722b4126838b1ad22aaa1c5c3c902f205fc2c48ae91abe26ea126c3c902f205fc2c4824d15d105e604a8597079205e457283b90d110a1e2b285de84db031c0d1417f915a2b9c1e4817f012a1adc143882d075218242e2844d04d90a1e2c98287155634cc3ac8011137604346da82e907ea2b8420084050c8e10dc2f18ad915a2131c1d3844f00e6313c22d835e850f03545558abb0a8a051420f8dbb0582181c304860b1b9e17143148d9f050e3ca46d98f95206211b4691417f82fe0254882424d9bbe2aea0bfc3c902fe2b9c6b4802b137505fe55d809507162b240bd817f012a0e2c5648ae7012a0934572810d02f6145c570424d883a093443f441d9a5e26ea1e4c09515910e2e56c843715c909b621b8ad8849b2b2469788ac812b0254496418383ce38ba04ac183012a18bc126838b0b1609b433e438b812a060c81489bb04da060c126838b0c062ba21c5c2a30cca2aaa1aecd0b08a50936251826d049a060c04a902906b90d9e7d0821e84db0a840c1424d8b1a2b9204acabb03060d9c56c8095105a0934136858f0d762b92136c58b0b1e026c0bd8b811f623c9a126c36715b202544168183049a0d9c56c8183054209b45a38db905462c7a126c24d0b1a2e0c1518a671e2a2c82126c17b05060ef45bf84c71ede1a4c33690a714c502561e4824d083a0d9c56c84a307720e2c35e86a3082e02521c5c5650af22b6405a83fb07162b82251c58f15c90f26126818306ce2b64150826d15cd093633a841d03060d9c56c824d06ca16340868b7117060fec5be8a67076e0f22126c18305420d9c56c824d022e2b9a126c1830546093220ecabb137613d42c784a3083913d655d841d13760d9c56c8ae70aca131c2b68ce30d15128e6bd8ae4883b2ba42c58abb15d216340c182a10ce62b921b2c06f0945060e0c1892c86bb2b9c36189ba833b002444a418386ce2b641ae882d077a026c29a81830c2a0b6c0ce8159080a3e042c7858d083a0d9422782bb178e0e5c1088d1f02da12446168c4f0a0e31321b2c3fb09ea0d945e5441d905a2b6404d863e86bb22b430a8367030614d42c6810d07f60d7416d819d080a04f42008f81016e35a42c78ad9089e13143238ae9083a01cc1ac803b0ba5107620e8b7b16822db42638547076e13e220ec3a71eee18d4350841d1d3e2dba20ec41d0c6514d630a858f115a18542c68ae913762b9c7378aab053a1b021fdcae909ce2b820c1c6150b1e060c456426d84da2aaa0c1c6150c9a1634355818316ae2d1c5c18f31094e29920c1c36715b21afc0c1882d08262cb48558a3e830715741b38ad9021a1acc5968b530a82131c2ed85351de61a7c0c183fa8d670d9c56c817b04da14d45a0463f89be02c431f82448d5735f432644f9894a13e2326c8ad0d561acc55d864d13751ace5ab8e0113f11aae35f8615925a22b435586b70c2a162c5728d691e821aca102cd9f04091ade1b384408ce335642e2894c8c2b2b9430a8670873b02741ce46ab95ca1b1435586b68d8b2aec572836715b223841fb4367886e0d9a361c17715d2336c55546c189d22a6a27fc4ff193109365a28981163a36e45c08b7f055a3d845d984a704991afe2c68ae886cf0d9c0bccae502f224b235cccc91d8d05e62218ad902f210fc2cc46898a5e28422ffc5f9188d05e634485ff1c6a05e2355c58b15cd05e60bc8689054236fc3288cfb0d562aaa339c2a30ce636fc32886b919f63b0c74b46b98ca2194c67d8d591b061ae22ffc1790d121aec15085ff16911aee15086ba8d7b391c55546bb8c262aaa35ccb471d8627e2344c6b9115a359432e86110d122b2235cc67102f222b46f7829d15351ade57485410d673ebc50846ab9d8626ea354c0a920f51a9e6b489ba8d4b0b24555417982f22b246df865d0c221a267138a108cfb2aac7cb8ae882f305e415086708ceb162c574467393f227741f389cc8ce32aac81d8a108ccb162c57383e7153518be81489ba8c0705dc7a28cdd0aba2b9a0bcc92d02f22aea12bc25706810b5e0158ae682f3180c6b4862f0c06110c0bc90330b2d05e631788ad0c0609fc09b89410af20b9c54d8d650caa367c32985c5083204645fc818d02ce1c44714818705ae008c09f81430e1e1c340bc8af28cbf40e41fc8fae8cb30ebc6c8462f915a180c30a8d691575185614e89bb1ef62a6a301caab0c0622b2302ce77086238e2301cd650caa18a420c8f9514210dee1bd82268bff40ec53344cd899a132c52c45f7996631d41078bdc899b133452645f5850a30ea2f1c4a5064a1c222efd0c10f6d174e17e81068ba310a40a78174835f09840d745c79eb6087450045c3807237122dcc1b3035a06ba2dbc5451cb116ce7f28fe101f9074e0e985b18012004c05941fd984607f46144307860e))))) (q (q (q (ReplayFast.packedGroup 6 0x2140ca81a11b7e195c33684f5154243cc2728a031bc20ee421941eb810a35440c98006810b06846df865d0c220be4042824c832b065400381a11b7e194467d8cd3151e354421e8aaa832b07ac0d08dbf010a194c6768195135d07ae04281a1135e26fc1f389b0834306840f58a79000a20ba11ac005137907ae00280851379068600280d505de08d42384147802e031c1b94085828e021204bc4a7161d021600d8085012e05f439581eb053e053c175826d03420554063826384c60d02136cdbf0ca633b400282ef10463844229882c83d7006c0f583d90477183c50241eb8e5607ac413829f15221d240088dbf0ca633b46bb8e11057e153a0f5ca6f1545025e00d8e6502f902160428e7d03d502160028aad0036021411d80050a8a001c21e8abd1b76182430585c50c52049420885591b1a04447278fc0810b08ec0028aad000a02b4042882f157a025c04d843f15b502162a28005105e2bac55e84b3010908ee00d80051cca2bb20f5c00515d905f60028fda82c73a9454e401b8036051e00285791fb504fe27386588037051c09f801b02c629e443c416399e6105c16184f6803722cc00d813f02b605f4175826d11560ebc0b141959c22064e21e812482fb04fc6df865d0c22383200dc01b028f22cc002814714f222bc3f083c302c714bc443414790f235a409f8143914240ec443401b803604fe00288ae803736fc32e861105e606544504007828e001621c8ed10036050c002851715de001c73e813e800f001c00284f908222afc5578a1505823e545d18e36828713e4002800702861f2c81e88b0828715dc0a1800509a1050e003800509f207ac5574007800e006e177804b003504fe14f89d0800f050c00280070a2e04fc73289be827f21744ff87d7027e2c9a0a1c14302ee001427c88b10236362c208811b1c51050e00281431ad226fa0a1c289000a22c45578005137e151427c8eb90b521a14827849f028a0bd418480051b6a1004202844f06ae438c56a401b800e20c4002c02b09f214a400384110a2e10d400d814302c6064c2148e7d02a608ec21b830d02fa001434a81110c820a7c0ba83e500ea0e6a186c29f138508ee27c80070036050c0b18e7d1001064e27c80070036050c0b185d51cfa21e20b1c163032610dc186823b0a8a12cc4d9430d861a14a455180051766044425384a51c9e28ba186c4370a8a122425984c7156d064e41285450966209a0a1c01b09f2175429485170286064c732829f086e27244c786450d1a43a20c9cd6910f1050e2ea81431cca10dc0c9823b8a52276432286910c5243a44c841938912131c4db41438a52104421b88a11cc619ec6ac86451151006e00384f90a2e050c0c9830d066a08ec21b8adf09f2145c1d186950c82428400d8111053e393c58a43a38a520a7c1d14335853e20e20c9c51705de169417681930a8a12cc56041939096278c57d878f14f605541e2414389f214a400384110a2e064c0a1830d8a6a13e20a1c1431cc61a1430882f313820afc69241938a2e064c6b4823b853e274a0c9c4f91ad216020a1c84b13c62bec3c7813f94f6064c1e240078476050c09f84f90a2e11b43af8a9f000e0a7c4584143805604fe27c8289027e050c4df823b1cfa10441868aaf012e026c316430d9662151427684a7148507ae0f588b0828726fc06a906f1cca145c0a182570ee2001c45d41439cca050c17c860b1b3e3ae44584143918e1e24003413f851213e411d81430a5204fc527898c827f14a421a8f75053e08ec7328529082204fc1868aa2828717540a18878861b14a42b0830c82c717544508add1145050e73e823b082214a409f85d5114104fe2a28cdf0aa9001e08d84111c260be41fc813f028618243058dfb0b8a33b46cf869b0a5a06341c88163066a001a2d2c5d51e7a12cc46a4581910a17544ff457789f22bbc29ac5d51165145e21a85171aa2049228bc439086a0494708863d0d222c3c2538517086e268482989988a2f099c17785931cfa0a9227cc435024913d634c8a0289a339f44df44a3812a25a2084c03b02110d3e20f834e836b017c0da449d971a18c406e861e88e3091c614446d903e2aba22dc5530a0e15ba0bcc52b02f204642188dcd18a619ec4c14453887a1662219c43f152d107621d8a20881f19c442043fb862a0fb21e3c67f0cb50c4e18983ec87472c146c18b268673103c1d18338878b030c0a78d79021a005c6eb8021025a17421dac3b51c650ea673788a0841f083c5e1436f802200821b5c36b06dd0e6e32789c88717102424e847083e704840f9435b865231ba187c4d509a1095e175825685ef19242d5425782b6095c6f942f5935a350c1c842d797ee30f41f18c46859730f45fb830f188d0b262488f9b0be1077e60c8c2f03be2e520ecc1d918350ace10f85c3044509566908bce82ff0f840bf424d846e263211fc1211a7507ae0a2823f157d065616088a282ff04842cf417982320f1a092c17f012a0f240bc8125032a07ac416824d137629ec05b8ae90d4a169430685af086e335c56c424d879202540bf8179024a07ac416819502c226ec732858915562aec0428ae683d7065412a81eb0b1210dc56c8ae113762b9c1d38e651576284411b84a707890656025882d0476207c555412582f20f2404a8125032a20b411d82b30d4e0932159ce7d1375) (q (ReplayFast.packedGroup 6 0x1a6c7d281111672147c0248124881f35943298d590ac215b4614819f0a0e13f40638c41059231121ecc5171075033e2078820804b0dc46b286551b3e18a43298d590ca20cec2c580cf053a0f64409881d14021ab43578f831c72149c290802487b340ec41240cf9aca194c19d82e30b160a741ec80cf0a3628045218a2b0d0e19c4092843b1479146e6b286550c522a0481d80e9206e044408d87770ef22ca428f812504cb01247d240cf86760b8c1ec80cf02aa0a741378265080e146a1f0c8bf207622321ecc3f507b219ba19dc443067503861f080e088a70f8447142e5812a114a075c0eb05c9011602283a4803300642bf41398b4604e2297c5a718c514b66b28f8f0ca9145e81d881489ef40ec44844f5940240ec44b430f861e089a19dc59106760dc2276ceb902362a0451b44e3966640ec52243fb85fa30ba19dcd650caa367c1fd833b1066197c50b433b853a359432a8d9f0676134675c818c87f70a745398d650ca20cec8018a6f05f600f40cf80b7027e3cfc5074371853a050a19dcf3f14090c061808370860723f408d8882856b27bc00288fa8357380447e4113816a24aa04fc5fd08320c0c0bd83fb013e0ad408981ab06750fee72a844887cb129c79841a383623c440d1409d899202741dc8dea84ab09540f6430386060f921a7cf091b0500962af802485ef105c224865119f6134204cc0991b7d01a6294843b0129012621183fa804b40ec81890e31d1e0e941a784a1004a012417b806889b72cec04a44d19d862aba189c423062512f62a28ea4891324f44a29067127511c62c7897887cb15840bd861a871b0e341f2446d8a5214c44a244678a823d2222cc0051245115e3d180050de9114e4f6800511f10c5e42980050fed02a605483168867115c733406780ce1a3a1fccd591e250f8e2b283db859e3a4a1ecc4e3033d0f1e7758f94878b0c2430e8d590ac50e8e2958f7c852b00144944293852a0a4a1cdc00512010db6002892685330ee442a41af828210647224037801a00dc0d7417f852e0a62072c36d0df903862cf817f023a219206dc0e101ca036a1b6c0050f5103860708bb881b72fb406d8c9681c32f5c0708bda81cb039406c8bee815f022c057436b80a205bc150817321950be617c80e798d62eac0f28c9881bf039c06f8baa81af035c5cb436983f607d2031c063172d037e06f8c96863f0c7c61442df905200143f740d79786035c5f34053809e014a0dfc1bf037a115c79b41f995960014497406580ca0b7c3f041c1839a072c22a80090381030625e8361018207e2161c2c312d90d0623f85f0866b418421582a681cf039c5d780e1171d0c7e18f8be68047008c034431f81ba2e5a186c20b19650be617a8ba103ce31d217ac1e303c22ec2179c33107b50bbe608820b18850bb6198831e81cf039c06e8bee842312f41088f0685330a6420442e5805e425216fc82b00ce203a161c52909450a261448245099625e2144c4c9123509b65dd8bc507c62f32126c45908ce136a0c5c11b02f63dbc34586950c36172c320818b06d20e42099d0a3026500b60168c4284570824608420f9886083c60841eb9f660f1c0de418d887a02520c3c1b70456303a0bec4c909962372056c4c909962d9a042c17d015a06340f5824d153a02142c78a9e810b05dc04281870b9a1a5c4b88d2a810b046c042424d815a13a40c641eb954202b40c6817d15da10d4720809482fb02b40c6817d000a2a4c21a8e41024906360f580ad031a09341508aed215e038a126c18d115d07ae0be818d887210d429d85fe81c70bec61d40ad831a07ac2c78a9d031a07ac2c789bd015a06340f5858f049a04646b482df05fa0554071882f016a2bb455e8a1315c6107c2a084a71eaa1eda071c16117ee30a409980370062038c5e141eb83d602b20c6c0ad031a09b454e80ad031a09b40bc8aea84db09b416189d113a610d414442c384da05e44df42c18baa0252144cf6d012909b66be824d82c20a9a11dc095026e3bba0c9c005159906360568235031a0014588817916d506360028e5b159902b60568439031a064c4de82a1153a2bb411d9029157908ee6dc8aac832702b421c817c831b02b421c88ae815b02b40c9818c846b001454941938542164a0c6c01b1afa21e2056c0ad031a2ab45768a9d1b722af20c6c18d015a22bc81489bc831b02b40bec005159502b6056817d032606342c28a9f034337442948084831b15040c6419395622a842a2818d9d4a02120bec00502fa06344eb89e513e236e44e2418d85da34920bec005119622dc4608db911b102b62c984350a76025462385310c5614a481488ba810b10d404a401b800a2292003c43b024900160028007003606340028dbf0cba184417c817d049900160c981a1000a021405682bf1b024332056c19305de001400d804b028205dc0568ddc832705f411a418d9a72064a0bec085000e006c0d082e502fa36fc32985c5031a08dc5038dab03250636705817d800a17b4042817d1d6e139400381a105ca08ec092843f0036046c00282f90c1218342e28ced0cda36ac0c6839106d62d4211dc43d000d07ae0b082aa8343006c0b0836c832b2b046f78aa0810b006c0b082ef0551006e042801b053e0652042c1a11b7e194467d808519a608ea0cac195034202140f584170ab62a420cac00703d6) (ReplayFast.packedGroup 6 0x8a02ac1650a8a40ec59a88930b1601520b2c1650b16222c46384a7075500a61168fa28047008c04a8ccb0caa367c014903b1d72221a014c29d0052025469c88a082cb13b4464402985460a7404a801b00520594085858b2076268a0b2c01b0a520e4c0b24029803621ec4c8811b1501008e011808305460a7404a8267055a1034782873f0e86228401485410a59020e151808282cb40ec43a4083812a103414e84490caa367c00d88791d72020a085c01b021504a62218fd68107006c4d840238046162c04a81290106008c0b2819502ee09441f88a90832b006c4e184bd054227520b2c58b02ca05dc0ca82519c3e2c0a0cac3f11e1e22d20b2c01b138608fc4f440838546008c2c58165025202541338195199619543cd879d11a6020c0144195812a332c3298ced1bea228a0b2c0950252006c011887d023625442c589e88253008c2c5809502ca04a40ca82a11996194467d8ec307b23cbc6b68af8832b04a40b280230b1606520f9c01b135d065604a801b0c5606544e8812116be26820cac40d0036133c6c188030d2a364c3208447088a402c1d083af138e0c241ad89ca82cb0a8c094412b803626fa094c0230b1602542b58095167622c2085c30311061cb44f04023812a04ac0118e1f1521008e0958023158100a666586551b3e194c67685c50ca233ec0bb840d02360e4c0a08e8b030a0e441d28a810051020e252869a80470a8c04a812b0252099c0ca8331004500a6291816512ba020c0148cf48047332c328840d1e0a19546cf865319da171467d817711461d1c3a5811b072605047458f3f030a0e44291816512ba020c0118029805216ac2f5859b04a2042a0cac12b0a82228c2968ab4825304a4095c095032a04ac6bd83d9154104ae095801b03e6274c25e82a113c507ce095801b05423d6474a869d19da38444d7412b8256332c6bd865303e61c2a0cac2a3032a025469c8d7b1165065604a8ccb0ca6171400d8dab10f104ae00d83d9135d04a64d9801b80360d9c73280068153135475380a881d3118c23484f1060d01760748448800f00140ca8ab3082e00140ca805d0256049413584470ca635640bd80070252379c0ca800505320a0c21e8b66853310f442c4129800e105c002819500ba04a441a83ad1611001e095800684d710ec14c412b8252065400283d9152501761b881290036053c187801700ea393c6bc842b082e0654002840f088e194c67683f9024a3f0c095826b00b90fe600283f8881f006c7278111029e0c3c0ca800507720ebc5858b61149210ec5af812487f3384454941298252065400283f90862103c79386550c52105c0ca8005160d10c640b903b1079103e2538a0887f30a7c00d429987860a62094c01b06e206540028e4f025a04a414f814f061e005c03a8d79085642cc02ec74f00b90dc60ca800521f6378a1b3c19512810d861b3822680bb0084689805c863311141df84a91c850c3e063819a857b129c2958bb285630af404a41a38562038a0cac2fb1a4a006e00281950346006c6b2830f08320dc2187c1951ad2068c00d80050631006e0ca801a83470d840cac1a3054e39f44fb8195034a35943298ced061d063675d818c861f069421e8127012906560ca81a50346359432a8d9f0cbe280a0cac1950346208a0d2c3f9081e162c2188f270786194c6ac830f034a10ec458905307ce230a218c3f90346103c2c581950fce1f8c1f387e487f335a41fc440f881e0c3c6df865319da38440c6440f861e065420787e911d208fc6f8809508620a0c21d88de881f22c46fb830e87f3228c1fc843d061e3da445843f9861e0fde70f809487b304842774195832a068c15341959cfa06520d2c095034a33bc7e843718caa367c1b84361834608d20d2c443012a238422981a4861f068c44f419586c20c3c6b286551b3e10640ca81a3000a2a4c1b8cf1f15490d866b481a3032a0c3c0028a93063337bc559430f800a22940cac1a3054e068c6b483ef016a02dc18781951aca194409f8ab91bde2a62187c3ef016e02d445988ab075e04fc78d4265860a38ec18c84ea834700941548e7d0345096e053830e834700944a041839b3e2084704824905710206747805f2062127c04081de81d30fe4329408183063a3a02ac4f7118d009602a80250676162c79386551b3e020432f8a148103162c4584055804a0dc41e1844b0ca633b42e280491bea0494226843b1419012611c8fa2804b0cec1b8802500aa359432a8d9f0c520b8c2c5826506c20f64262866f01e207c40f7825b010240ec75c83a51f06438c35881250222147c40c83130092108c2a488368103359432a86290ca633b440986b510923ebc54080e9206e37d429f8111107e147c09284230092020471d81a286c3095c413426586760dc401280550b160a74132903b101d099620c88490ad60fdc092843b108101566b286551b3e18a4171858b047a0a740aa840f06c240ec75c83a51f06438c09281110a3e015438a871704ca28ea1b0cd6505c608f414e840f02aa194c676858b0a0e37d409280550a3628aa02ac4c50cde03c401e83f51b6a067c6d48273002e0d8402a84550876412c8398226881f0b8c6b286551b3e18a42c5840f0a0e40ec75c83a51f06438c3938729024a044428f826514a5141e6b286550c52162c51a88430f161e3454080e9206e))) (q (ReplayFast.packedGroup 6 0x1e480f854b08fe115412d8440830b0b7414e8761012a060e247829d094e0fec60e81d5182a09ec1398c59187214a41408aae8217019408582a700de12c40c18143049d060e153806f09620202085c065012a0a8409b810b0102045e0c1802310c23aec481410ba1e608f416e84c50962407c2a5847f059240bc1c7810a8103129c29d85f918b1019616e84c500ca40a4078866f03de35a415385ad04ba09dc13a827301020b746d3819f07ea10040ac83ed04ca0232040c66f03e20b74262823d007a369c1fa801709e6056422a843b2096045a032c065053a0a84040818511d626844c78875121e267a0c2c879137a26bc477813382322a02097c061047d0206032829d054243cc17e8081151604ba040c2dd0102152c23f902f1e6a04ca097c2a1053a060c097890083072894447891102f229a2097ca03082e112432a86290ca635647bd88910a56116c7d14065825e06140328183140904be16e80790102429415c4065830a0b743b0806500de12c4097824e830b01941518185028640ec0d7c049105d0616151806f028612c416e8761025f129c1518c1d07f6076c0ea8b9b182a01c464d812e8287280c50983e71429019613582a7053201940a18805132208e425383fa828715141628185133e42ac4044065854e050c0328183894e0fec11c882482870a9c2a281430306284c0dc882e830715140d7890103721fba032ca33120a019451a40b1830622bc058903b10c109ae15382dd0ec20a0c4d88545058a051413581858a8a36c43968f831b7e40ec28f86531342265c21d8423064226641dc8184858b22047d7887485070b14556828312410a6616e829909610a0e15382f702820b740328da3200208fc51a8111016e017c040828285ef23144348065118d0b1615382dd0ec2050c0a5854504d606bc7d7890084d7151411e82dd142639842538ad31d360c0c14c81df03b630720d7c0651f5e28520a1c143115d060e27b88e482fb1634042412f884a34041f682b9025e0b14660412b9f9a3f72085c251044d02c61518064810312c42a5845504d5019614e81770216050c6d28d65035e08fc04082bf0ca2194c32a80b700be373c0588064810308fc02f84190886042c14e81770122008c6d28d65035e08fc15f8655016e18a46cf817d0b5a020417e812b084610ec14c8ebf060a0c54001819d093a203a040c06105fa1d84040882482fb08fc00d828500c2033e7a78fae816318a420c84430122008c211843b0162137c17e8591093a0a640678ebf0a8a40c467f8bcf03062802085c29d02ee0244085829d0122008c17b805f047e0c1c27a843b02f90c1e02f823f013e008c181812b20762282181c5ad084601b403982990006005c19b8e908007131400142f7853a0bdc04f87611f46306c5cb81db110d0bde6b281af0ca602dc2e282ad82ee062417e8d948533152c22a866104d50a0e11e859101fa1d8405381c904e63ef415b426b8a963434189423f883205042e08d6482fb137c0be8c4282170afc16e810a8257221c6b286550c5228148718a0a822f087411381f109b1042e6d2809f875222ca048c0830216006c048809f13ea105c06586550c52100a04fc091013e020c17b40918036020c4df82a1053a020c458814101222a7a04fcabf0107045c04f808300363da44d74117813e020c085829d022e006c6df86550c52105c4ec8f951331027e00d89b30107020c04f810b1ed22a5c08b8083813e042c0418dbf0caa18a4095823f1b7e1494329423f882e2bc47ca8a1a82572bf41f38b2a81070a84085809f02ee020c6df85390ca5027e151810b02560a7404f81171ae6230a04fc4430ac2099c00d841902820f7c6b28f530ca2194c32a85c51ab2367c2b685270a42011c26090391f5e150c04f412b914636fc085829d156e194c00d86550c52110c02384c70772008c2de9037150204ac28f8423030907ce1dc85191f76112a0cac56f0a3e061608883c507d9020e57e80831199059625590f68257006c2218b292076011a085c43b0045026e1068c9681070f446b2402380aa162c0118095081a11243298083013633b4708819502ca0a8444f409b881a11243298ced1c2207ca041c095081a112404180550b160a7432a86290136042c7828a5a8217008c0bb82831551026e21f805480bb226444e4055812a015480b809500aa08fc095405580aa2a7c135805d05320254011817701360f0c02a810b081a112432b866d0caa18a454b82ad151e052c0c28e451dca2a52156d0f309ca199c5014299812a103402a84490ca619543148d590ca235bc2948ddb1541017604a840d00460154224826b0ca22a64216805c84d701540f941858a8a291a04dc3c3081a1124329861d0136131c76d840d0892194c6ac809b098e40342868f188217015454f84db152201561518095081a008c0858ccb02ca227c04a8ccb081a008c0b288b1012a10340118ccb053a19546cf862902ca06142bc80550129061679e8b3482cb19546cf86530b8a194467d81770236050474586630309042e00d89af012a0a740858095081a006c224865319da37d443c402382ca025480b802304d6025466586550c5210345478f95140509ae150809502ca405c04a81651996194c38580230a1e0252128c0a30142117c825419595423c14547416580460fdc0f940238546) (q (ReplayFast.packedGroup 6 0x15cc01b40f198a231342808c2c81cf245448190051221038611c87ee80cb00dc2c78065120210f4046c0231425019601b858f007a0a846b4858b087a02540328023153a2bb423388ae80cb0254032886f1c7e250a032cfaf0a82019447f403d806e10f401b858f0b16025401e895701c224ba01ec0231e76058a01bc037011a40a44438901142a00f404a8da7027a370a01ec4350079023617e808d006e40a401e8d691b4e04f42c68435012a039c45885411b9624c2073c98b11d23d8c6e5408d806e40a401e8d6905b60a9c262814d0b1a02340a380f0811b039c01e8437011a10d408ac0951eda2954052408d807a00dc16d8f811ad2369c0ac843701ce101409e858d086a113c15d8095011a14a408a8397210238f40c889750be23c0a08ac97b1e5a2cfa073c037205200f46b482db054e369c0ac8f7f098a16340738115086a051c8258647012a06ec11384bf01490456073803705b600f46d38159080a3e0421a844f05760254046852908223e241cb40e7807a00dc2c69029116500de01e858d006e10d448080e705822852073c435012a039c44882a30542420c7528a2681cf10d4073829d054208ec44440e7886a025422182850112027e1518084806f00dc01e858d086a025404f829d017a0b04073811b0a8217e46fd40e7964e39044ff40bd926615047a4891e813f00f421a8095006e163404f80bd15de26fc7f3903c817b3db405e8f2d13c502f60a08dc2813f24c449988ef086a02542ae85291ad6248201bc03d006e163405e8443013e0a74042409f807a00dc21a809f10f20a8c037853b0c56189408f409f807a00dc2c680bd086a025404f80e7054622c2073cf631d4a2a7a04fc03d006e163405e8435012a039c151809e81cf00f411e8435054e14ec03784290962039c5cf8bbe81cf14cc7768c9f196e05c485981dd03ce2ea205ec0bd0542219205ec435012a2194151806f086e122405e847120ca25ca05ec533082201e433d8ced071900de01e8037053a0a842c680bd110e2404073898f1346396c4d040e789d2280a05ec037017a00f42c680cd853a02c205ec0bd006e00f42c6829d0fde23bc49881411266045448f40bd807a00dc14e82a10b1a2194058c443010902264498d49112101e64ab8b3480b30de41bd403785f600da021c0cd197e127201bc2fd006e198401e858d0bea010c01e8037054601e40e684991fee072c0e8849b00b2121c04a808904e60adc10a80bc811307340e5805903a2126c243857b1fca3fdc13e8249011202c43f0811b01ce2fc2044cfe50396071c04480b1893a10dc0ce40898fb602c43f94079807a10d401e8037008610dc2c682a3012a01e413d8ecb05ad01e65ce81c9213e12c41b082270076023c86f80790112045c09785410822156434185bf10f2046c09d412f910a27fc73589e2822f081c04f88b081131f8408d8207101a18ec4054079973a24cc3f78411047218dc4954043806e00f42c685f500863f84110403785fa422401e858d088604bc21a8089006e168403c8cbf093a02143f74037811200f4153858d0852110c01b81750286054403c831e811300f4153812f086a16340b88037050a42247bc80950a7602246808c06811314ec14282270762301a01bc03d086a0a9c01e8429030605d40a88079025e163401b849d022d00de1538429216600dc25881c904260aea03cc089019900de153842921660ff401b8039066900de29d81c9213e01e41b08037123e2a844d78a8f1cde2a7a0c1c03d086a04bc01e90891ef2431422780db022d05264bd84c71315045e29d8116828702143f5412f886e00f208bc5ef188d045681c8d1d015100560e681cb08c2005413040f18c8e03460dd82208153150416340a58a82157429481f7166900f601e85908103245443088eb1da6241203fc88513c63b9c406406590e604bc3fe404384e60ae2010c07300da0574010825f053500f604080f11ad240a4153827305ba29c417e8065098a1104021807f007a005c7d280a50442223c5198a510bc6297a03fc0430102369c1fa806505ba067c2208159080a10046d480f11ad240a4153827304ea29c417e866f011a0e54054807f1ab607244478a3310363bf4528404381020fd403282dd033e11040788d6920520a9c139827514e20bf433784c50036045c01e80a703e2005c1138fa50702029402180d1022a218448289090bc6243208ac115077e249a08bc0811b4e0fd403282dd033e11040ac8405080236a40788d6920520a9c139827514e20bf4337808d072a02a403f8d5b03921fac43089051dfa242203fc405080201fc4e7814906ad02a633781ef05ba131480f854b015225fa085cc1301cf0bd407340b1894e3ffa040c06502160204151829d049e0b743b080950306127c08b814301622d2c2ea88c4816310442a28e2f0d0616fc75c80b10589050e4a9886f21561fea08bc0950822008c66586550c5238bc2a9852912a9038669b891e8103019404a80e10542020408b80230286241208bca25146612f4488408185ba019407082a10ec20bf429d8081093e152c23f81851ec230d460b81d5183d038604a81170a76020424f8137012a06147b080e11801061604a802319961954314846d0aa5042e032810b05460a7412781f10309093e04a8a13004621844828687122507c616e823d098a) (ReplayFast.packedGroup 6 0x3502018c083002e0a840188049000e01bc2a28117128a25cc47e900905a9045e2a285c91b6224ea066c2e30c8e002c0dd80a30a39020e00b8922804b363c8744007804a005c0668007053a068a003c0070106033405840e181620a8c14e888a8113224c1678088819f09c406782cf1451033e1388a27144628a2066c58d000d020e012890081030a8c2c7890312261634076891480ff010c4824061812201841518860800f020403f802501062404003829d011a28ca003c0170b16021400380cd1bde15f2066ca1b1ef6264a041c08100fe009400b8083011a29042c58a6b1c8e1a7c6cf84d0811b10f40114083810201fc01280170fd6241c4888cc70ca235bc2c58e471229020603f8025002e020404182a3053a1f7c447888d1116069420b86b910e9020e00b802500fe0204041808d018b223c1508a32811b023400380c50b160a844498d7b10e903164c88d7b0b1628da046ca2b05422232041c017004a01fc040807f004a005c041808d0b160212046ca07000e105c04686b9131d02363098f730b16268a041c815103620440038f730ffd02063f58043120e244448283c3082e15142c58915059e159478e407f804a005c03f80810122206c5208a69162e104c04a843b14ad020600b802500fe020414e87eb0dbe244c4888905083e36fc1e181450a8a1a1c328865316ee39646d08efd012a18742938521093e2e94250805f0876108c75f890b0612131c1804081802e0094481890712263da4488407f80fe0a8c44888610106223a03fc0610122284a030c0430093241c489890312221724482404385422182012c0250b1e0334021829d0546009400b858b00c201fc04080c50092107c0468aac818b03141f28846818b001c6bd81348103150406280e101010316062833b109901fe14e82a31f4e01fc2b280cf118a0b3c25385cf087a2382067c0071af60b1203fc3e111a1018600b8025008603342c5829d0546045c0678061025e001c11f807e825f42a45a6411791ce1fa408b88c8819b010c0128017053a0a8c2c580cd027604f4097841f011a04cc4a9413d8aca21bc434841707b504ee4c487fd0267255c070412f87ca1fca093c547049606a2074c017157903364af87f510d63b9c4a4404385fa010a024c54101c1010e012858f0086033407480490086033400b8127025e3cfc042412f810a04bc11c8c28825f20e46f787e8824f049c2a08f3f11a2279c0dc884c824f2c145ad813311a9012602180cd004a005c2c782a1009203a600d8084809303a40248541024e038404241278aca129c04284171af6173c16788048093012406741178a8a0382067c0cf10b503a606280e90a82045c07089e6822f129c07585410ab2105c04240eb8cf21a0c6e38d930b3903a62718b5a818b2134428883b1f2e201a021c0250b1e0314066892f008615043f780e1882e129c7248ec680871ff443980eb00850316066801705420bec07080c4819b162c012c2fd01d2009408b80cd002e045c097813b054604f455f82fb0286049c20f8aaf011b02347234127824e231a0a1cb4f215623a209ec85d10921f9c1f2884e8277009407481170161047e1678e47028a3cc408f8c92826b20141f287dc825f045c07480250162012415187e1086a02547b68832822f163401240e985fa03a40128017022d049e16782391855047e34f81dd0e5d045e2c6829d1266025c0d0893081d3009400b80e8821715040dc40ed859e17ec1f98f4281d708e43fe40e981c203a417d858d126203844918c9301d60b446b388ee81d7251c29584a7193e11ec64c40e985f61634062cc93012f00dc490408d840a1a7a040d0bd11a101964ab84c28087129c1e1806107f630b485a8b94807b0f7c477403792460b3c4994025835e005c0488024806323ec4c3895312be35744a1402581c23e8a00bc11705f600dc2c5858f006235a414e82a1002e008621e80e6802f00c400b828b0571005e01b843d00620a8414e8025006e08f42c7858b012a04dc00b80230042046c5f98bf503ba2c3c54e4021812e22e200bc8e1026e10fc49780650086005c08383a11fa2194c6768127123d005e497803d0042005c1e680e8804301b40399089098a05740108003051e043a021c43f125e238409b9089098a028c021808d06e60414040825102ba0cba046c43f00ca131405b80ed01d2094406282bb04262e740468541126502362ac8f490cf2251c09f893e8103028c1b9825102ba411a032c86710e621b429883ea808724bc09b80eb00860dcc036825080872384432803d9aca194c32a8ced0c522e9409385590a82251a018c025047a131401b858b007a16b4018819f028e0ae40618273209615d41134031806e10f401b803d004a08f42c7843f0b160ae41518031012a09cc13a8221039a3f847fb81cb08aa042a018ca13011a0202012c2fd006e163c17d803700620194151858b008624040128a1280870a742fa403185f601940188277057100c617d806500620ae4139829d029a0882018c037087a02540328037087e00c415c827504e6089c1b0803b05ad00c601b8065211210fc14e84d300620adc4538273023d00c601b84d300ca0a8c2d69089087e0a7410a811f026a3ee401880430fde008c417411f812a08847f08ff70396042e23b810a81cf02540738023133e2894720888e822f)))) (q (q (ReplayFast.packedGroup 6 0x27da02acebb10c500962b3802500aa001c48b8025012a14a466586531ab238c2023c2ef1f4500960128e7d0251009614e8007008e245c0238069004a00a44814069808e01a42118eac80d304a487982fd0ace001c034406f9e7e251a032c47f19f1011e2b382a1000e0194033843b0cee011a034c1eb04aa019e21d84de80cb159c0038fa300ca102c21184490962194c62085c50c4a05dc0c4820d1fe60ffc621406583d63044104820b1786310c1c284de808f26ac54284e91135010e79f8a88807b001c48b40259ed214ac0128906806306d45d7401f812224c200bc94500aa2c8a003c01f0b1e001c00f8031002e00f40218435012a10dc08d817b086a163458b8a6d0aae380c14382d3021a298201ec435012a10dc2c7858d1216244c01e89148087163c0218435012a163407080cf05460222021c043120a020443040178062001c00f8435012a005c4838047111a163c2c68a431eda2912023c06f0b1e10dc51d8a4320ce28f2018c007003e10d404a8031008e01942c7806902360a74151823d0b1a020c58b809700ce2ce417f8b3c80cf051403c806707ca2dd204bc3d5014e040c083804d00fa06ec7f28220810705ec21a842707ae10dc58b8f63012e020c5a78b3d050e2d0a04bc3d707d23b82041c4a7028a046c20885590cf219ec341864319da16fc19183911cea05a203cc3e516f101a614e82a30822163479e84b3118e0f8c4744065808e0a741518031003e163c032858d00d225541f2898a80d3163421a80950a52158403c867b1ab215a40328435086e04540a4406590d221c421a80950a521044795858d10e5011e0188007003e011c01b82a70b1a10d404a80650b1a10d405e809480cb1044433853110e6159425390bf1f0e217c2738112808f001c00f8435012a110c037858f086e14ec0be84b109122e942988cb68063007c21a8095002e00c4491858f053a0a8c00b858d008d012625f80ba808f10dc023804916663db459840498a8a05146e5404791aa2334469803d898e0292018c01f006200de2c680b08063007c21a8095002e24dc018886b0b1a04744b1863b0b1e2582018c017000e10d404a82a100de10dc4a4816512b2256c2a28ef0803f007c509801f006200dc0238253007a021414e8049115e0f945564049803e00c45764047803e00c401b8017008e0124042829d00ca27f44ef83e51101019600b8049010a0a7485680651c0222ba032c8e7169a107c1e38fee80932d6c4f388d10a82129c0a0841f0ab21a0c07585bf053a059c08c8b00808f007c018809f006d00f6074801f803e023401bc901125e001c0188037007a24cc1f780b7082e150425385590cf204fc089403d803e00c401b82a1053a011c00b803d0092107c2a084a70ab242fc3418d93019610fc47b404990be105c8614047928e0634439403d92c621ac20f8541094e15643418d93019610fc4ad40378062005c01b82a3007a24444af895313120f94437403d9242007c01880370546005c01e8907122a2184723841f0d46364c065843f121500f600f8031006e0a8c00b8047124600f420f83e5000e08f438187051f2a1a0c6c980cb12f6135c35482fb0c8d011e023803d083e0f9447f8181059a0f1c7154037806e2482023c007002e23d44b185471da621ac0378db112b100de0188017006e057c69282a6806f00dc4918933123e049c47740318b16007e00b80310122284c00f801700620244003823d008e0a8c14e8abd115e2bb4556815f023d011e00b8031003e0244042401f802e00c40488007047a007c3908a690e4a011c7d2800b014601240dd806480930b8c0aa8a4100920fbc05a815b04c5012651287250e4228cc15382710561011e023827f053a03140bc8a24803f005c018809115d6020c003823d003e0124171829d0546005c0188091029a01a43c2878701a23e92034c8af083e0d3c7ca867b1ab23dbc0348ada8107001c00f8049053a005c0188091047a1e5c3cc8fa50376028c10e834d0441012600b80310122007c14e8abd01c6020c556401f802e00c4048800700922c8c00f82a105c2239408c841f1c0a025c4fd401f802e00c40488049000e007c4fd8e35054d007e00b809116b22c8c5a5801f11ca01bc5b9835d19a1025e1f780b502b605541314049802e00c404880491579020e16689bc80930af454e40318062164201ec13d10e500c601e8031000e005c024823d0dfe1bf40664049800e08f4018803d002e012437186e11f4a002c0dd80a300cb12ec2e34049800e08f4018803d053a005c02486ed0dd60332024c0070a8a101c2ec892a807b00c4041892f053a0a8c432803d124100c601882a71afa00c4041804900ca261c4a1898910de23ec0548ce30cf1019603288710356262a032cf69128e192c47840498062020c0248911130e250c437856102463c5404a843b12ed012601882a705c229dc272804910e2244c03285bd12e501960188913054e0b8453b8007047a005c54584911a1e030415940498106001c11e80491ed2240a024cf6910ce23c425385bd047e07cc49d805f19fa24f2018c083000e005c150806f006201244a9893500ca2552024c2a1012e012408b8987128603b44c44117882e045c4c5901312e5045e20b85610b92251c4ed893a806338d400b82a10092001c0378083006224d44aa894b0a56) (q (ReplayFast.packedGroup 6 0x960038024812f001c04b4159800e0ad20a8c0070585034600380d081cb001c072403d800e00f20a5c00708ad05260038196828f001c1524145800e1d3a0a1c0070ef504fe0038b64827b001c42a413b800e259a09cc00711ad04de003896a826b001c4b24133800e0aaa097c007158904a60038aca824f001c4524123800e275a08fc0071369047600382a88237001c56740038b5a000a006c007217200340e1827304b232ac1544119800e2b1a03ac0750225003e22e81ad08de14dc0074117800e164a025c007009504560038459156500de003803682270db40038ac2803b001c00e40cb800e032a086c0070b29042e0038aa48163001c5ae83b9077e02c2080c00703f103b6003859681d7001c492409b9886026c5ed400f8366003a057c0f7015d039e00382de818b001c06240bd85fa091a059c0bb014d02c6002896e81572b8c1d38ada8113001c2cc406785fa090201bc037120101761e783cb062d016664b84ff1939006622e846b09b2019a007c27d001d001e07380eb02da039c07582fd000e015402c8007011602ac00c803904f202c405e8d1500b9016607380eb05fa001c02a8fbd0166016421d808881d7039c17e800701d300b40fe821b1821039e17e800703fe001c17e80e101ce15d41c440e1988630a41068bc281972b2c00d892481330bac04c40ad856a0ee404b409982b60382049c1251259019e0d681b100dd01160568005019500de11b8924804f0ee41e187f8803f132c56d401780ce005c54e8037123d005e00b801f135d005e00b80e91541005e003873b0e6e005c48f8a8f02ee36fc0a586510ca619548008cfb1b9e17146ac86291b3e3b0c2c58a9f1c72026470a81891046024c0138019008a227a074cf97002e2a3a04fc415076902767ad809c80d32f3c04f404d809a01a2073cc2904562f0a071c0c1020101f6198807c802b0a2c00a40e18a9a0a6a068c3b9077a215a067cd590772131c0ca405983f61542021c0590085000e0018042800f001c02140af83f602ba066c1fb1fd9032e0fd8288815707ec05540c983f60c42062c1fb046503060fd85e0817b07ec0e240bb83f63fea05ac1fb1a4102ce0fd8cfe816307ec66140a98376010a053c2130085029610a8042814707ec12140a183f602ca04fc2270085027610e8042812b0284021408d8146010a042c1ef00850206053804280ff0cc425840619f7a00b202ec007034d015e6578c730416325a02acc431822082c614401180220322001c0110005008e008815c803300644808023011a0152011c055082e058400c82a300ae110c03090290542008c51a89a10a8a052c80084491b6202dc3298a530b8a01d4156402380aa058400c82a300ae008c22180612052001c021805d131e05dc04e841c80bb14ac7188ccd0d29015e0038043122601fc48184c900b90156151805500ae10d429d8095000e10dc26f8365096200640218081153e287c6db8a20810312c42988cb9099a32da02ac2a30032163c02a89110b16021202ec4170745015e509801985fa001c00c84b100ea015c052904907a6041a02bc00700ae0a8c00c8a8d00862f3c04590bb03e9006602b82a3000e06fc15180070086017400c82f900ea0dac0408b9f036e3ed4631408198ea0c3464c405d80ae0a8c0038043191e01740e4831101f9017603a8081173d006600880570546003c15080070116017400c8dd680bb001c0e48311020a0dfc23981d280af001c021805d0542015a02ec00700860a8c02e8f5b00de027c052cd0f209212c4195838306fe31ba04fc2a3000e0174021852f1f6a323202bcfe100ad02161338084812f27ac00288f6801f003c048c0050dc9003e007874e81070014375406f843e07b4021400f85fa06c40d68007008607b422e846b00de138439c846f1f1a003a037c2fd000e010c0d881ad03da13740d88007008606b40f687390ae2003e2dc843b001d01a600881b11e21019e11a891e80bb3eac0de803900b5015e0e585b30382015c2d881ed06fe041202ac43d00aa10e454e405b895a088c0214047844a080c021c9170086245c0238245000a0ccc53a4047922e001453a80170bb9010e00d85dc807b2d94002897680530ebc1dc8ad6804b15340a9842507b9008602d817e803f006c48f401d8736282200bc025002e007c150829d002e001c221858b005200f400d801d00423dec6f789a8807b00f4014c08d00522402010c05d10ed005e012800708860084021858b0b7629fc15082fd00d201bc0238067049a3e3404a8017026e0242037d02d037a3eac54680390105019e0038067008d0156011891e80870a7402182d9000e06fc15d4043853a001c0378a01008601bc15089f7000e10f40118055012901be4fb8d69012e0254150813700460bf422180470ae2039c03780919e660a34147828b036e024419f8c12812f10f44fb4091836e303c60a81dd1815020e25680fd0622077c09c820d188502060db8c108043008415080250b16001c53f85bb005201a203cc22d185101a603c891280430a741508069000e35a401087ed123a23b4431810b14010086003824300d20a846b480810106001c22180210cfe3ecc118843d01130b5c04a4083928e1fc448188f10216219a010c083030e0082041cfad0fd502060348025126101e600d8a2713423dec4484069811a) (ReplayFast.packedGroup 6 0x6c02a803100af10e405a405589f2006a027c0c70b0500c6022856700a20154027800500ae05540cf80b7018e030c05f808f025e01241b7808d015200c4073805f067201ca018c027029a007484f83a70061015e29484bf000a0afc313801d0236129c1748bb302290156028801f8036007c0a14051886e006a022c0450039013e01c829f000a049c20f804f07922c5c6fa8529022a18e4676863d04ae35bc33d86911bb6046a027c4350035013621a83c8807302d4010c43900370014010812f003610ec1e4401b800a04a4010812f0036049c66586550c5210340028e1f0072005c14f8e630215012e1d780488043001409483b900420072022c0bd0019008e114800c8043001409480cb0896194c2e2801b024e047c76c80230792109406780208047001409480cb023e112c32985c51db2048400b80050252006c093829f2076042a00dc101000a006c08f8d650ca6171472e80570791008621e80b4802b0074006cc29001a00840ed8c1a801b0034011806f172e00541a090b5009612e4619850918b5008e00a807f009a0034022804f172e005411c8479004612ba027c04d172e00bc00a8479001a011485a8c2d009e02c42578493092a008c029816f00ed008e03a806d0162119424a80230239013e026800d008a0f041db8081015901366148239002a2e5c006809d1b9209cc0a2807f016202ec03a8293023900ce8798114801b00345cb80211836076c614400d801a0084110400d802a00cc059847f00a2016c02780af01b60034026404f806601540b7804f00f9016e0b9811c80ab11fc24a8c6080a3005485a80151b9209cc08c80330166036c0268157021d008e0178153004601dc04a4021802a125c1578ff71fc6073c02881990041014606f8104802b30a40b0801501a6014410d848500aa011406480cd01f9015605281450522021a028c07901a6005402a8051014e0e1c0a2405180aa034c614805b1fc23f8c22a8297001a2f0c0288033009a2f9c06c848d020605cc03e809a81a7034c614401584e630a400a80d39836077462040879fca2f9c24c80451852056c5cb80fd01ba079c0f0808d020a021c61280d31819021e0438c41188a304425b8497021211fc85c8c9b0bd2318430b82ca82b7397c62084991f15051613782b70229034e24b847f2172034c08e8c61026903de09f80d101ed050e0af8c42827700d401f85d0826f02fc0cd4135814201d40ba412381f2410c07b40d5827e0e6203dc0d500f5041e06a82f280ef035403b40bd81aa02f2073c10701cd03fe07f80e68207040c0734105820a039a068c0d101cd01ce03980e680db01b4073407580ea039a040c08101cd03d61ea80e681e70f3c07340ef81e6039a074c0f501cd030e06180e6818f031c07340bf817e039a04ac09501cd023604680e680d701ac073407180e2039a013c0ef01cd001e003802680bb04fc02e4025853e0092022c0e903fd007e00f8044823311fc85c407b866201ea089c331063503ee198831c81f30d7c08940f786b2044a071c349022503861a5811281a30f34089407380e6044a062c3430225030619e811281770d1408940b186aa044a057c3530225028e1a3811281370d44089406d80da044a048c32d0225020e0418142811f02440a240618ac2062a02bc443008310f4044403d82260f5c07340398a5210fc05a402d88fa17c2014c04109163b3200fc43f0872007c01c8029005a365c00340398aea10fc4cd80a301c1009e07380d1077a0014013803c805b044c05883b70079007e016801f000203ec051401f803e15d404780e0805b15d400f808f00ce026a00fc43f003e266c2ba800101ea03dc01c401f80ae028c02b8229005a10e421e843f003e128c09a81371fa2132c32986570c3a19b41ba83770a220d8c08984e51dc604ea00fc0bb087210f421f801f09962b6421e843f081a01842ba8573022209b4765820e80c3006c7e885e719d2194c04b842f0c3a0e7202bc57501c100b621f802d01ce266c1178bd7014600b65e1802d01f230fa016cbc30aea10fc030805700de02bc0164061887e018205dc575179102d60ad89308157161c07640a18856044a032c8f3000a048a025c163189d001e025800680ab30a45cb81e71881012649580050231000603380c100020122014c029015501260628c288073310c64b805704023ef4645402d8072310c02480c1016a00b201cc0c1007201541e9806480ab028404580bb00dd00e6060803900a90196060806501c601ba032cc29188613f4100816500ca32420b2c0c101c7022c2198368818303840ff80c101c60df40afc5751349030607380e1093a03040ff40498092315a034c0690902057a06dc10301b6039a07ec0fd093a039a0b1cc9709fa32c2000c01d000230a40b1821b02c23fa41104163800230a46218163172e03dc2848c3e82c70004614801d03c2079c0ed8c11188209a460d400181ea2e5c00e8163188603e461f850509f631046228219042240d4608802d1846075c23a84b518363fdc7f883b304fe30dc13782170001058e10d8c1103ca075c6208fe91835058660881e31881057e0348601013905766ba8cc4827f0ca4089405d80ba0e5a09ec42702250346068813f078604f209cc86d000a04e2056c295025d001e00380ac80bb001c02e4045800e01120adc0070325))) (q (q (ReplayFast.packedGroup 5 0x1a043418d590bca16fc08b8027098e15a46218561090200c402a4027894e010c0248237083e07a40e38099008205040b54019803a0004008c53b001f10d40444001864e01d40b7817100d601c413b829f003201740138089016a12ac21a819b009a003c008810f008e17dc000836f0a8a00fc015401981d20032009c0bd00d200bc193801300a20182009c019002605bc0b88069005e0c9c13b8053081201ec062810f06de022c0378481009600f2030c06f01160182009c069005e01dc009806080db02d400e803b094e154c26383bd0cd501a619380bd00b9019e33b803a80cb0afc031cfd30cae19b432a8629082e144c2ac84e50a7e02aa01cc0391fbd018601c8fd880bb00e403440078072001a000c0390001006601c801880b300e484f4055807241ca028c0392125013601c901c809700e47e44049807204e2021c039025d010601c89b6807f12cc049403b807202b201bcd85022900d60258100802b019c00a402b810a0452014c29f002d00862a68116802302d425380210056019417882e48013004400480e101c600a40ec801c8023002406080a3001705fc859400980160024008804101f500260058037006a0024252800b0052007403f8089087a044c22a81cf17a9004601b800b8872000c05a800b01ea004421a81128023120c62184c70159002e021800b086a0eea005c0b50086041c031800b1886131c0a58139002200ac04b4011829e04ec77d80fb1fb23a1400880d68017018c24182ed0012002c01d803f01ae17cc2e8801a808700a405e8042807b03c402c850b0a0632d2014c0390052022421a8eca80430f24010853c807310fc21b8088806f10fc044403185ce0452000c001154d00b60008036804300040a8401f8002248200dc00110c9001600088ee800703ac000c01b086e006c21a8001002e00e400281251c2218f43489053025d000600a80bd0036000401e801f000602d4079858900a9007e00d800101ea02b2001c01b000203d4002812f0036000401e801b000a419c02640018062006c002843500a2047c09783c9004202d4000801f00b601cc03a806d024e40f403082bf00060452000c03100a2008405a802d00020234002801b086a0f240979067027a048c09f8049074e30fa02dc3b7187d00b600d805701ce007425380ff016e08a4002801b086a0f240979067098e04f401680491ffa0d8c1d381230a2a0c8c77c8668805b006c09e80f700ba04fc01680f88063006c21b8005025e00c400d84390cee02d202ac0490036001408d813100ad00c6022801b006200f420d84a501e603d41d084bf000a04bc0248363064a1884185804c8063) (ReplayFast.packedGroup 4 0x1d404880c3194900460008017087a0042010c0d1000d0046080801108961954314802105ca14c4874801c8043004402280750142053c0ba81111aae024a00fc02f004a040401a802701da007c00e802d094e00840188062804b00bc00d8001008a001c0688101006610f40498025005100ce013801e805f10e4000400382ba000a015c09f0075009e7928002804b419401d4021a1ba000a00cc30b0075004e1db803a80230ee401d4007808a00ec02d80d5018e001c00980110009004e00980570031001e0038c3e803330fc0c780068027159c000401181e6013a007c039187d002e0a781368003000403380b4800302d40008529011210d40494001803a016405c8001001e39ea000c00b003a00040ec827b0021002e00c80130522002a00cc013022e006414f828b004a14ea00cc013001707440a4800a8027147c05a801d094e154c33d8d59000204cc08e827b0112004c0ec82911b06045c019803708a204ac743401380020074099827b03b2047401082970715000628f801900260074013802b0002008408e402b8a76051c21a854d0219009e00e823900d900660b98133023a09dc02f851f016a007425385530d021a0c2f285bf0112108409e804d022e11446e980268027004c00c811d026609dc02f851f016a007425385530cf6)) (q (ReplayFast.packedGroup 2 0x10e40028009008a002c0638a7a8017004c0074009800a004c0078001000a0564004843d05c9002600a80070012111432a8623008a006400e802309560c6401584e506460e7c0778c94800b00440028045004200d403a80a1029e0a7c77a8135003a04b425390b3002e002c07285b70105002e005836e802f) (ReplayFast.packedGroup 1 0x17801d001a00741148001094e00140808065000500161d080070069000600d8001003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22658 : (runProg 6 (evenMask 217) (s22658,get4 s22658 0) p22658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h84 h87 h94 h110 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u92 := (R (R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80) u94 94)
  have good : Claims4 f s22658 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4770 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1099,(R (R (R Z5313 u23 23) u84 84) u87 87),Z1099,Z1099⟩,⟨(R u107 Z2230 107),(R (R Z7186 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3596⟩,⟨⟨(R Z193 u84 84),Z4932,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1371,(R (R Z5430 u23 23) u87 87),Z1371,Z1371⟩,⟨(R u113 Z2553 113),Z7506,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3862⟩,⟨⟨Z402,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z402,Z402⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5603,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u56 Z2847 56),(R Z4184 u78 78)⟩,⟨⟨(R u45 Z634 45),(R Z5178 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u110 Z1986 110),Z5856,(R u110 Z1986 110),(R u110 Z1986 110)⟩,(R (R Z3236 u47 47) u64 64),Z4484⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1144,(R Z5344 u84 84),Z1144,Z1144⟩,⟨(R u107 Z2269 107),(R (R Z7320 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3653⟩,⟨⟨Z276,(R (R Z4967 u23 23) u87 87),Z276,Z276⟩,⟨(R u92 Z1445 92),(R (R Z5520 u23 23) u87 87),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7673,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3884⟩,⟨⟨Z478,(R (R (R Z5103 u23 23) u78 78) u87 87),Z478,Z478⟩,⟨Z1782,Z5642,Z1782,Z1782⟩,(R u60 Z2947 60),(R Z4294 u84 84)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5206 u84 84),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z2049,(R (R Z6784 u30 30) u94 94),Z2049,Z2049⟩,Z3324,Z4552⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z5368 u84 84),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R u110 (R Z2381 u78 78) 110),(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),(R u110 (R Z2381 u78 78) 110),(R u110 (R Z2381 u78 78) 110)⟩,Z3713⟩,⟨⟨Z330,Z4992,Z330,Z330⟩,⟨Z1573,(R (R Z5541 u23 23) u87 87),Z1573,Z1573⟩,(R u56 Z2736 56),Z4048⟩,⟨⟨(R u43 Z519 43),(R Z5121 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1869,Z5687,Z1869,Z1869⟩,(R u60 (R u43 Z3005 43) 60),(R (R Z4374 u23 23) u87 87)⟩,⟨⟨(R Z932 u84 84),(R (R Z5234 u23 23) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u56 Z2068 56),(R (R Z6920 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3439,Z4632⟩⟩,⟨⟨⟨Z158,(R (R Z4905 u78 78) u84 84),Z158,Z158⟩,⟨Z1304,(R Z5401 u84 84),Z1304,Z1304⟩,⟨(R u113 Z2512 113),Z7399,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3767⟩,⟨⟨Z363,Z5042,Z363,Z363⟩,⟨Z1605,(R (R Z5566 u23 23) u87 87),Z1605,Z1605⟩,Z2785,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨Z565,(R Z5146 u78 78),Z565,Z565⟩,⟨Z1889,Z5761,Z1889,Z1889⟩,(R u45 Z3115 45),(R (R Z4414 u23 23) u87 87)⟩,⟨⟨Z1001,Z5256,Z1001,Z1001⟩,⟨Z2155,Z7023,Z2155,Z2155⟩,Z3500,(R (R Z4737 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4779,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R (R (R Z5330 u23 23) u84 84) u87 87),Z1107,Z1107⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z7263 u30 30) u94 94),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3615⟩,⟨⟨(R u65 Z221 65),(R Z4939 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1387 92),Z5442,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u113 Z2557 113),(R (R Z7569 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3868⟩,⟨⟨(R u1 Z414 1),(R (R Z5079 u78 78) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1731,Z5609,Z1731,Z1731⟩,(R u56 Z2856 56),Z4206⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z5186 u78 78),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z2015,Z6719,Z2015,Z2015⟩,(R u128 Z3293 128),Z4505⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4816 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1201,(R Z5351 u84 84),Z1201,Z1201⟩,⟨(R u107 Z2275 107),(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3672⟩,⟨⟨Z292,(R (R Z4971 u23 23) u87 87),Z292,Z292⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R Z5524 u23 23) u87 87),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u56 Z2647 56),(R (R Z7773 u30 30) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3976⟩,⟨⟨Z488,(R (R (R Z5107 u23 23) u78 78) u87 87),Z488,Z488⟩,⟨(R u107 Z1815 107),Z5654,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u60 Z2958 60),(R Z4308 u84 84)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5211,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2053,Z6804,Z2053,Z2053⟩,Z3339,Z4570⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,(R Z5375 u84 84),Z1254,Z1254⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z7377 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3733⟩,⟨⟨Z341,Z5001,Z341,Z341⟩,⟨Z1579,(R (R Z5545 u23 23) u87 87),Z1579,Z1579⟩,(R u56 Z2749 56),Z4072⟩,⟨⟨(R u43 Z530 43),(R Z5127 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1875,Z5697,Z1875,Z1875⟩,(R u107 Z3037 107),(R (R Z4378 u23 23) u87 87)⟩,⟨⟨(R Z959 u23 23),Z5239,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2079,(R (R Z6928 u16 16) u80 80),Z2079,Z2079⟩,Z3455,Z4676⟩⟩,⟨⟨⟨Z164,(R Z4909 u78 78),Z164,Z164⟩,⟨Z1315,(R Z5410 u84 84),Z1315,Z1315⟩,⟨(R u113 Z2516 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3826⟩,⟨⟨(R Z377 u16 16),Z5056,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1614,(R (R Z5576 u23 23) u87 87),Z1614,Z1614⟩,Z2804,(R Z4140 u78 78)⟩,⟨⟨(R Z589 u28 28),(R Z5151 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1950,Z5774,Z1950,Z1950⟩,(R (R Z3179 u46 46) u64 64),Z4432⟩,⟨⟨(R Z1014 u28 28),Z5266,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R Z2178 u41 41) u46 46),(R (R Z7062 u16 16) u80 80),(R (R Z2178 u41 41) u46 46),(R (R Z2178 u41 41) u46 46)⟩,Z3521,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4786 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,(R (R (R Z5334 u23 23) u84 84) u87 87),Z1124,Z1124⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3619⟩,⟨⟨Z249,(R Z4950 u84 84),Z249,Z249⟩,⟨(R u92 Z1391 92),(R (R Z5510 u23 23) u87 87),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u113 Z2602 113),(R (R Z7602 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3876⟩,⟨⟨Z459,(R (R Z5083 u78 78) u84 84),Z459,Z459⟩,⟨Z1770,Z5616,Z1770,Z1770⟩,(R (R u56 Z2864 56) u64 64),(R (R (R Z4258 u23 23) u84 84) u87 87)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5196 u84 84),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z2021 u47 47),(R (R Z6764 u16 16) u80 80),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128),Z4512⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4824 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1216 56),(R Z5357 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2311 45),(R (R Z7339 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3682⟩,⟨⟨(R Z297 u78 78),(R (R Z4977 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1489 u30 30),(R (R Z5531 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7784 u30 30) u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,(R Z3988 u84 84)⟩,⟨⟨Z501,(R (R (R Z5113 u23 23) u78 78) u87 87),Z501,Z501⟩,⟨Z1837,Z5661,Z1837,Z1837⟩,(R u60 Z2962 60),Z4340⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5223 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2058,(R (R Z6851 u30 30) u94 94),Z2058,Z2058⟩,Z3399,Z4592⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1276,(R Z5385 u84 84),Z1276,Z1276⟩,⟨(R u128 Z2478 128),(R (R Z7385 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3758⟩,⟨⟨(R Z349 u87 87),Z5007,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1588,(R (R Z5553 u23 23) u87 87),Z1588,Z1588⟩,Z2770,Z4088⟩,⟨⟨(R u107 Z547 107),(R Z5132 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1881,Z5727,Z1881,Z1881⟩,(R (R u60 Z3073 60) u64 64),(R (R Z4384 u23 23) u87 87)⟩,⟨⟨(R Z986 u84 84),Z5245,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2086,Z6947,Z2086,Z2086⟩,Z3462,Z4692⟩⟩,⟨⟨⟨Z178,(R Z4919 u78 78),Z178,Z178⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5419 u23 23) u87 87),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u113 Z2521 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3831⟩,⟨⟨Z386,(R Z5060 u78 78),Z386,Z386⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5587,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R (R Z2835 u87 87) u120 120),(R Z4152 u78 78)⟩,⟨⟨(R u92 Z605 92),(R Z5159 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1964 u46 46),Z5806,(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R u128 Z3195 128),Z4461⟩,⟨⟨Z1077,Z5276,Z1077,Z1077⟩,⟨(R u43 Z2213 43),(R (R Z7173 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3559,(R Z4755 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4790 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,(R Z5340 u84 84),Z1133,Z1133⟩,⟨(R u43 Z2249 43),(R (R Z7308 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3637⟩,⟨⟨Z261,Z4955,Z261,Z261⟩,⟨(R u92 Z1395 92),(R (R Z5514 u23 23) u87 87),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u113 Z2614 113),(R (R Z7655 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3880⟩,⟨⟨Z471,(R Z5089 u78 78),Z471,Z471⟩,⟨Z1777,Z5627,Z1777,Z1777⟩,(R u113 Z2928 113),(R Z4280 u84 84)⟩,⟨⟨(R Z750 u47 47),(R Z5200 u84 84),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z2044 u101 101) u111 111),(R (R Z6773 u16 16) u80 80),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128),Z4536⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1220 56),(R Z5363 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u110 (R u109 Z2358 109) 110),(R (R Z7348 u16 16) u80 80),(R u110 (R u109 Z2358 109) 110),(R u110 (R u109 Z2358 109) 110)⟩,Z3707⟩,⟨⟨Z309,Z4986,Z309,Z309⟩,⟨(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R Z5535 u23 23) u87 87),(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R (R Z1515 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2708 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4016⟩,⟨⟨(R Z510 u78 78),(R Z5117 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1859,Z5678,Z1859,Z1859⟩,(R Z2994 u124 124),(R (R Z4370 u23 23) u87 87)⟩,⟨⟨Z908,(R (R Z5228 u23 23) u87 87),Z908,Z908⟩,⟨(R u56 Z2063 56),(R (R Z6892 u30 30) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3432,Z4616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1283,(R Z5395 u84 84),Z1283,Z1283⟩,⟨(R u113 Z2508 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3762⟩,⟨⟨Z356,Z5020,Z356,Z356⟩,⟨Z1599,(R (R Z5560 u23 23) u87 87),Z1599,Z1599⟩,(R Z2781 u120 120),Z4116⟩,⟨⟨(R u107 Z556 107),(R Z5139 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1885,Z5745,Z1885,Z1885⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z4398 u23 23) u87 87)⟩,⟨⟨Z993,Z5250,Z993,Z993⟩,⟨(R Z2096 u120 120),Z6977,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3467,Z4732⟩⟩,⟨⟨⟨Z189,(R (R Z4923 u23 23) u87 87),Z189,Z189⟩,⟨(R u92 Z1347 92),(R (R Z5423 u23 23) u87 87),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u113 Z2549 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3858⟩,⟨⟨Z395,(R Z5067 u78 78),Z395,Z395⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5596,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u56 Z2841 56),(R Z4166 u78 78)⟩,⟨⟨(R u45 Z627 45),(R Z5170 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1981,Z5837,Z1981,Z1981⟩,Z3211,Z4472⟩,⟨⟨(R Z1094 u87 87),Z5301,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z2224 43),(R (R Z7180 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3578,(R Z4760 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4771,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1101,(R (R (R Z5327 u23 23) u84 84) u87 87),Z1101,Z1101⟩,⟨(R u107 Z2238 107),(R (R Z7193 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3609⟩,⟨⟨(R u1 Z195 1),Z4935,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1383 u28 28),Z5432,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2554 113),Z7507,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3863⟩,⟨⟨(R Z403 u80 80),(R (R Z5075 u78 78) u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5606,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u56 Z2850 56),(R Z4186 u78 78)⟩,⟨⟨Z676,(R Z5181 u78 78),Z676,Z676⟩,⟨Z1988,Z5862,Z1988,Z1988⟩,(R Z3237 u47 47),Z4492⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4813 u23 23) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u94 94),(R Z5346 u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u107 Z2270 107),(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3654⟩,⟨⟨Z285,(R (R Z4968 u23 23) u87 87),Z285,Z285⟩,⟨(R u92 Z1451 92),(R (R Z5521 u23 23) u87 87),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u60 Z2637 60),(R (R Z7703 u30 30) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3885⟩,⟨⟨Z480,(R (R (R Z5104 u23 23) u78 78) u87 87),Z480,Z480⟩,⟨Z1784,Z5645,Z1784,Z1784⟩,(R u60 Z2949 60),(R Z4295 u84 84)⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z5207 u84 84),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z2050,Z6788,Z2050,Z2050⟩,Z3325,Z4558⟩⟩,⟨⟨⟨Z87,Z4842,Z87,Z87⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5371 u84 84),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2435,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z2435,Z2435⟩,Z3716⟩,⟨⟨Z331,Z4994,Z331,Z331⟩,⟨Z1575,(R (R Z5542 u23 23) u87 87),Z1575,Z1575⟩,(R u56 Z2737 56),(R Z4052 u78 78)⟩,⟨⟨(R u43 Z521 43),(R Z5122 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1870,Z5691,Z1870,Z1870⟩,(R u60 (R u43 Z3007 43) 60),(R (R Z4375 u23 23) u87 87)⟩,⟨⟨(R Z933 u84 84),Z5236,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u56 Z2069 56),(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3451,Z4644⟩⟩,⟨⟨⟨Z159,(R Z4906 u78 78),Z159,Z159⟩,⟨Z1305,(R Z5403 u84 84),Z1305,Z1305⟩,⟨(R u113 Z2513 113),(R (R Z7402 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3771⟩,⟨⟨Z365,Z5045,Z365,Z365⟩,⟨Z1608,(R (R Z5567 u23 23) u87 87),Z1608,Z1608⟩,(R Z2786 u120 120),(R (R Z4128 u78 78) u84 84)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5147 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u45 Z1892 45),Z5762,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u45 Z3119 45),(R (R Z4416 u23 23) u87 87)⟩,⟨⟨Z1002,Z5257,Z1002,Z1002⟩,⟨Z2175,Z7027,Z2175,Z2175⟩,Z3505,Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R (R (R Z5331 u23 23) u84 84) u87 87),Z1108,Z1108⟩,⟨Z2242,(R (R Z7293 u16 16) u80 80),Z2242,Z2242⟩,Z3616⟩,⟨⟨(R u65 Z226 65),(R Z4940 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1388 92),Z5459,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u113 Z2558 113),(R (R Z7599 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3873⟩,⟨⟨(R Z429 u41 41),(R (R Z5080 u78 78) u84 84),(R Z429 u41 41),(R Z429 u41 41)⟩,⟨Z1742,Z5610,Z1742,Z1742⟩,(R u56 Z2859 56),Z4208⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z5192 u78 78),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R Z2017 u47 47),Z6726,(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u128 Z3294 128),Z4506⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4817 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1213,(R Z5352 u84 84),Z1213,Z1213⟩,⟨(R u107 Z2277 107),(R (R Z7335 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3675⟩,⟨⟨(R Z294 u78 78),(R (R Z4972 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R Z5526 u23 23) u87 87),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u60 Z2648 60),(R (R Z7774 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R Z3980 u78 78)⟩,⟨⟨Z489,(R (R (R Z5108 u23 23) u78 78) u87 87),Z489,Z489⟩,⟨(R u107 Z1818 107),Z5655,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u60 Z2959 60),(R (R Z4313 u23 23) u87 87)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5214,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2054,(R (R Z6820 u30 30) u94 94),Z2054,Z2054⟩,Z3351,Z4572⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4848,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1255,(R Z5377 u84 84),Z1255,Z1255⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z7381 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3735⟩,⟨⟨Z344,Z5002,Z344,Z344⟩,⟨Z1582,(R (R Z5546 u23 23) u87 87),Z1582,Z1582⟩,(R u56 Z2750 56),Z4076⟩,⟨⟨(R u43 Z531 43),(R Z5129 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1876,Z5700,Z1876,Z1876⟩,(R u107 Z3042 107),(R (R Z4379 u23 23) u87 87)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5240,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2080,(R (R Z6929 u16 16) u80 80),Z2080,Z2080⟩,Z3456,Z4685⟩⟩,⟨⟨⟨Z172,(R Z4910 u78 78),Z172,Z172⟩,⟨Z1316,(R Z5411 u84 84),Z1316,Z1316⟩,⟨(R u113 Z2517 113),(R (R Z7425 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3828⟩,⟨⟨Z380,(R (R Z5057 u78 78) u84 84),Z380,Z380⟩,⟨Z1617,(R (R Z5579 u23 23) u87 87),Z1617,Z1617⟩,Z2827,(R Z4142 u78 78)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5152 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1956,Z5788,Z1956,Z1956⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),Z4440⟩,⟨⟨(R Z1065 u23 23),Z5269,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2201,(R (R Z7065 u16 16) u80 80),Z2201,Z2201⟩,Z3553,(R (R Z4752 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4787 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,(R (R (R Z5335 u23 23) u84 84) u87 87),Z1127,Z1127⟩,⟨(R u43 Z2246 43),(R (R Z7300 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3620⟩,⟨⟨Z255,(R Z4951 u84 84),Z255,Z255⟩,⟨(R u92 Z1392 92),(R (R Z5511 u23 23) u87 87),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u113 Z2603 113),(R (R Z7652 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3877⟩,⟨⟨Z460,(R (R Z5086 u78 78) u84 84),Z460,Z460⟩,⟨Z1771,Z5619,Z1771,Z1771⟩,(R (R u56 Z2865 56) u64 64),(R (R (R Z4260 u23 23) u84 84) u87 87)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5197 u84 84),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z2022 u47 47),(R (R Z6765 u16 16) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128),Z4524⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4825 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1217 56),(R Z5358 u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47),(R (R Z7340 u16 16) u80 80),(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47)⟩,Z3683⟩,⟨⟨(R Z298 u78 78),(R (R Z4978 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1490 u30 30),(R (R Z5532 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7787 u30 30) u94 94),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,(R (R Z3996 u23 23) u87 87)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1847,Z5662,Z1847,Z1847⟩,Z2965,Z4348⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5224 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u56 Z2059 56),(R (R Z6854 u30 30) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3403,Z4596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1278,(R Z5388 u84 84),Z1278,Z1278⟩,⟨(R u49 Z2505 49),(R (R Z7386 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3759⟩,⟨⟨(R Z352 u87 87),Z5010,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1591,(R (R Z5554 u23 23) u87 87),Z1591,Z1591⟩,Z2778,Z4092⟩,⟨⟨(R u107 Z548 107),(R Z5133 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1882,Z5732,Z1882,Z1882⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R Z988 u87 87),Z5246,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2088,Z6954,Z2088,Z2088⟩,Z3463,Z4704⟩⟩,⟨⟨⟨Z180,(R Z4920 u78 78),Z180,Z180⟩,⟨(R u92 Z1335 92),(R (R Z5420 u23 23) u87 87),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u49 Z2528 49),(R (R Z7455 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3832⟩,⟨⟨Z389,(R Z5061 u78 78),Z389,Z389⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5590,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R (R Z2836 u87 87) u120 120),(R Z4156 u78 78)⟩,⟨⟨(R u92 Z611 92),(R Z5163 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1965 u46 46),Z5809,(R Z1965 u46 46),(R Z1965 u46 46)⟩,(R u128 (R u110 Z3196 110) 128),Z4464⟩,⟨⟨(R Z1089 u87 87),Z5287,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u43 Z2214 43),(R (R Z7174 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3569,(R Z4756 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4794 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,(R Z5341 u84 84),Z1140,Z1140⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3641⟩,⟨⟨Z262,Z4958,Z262,Z262⟩,⟨Z1412,(R (R Z5515 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u113 Z2616 113),(R (R Z7656 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3881⟩,⟨⟨Z472,(R Z5094 u78 78),Z472,Z472⟩,⟨Z1778,Z5632,Z1778,Z1778⟩,(R u113 Z2934 113),(R Z4284 u84 84)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R Z5201 u84 84),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R (R Z2046 u101 101) u111 111),(R (R Z6774 u16 16) u80 80),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,Z3317,Z4545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4838,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 Z1221 56),(R Z5364 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u110 (R u109 Z2360 109) 110),(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),(R u110 (R u109 Z2360 109) 110),(R u110 (R u109 Z2360 109) 110)⟩,Z3708⟩,⟨⟨Z315,Z4989,Z315,Z315⟩,⟨(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R Z5536 u23 23) u87 87),(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R (R Z1516 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2714 113),Z7818,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4020⟩,⟨⟨(R Z511 u78 78),(R Z5118 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1862,Z5681,Z1862,Z1862⟩,(R Z2995 u124 124),(R (R Z4371 u23 23) u87 87)⟩,⟨⟨Z926,(R (R Z5229 u23 23) u87 87),Z926,Z926⟩,⟨Z2064,(R (R Z6901 u16 16) u80 80),Z2064,Z2064⟩,Z3433,Z4620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4897,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1286,(R Z5396 u84 84),Z1286,Z1286⟩,⟨(R u113 Z2509 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3763⟩,⟨⟨Z357,Z5023,Z357,Z357⟩,⟨Z1601,(R (R Z5561 u23 23) u87 87),Z1601,Z1601⟩,(R Z2782 u120 120),Z4120⟩,⟨⟨(R u107 Z557 107),(R Z5140 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1886,Z5746,Z1886,Z1886⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨Z995,Z5251,Z995,Z995⟩,⟨(R Z2098 u120 120),(R (R Z7003 u30 30) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3488,(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4925,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u92 Z1348 92),(R (R Z5425 u23 23) u87 87),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u113 Z2550 113),Z7474,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3859⟩,⟨⟨Z398,(R Z5068 u78 78),Z398,Z398⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5597,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,(R u56 Z2843 56),(R Z4168 u78 78)⟩,⟨⟨(R u45 Z628 45),(R Z5171 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1982,Z5841,Z1982,Z1982⟩,(R (R Z3232 u47 47) u64 64),Z4474⟩,⟨⟨Z1095,Z5305,Z1095,Z1095⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z7181 u16 16) u80 80),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,Z3579,(R Z4763 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4772,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1102,(R (R (R Z5328 u23 23) u84 84) u87 87),Z1102,Z1102⟩,⟨(R u107 Z2239 107),(R (R Z7239 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3613⟩,⟨⟨(R u1 Z200 1),Z4936,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1384 u28 28),Z5435,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u113 Z2555 113),(R (R Z7537 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3864⟩,⟨⟨(R Z404 u80 80),(R (R Z5076 u78 78) u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5607,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u56 Z2852 56),(R Z4188 u78 78)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5182 u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u110 Z1989 110),(R (R Z6715 u16 16) u80 80),(R u110 Z1989 110),(R u110 Z1989 110)⟩,(R u128 Z3244 128),Z4494⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4814 u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1146 u94 94),(R Z5347 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z2272 107),(R (R Z7327 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3656⟩,⟨⟨Z286,(R (R Z4969 u23 23) u87 87),Z286,Z286⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R Z5522 u23 23) u87 87),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7769 u30 30) u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3886⟩,⟨⟨Z483,(R (R (R Z5105 u23 23) u78 78) u87 87),Z483,Z483⟩,⟨(R u43 Z1789 43),Z5646,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u60 Z2950 60),(R Z4296 u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5208 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2051,Z6794,Z2051,Z2051⟩,Z3327,Z4560⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4843,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5372 u84 84),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3719⟩,⟨⟨Z333,Z4997,Z333,Z333⟩,⟨Z1576,(R (R Z5543 u23 23) u87 87),Z1576,Z1576⟩,(R u56 Z2746 56),(R Z4060 u84 84)⟩,⟨⟨(R u43 Z522 43),(R Z5125 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1873,Z5693,Z1873,Z1873⟩,(R u60 (R u43 Z3009 43) 60),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨Z934,Z5237,Z934,Z934⟩,⟨Z2076,(R (R Z6925 u16 16) u80 80),Z2076,Z2076⟩,Z3452,Z4648⟩⟩,⟨⟨⟨Z160,(R (R (R Z4907 u23 23) u78 78) u87 87),Z160,Z160⟩,⟨Z1306,(R Z5406 u84 84),Z1306,Z1306⟩,⟨(R u113 Z2514 113),Z7405,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3773⟩,⟨⟨Z369,Z5049,Z369,Z369⟩,⟨Z1610,(R (R Z5572 u23 23) u87 87),Z1610,Z1610⟩,Z2787,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z587 u16 16),(R Z5149 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u45 Z1898 45),Z5763,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u45 Z3121 45),(R (R Z4420 u23 23) u87 87)⟩,⟨⟨Z1005,Z5258,Z1005,Z1005⟩,⟨(R (R Z2176 u41 41) u46 46),(R (R Z7056 u16 16) u80 80),(R (R Z2176 u41 41) u46 46),(R (R Z2176 u41 41) u46 46)⟩,Z3512,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,(R (R (R Z5332 u23 23) u84 84) u87 87),Z1111,Z1111⟩,⟨(R u43 Z2243 43),(R (R Z7294 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3617⟩,⟨⟨(R u65 Z232 65),(R Z4941 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1389 92),Z5502,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u49 Z2576 49),(R (R Z7600 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3874⟩,⟨⟨(R u65 Z440 65),(R (R Z5081 u78 78) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1754,Z5611,Z1754,Z1754⟩,(R (R u56 Z2861 56) u64 64),Z4229⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z5194 u23 23) u84 84) u87 87),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R Z2018 u47 47),(R (R Z6732 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u128 Z3300 128),Z4508⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4820 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 Z1214 56),(R Z5353 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u45 Z2309 45),(R (R Z7337 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3677⟩,⟨⟨(R Z295 u78 78),(R (R Z4973 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1466,(R (R Z5527 u23 23) u87 87),Z1466,Z1466⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7782 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(R Z3985 u84 84)⟩,⟨⟨Z499,(R (R (R Z5109 u23 23) u78 78) u87 87),Z499,Z499⟩,⟨(R u107 Z1819 107),Z5657,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u60 Z2960 60),(R (R Z4314 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5217,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u56 Z2055 56),Z6824,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3372,Z4584⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1266,(R Z5382 u84 84),Z1266,Z1266⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7383 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3739⟩,⟨⟨(R Z347 u87 87),Z5004,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1584,(R (R Z5549 u23 23) u87 87),Z1584,Z1584⟩,Z2754,Z4080⟩,⟨⟨(R u107 Z542 107),(R Z5130 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1877,Z5701,Z1877,Z1877⟩,(R u107 Z3044 107),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z5241,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2082,(R (R Z6930 u16 16) u80 80),Z2082,Z2082⟩,Z3458,Z4687⟩⟩,⟨⟨⟨Z174,(R Z4913 u78 78),Z174,Z174⟩,⟨Z1317,(R Z5417 u84 84),Z1317,Z1317⟩,⟨(R u113 Z2518 113),Z7428,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3829⟩,⟨⟨Z383,(R Z5058 u78 78),Z383,Z383⟩,⟨(R Z1620 u87 87),(R (R Z5580 u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,Z2830,(R Z4144 u78 78)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5155 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1959,Z5796,Z1959,Z1959⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),Z4448⟩,⟨⟨Z1067,Z5271,Z1067,Z1067⟩,⟨(R Z2205 u105 105),(R (R Z7109 u30 30) u94 94),(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z3555,(R Z4753 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4788 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R (R (R Z5338 u23 23) u84 84) u87 87),Z1128,Z1128⟩,⟨(R u43 Z2247 43),(R (R Z7302 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3632⟩,⟨⟨Z256,(R (R Z4952 u23 23) u87 87),Z256,Z256⟩,⟨(R u92 Z1393 92),(R (R Z5512 u23 23) u87 87),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u113 Z2604 113),(R (R Z7653 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3878⟩,⟨⟨Z466,(R (R Z5087 u78 78) u84 84),Z466,Z466⟩,⟨Z1772,Z5624,Z1772,Z1772⟩,(R (R u56 Z2866 56) u64 64),(R Z4270 u84 84)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5198 u84 84),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z2032,(R (R Z6767 u16 16) u80 80),Z2032,Z2032⟩,(R u128 (R Z3313 u124 124) 128),Z4532⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1218,(R Z5361 u84 84),Z1218,Z1218⟩,⟨(R u110 (R u109 Z2356 109) 110),(R (R Z7341 u16 16) u80 80),(R u110 (R u109 Z2356 109) 110),(R u110 (R u109 Z2356 109) 110)⟩,Z3684⟩,⟨⟨(R Z299 u78 78),Z4980,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1491 u30 30),(R (R Z5533 u23 23) u87 87),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2688 49),(R (R Z7788 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4004⟩,⟨⟨(R Z507 u78 78),(R Z5115 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1853,Z5673,Z1853,Z1853⟩,Z2971,Z4364⟩,⟨⟨Z883,(R (R Z5225 u23 23) u87 87),Z883,Z883⟩,⟨Z2060,Z6869,Z2060,Z2060⟩,Z3415,Z4600⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4860,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1279,(R Z5391 u84 84),Z1279,Z1279⟩,⟨(R u113 Z2506 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3760⟩,⟨⟨Z353,Z5011,Z353,Z353⟩,⟨(R Z1594 u23 23),(R (R Z5557 u23 23) u87 87),(R Z1594 u23 23),(R Z1594 u23 23)⟩,Z2779,Z4100⟩,⟨⟨(R u107 Z551 107),(R Z5136 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1883,Z5738,Z1883,Z1883⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z4392 u23 23) u87 87)⟩,⟨⟨Z990,Z5247,Z990,Z990⟩,⟨Z2090,(R (R Z6962 u30 30) u94 94),Z2090,Z2090⟩,Z3464,Z4708⟩⟩,⟨⟨⟨Z185,(R Z4921 u84 84),Z185,Z185⟩,⟨(R u92 Z1336 92),(R (R Z5421 u23 23) u87 87),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u49 Z2529 49),(R (R Z7456 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3847⟩,⟨⟨Z391,(R Z5062 u78 78),Z391,Z391⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5592,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R (R Z2837 u87 87) u120 120),(R Z4158 u78 78)⟩,⟨⟨(R Z613 u80 80),(R Z5164 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1967 u46 46),Z5816,(R Z1967 u46 46),(R Z1967 u46 46)⟩,(R u128 (R u110 Z3198 110) 128),Z4468⟩,⟨⟨(R Z1091 u87 87),Z5290,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z2222 43),(R (R Z7176 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3572,(R Z4757 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4797 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u94 94),(R Z5342 u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u43 Z2251 43),(R (R Z7315 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3649⟩,⟨⟨Z267,Z4965,Z267,Z267⟩,⟨(R u92 Z1440 92),(R (R Z5516 u23 23) u87 87),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u113 Z2617 113),(R (R Z7657 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3882⟩,⟨⟨Z475,(R Z5101 u78 78),Z475,Z475⟩,⟨Z1779,Z5638,Z1779,Z1779⟩,(R (R Z2942 u105 105) u125 125),(R Z4292 u84 84)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R Z5202 u84 84),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R Z2047 u111 111),Z6779,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3321,Z4547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1241,(R Z5365 u84 84),Z1241,Z1241⟩,⟨(R u110 (R u109 Z2361 109) 110),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R u110 (R u109 Z2361 109) 110),(R u110 (R u109 Z2361 109) 110)⟩,Z3710⟩,⟨⟨Z318,Z4990,Z318,Z318⟩,⟨(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R Z5537 u23 23) u87 87),(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R (R Z1517 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2720 113),Z7833,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4032⟩,⟨⟨Z512,(R Z5119 u78 78),Z512,Z512⟩,⟨Z1864,Z5685,Z1864,Z1864⟩,(R Z2998 u124 124),(R (R Z4372 u23 23) u87 87)⟩,⟨⟨(R Z930 u84 84),(R (R Z5230 u23 23) u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u56 Z2065 56),Z6911,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3434,Z4624⟩⟩,⟨⟨⟨Z139,Z4903,Z139,Z139⟩,⟨Z1287,(R Z5397 u84 84),Z1287,Z1287⟩,⟨(R u113 Z2510 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3764⟩,⟨⟨Z359,Z5034,Z359,Z359⟩,⟨Z1602,(R (R Z5564 u23 23) u87 87),Z1602,Z1602⟩,(R Z2783 u120 120),(R Z4124 u78 78)⟩,⟨⟨(R u107 Z558 107),(R Z5141 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1887,Z5753,Z1887,Z1887⟩,(R u45 Z3108 45),(R (R Z4404 u23 23) u87 87)⟩,⟨⟨Z996,Z5252,Z996,Z996⟩,⟨(R Z2099 u120 120),(R (R Z7004 u30 30) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3491,Z4734⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4926,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1358 u94 94),(R (R Z5426 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u113 Z2551 113),(R (R Z7492 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3860⟩,⟨⟨(R Z400 u80 80),(R Z5071 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u128 (R u92 Z1669 92) 128),Z5600,(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,(R u56 Z2844 56),(R Z4170 u78 78)⟩,⟨⟨(R u45 Z631 45),(R Z5176 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u110 Z1983 110),Z5842,(R u110 Z1983 110),(R u110 Z1983 110)⟩,(R (R Z3234 u47 47) u64 64),Z4476⟩,⟨⟨Z1096,Z5306,Z1096,Z1096⟩,⟨(R u107 Z2228 107),(R (R Z7183 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3589,(R Z4767 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R (R (R Z5329 u23 23) u84 84) u87 87),Z1105,Z1105⟩,⟨(R u107 Z2240 107),(R (R Z7257 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3614⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4938 u23 23) u84 84) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1385 u28 28),Z5438,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2556 113),Z7552,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3866⟩,⟨⟨(R Z405 u80 80),(R (R Z5077 u78 78) u84 84),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5608,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u56 Z2853 56),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z5185 u78 78),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R Z1992 u101 101),Z6717,(R Z1992 u101 101),(R Z1992 u101 101)⟩,(R (R Z3263 u111 111) u125 125),Z4496⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4815 u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1147 u94 94),(R Z5350 u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u107 Z2273 107),(R (R Z7328 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3658⟩,⟨⟨Z289,(R (R Z4970 u23 23) u87 87),Z289,Z289⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R Z5523 u23 23) u87 87),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7772 u30 30) u94 94),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z3926⟩,⟨⟨Z484,(R (R (R Z5106 u23 23) u78 78) u87 87),Z484,Z484⟩,⟨Z1807,Z5652,Z1807,Z1807⟩,(R u60 Z2957 60),(R Z4306 u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5209,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u56 Z2052 56),Z6801,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3337,Z4568⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4844,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z5373 u84 84),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3722⟩,⟨⟨Z335,Z5000,Z335,Z335⟩,⟨Z1578,(R (R Z5544 u23 23) u87 87),Z1578,Z1578⟩,(R u56 Z2748 56),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨(R u43 Z525 43),(R Z5126 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1874,Z5696,Z1874,Z1874⟩,(R u43 Z3018 43),(R (R Z4377 u23 23) u87 87)⟩,⟨⟨Z936,Z5238,Z936,Z936⟩,⟨Z2077,(R (R Z6926 u16 16) u80 80),Z2077,Z2077⟩,Z3454,Z4656⟩⟩,⟨⟨⟨Z161,(R Z4908 u78 78),Z161,Z161⟩,⟨Z1307,(R Z5407 u84 84),Z1307,Z1307⟩,⟨(R u113 Z2515 113),Z7406,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3823⟩,⟨⟨Z372,Z5050,Z372,Z372⟩,⟨Z1611,(R (R Z5575 u23 23) u87 87),Z1611,Z1611⟩,(R u56 Z2795 56),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5150 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1943,Z5766,Z1943,Z1943⟩,Z3158,Z4424⟩,⟨⟨Z1008,Z5263,Z1008,Z1008⟩,⟨(R (R Z2177 u41 41) u46 46),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R (R Z2177 u41 41) u46 46),(R (R Z2177 u41 41) u46 46)⟩,Z3517,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4785 u23 23) u84 84) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1114,Z1114⟩,⟨(R u43 Z2244 43),(R (R Z7295 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3618⟩,⟨⟨Z247,(R Z4947 u84 84),Z247,Z247⟩,⟨(R u92 Z1390 92),(R (R Z5509 u23 23) u87 87),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u49 Z2579 49),(R (R Z7601 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3875⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (R Z5082 u78 78) u84 84),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨Z1755,Z5612,Z1755,Z1755⟩,(R (R u56 Z2862 56) u64 64),Z4231⟩,⟨⟨Z724,(R Z5195 u84 84),Z724,Z724⟩,⟨(R Z2020 u47 47),(R (R Z6739 u30 30) u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u128 Z3306 128),Z4510⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4821 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1215,(R Z5354 u84 84),Z1215,Z1215⟩,⟨(R u45 Z2310 45),(R (R Z7338 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3680⟩,⟨⟨Z296,(R (R Z4974 u23 23) u87 87),Z296,Z296⟩,⟨Z1477,(R (R Z5530 u23 23) u87 87),Z1477,Z1477⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7783 u30 30) u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,(R Z3987 u84 84)⟩,⟨⟨Z500,(R (R (R Z5110 u23 23) u78 78) u87 87),Z500,Z500⟩,⟨(R u107 Z1828 107),Z5658,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u60 Z2961 60),(R (R Z4315 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5222 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u56 Z2057 56),(R (R Z6850 u30 30) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3395,Z4588⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4857,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1275,(R Z5384 u84 84),Z1275,Z1275⟩,⟨(R u128 (R u110 Z2475 110) 128),(R (R Z7384 u16 16) u80 80),(R u128 (R u110 Z2475 110) 128),(R u128 (R u110 Z2475 110) 128)⟩,Z3756⟩,⟨⟨Z348,Z5006,Z348,Z348⟩,⟨Z1585,(R (R Z5550 u23 23) u87 87),Z1585,Z1585⟩,Z2769,Z4084⟩,⟨⟨(R u107 Z545 107),(R Z5131 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1880,Z5707,Z1880,Z1880⟩,(R Z3047 u124 124),(R (R Z4382 u23 23) u87 87)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5242,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2084,(R (R Z6937 u30 30) u94 94),Z2084,Z2084⟩,Z3460,Z4688⟩⟩,⟨⟨⟨Z176,(R Z4916 u78 78),Z176,Z176⟩,⟨Z1327,(R (R Z5418 u23 23) u87 87),Z1327,Z1327⟩,⟨(R u113 Z2519 113),Z7429,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3830⟩,⟨⟨Z385,(R (R (R Z5059 u23 23) u78 78) u87 87),Z385,Z385⟩,⟨Z1625,(R (R Z5586 u23 23) u87 87),Z1625,Z1625⟩,(R Z2834 u120 120),(R Z4148 u78 78)⟩,⟨⟨(R u92 Z599 92),(R Z5157 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1962,Z5805,Z1962,Z1962⟩,(R (R (R Z3184 u30 30) u46 46) u64 64),Z4452⟩,⟨⟨Z1076,Z5272,Z1076,Z1076⟩,⟨(R u43 Z2212 43),(R (R Z7139 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3557,(R (R (R Z4754 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4789 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1131,(R (R (R Z5339 u23 23) u84 84) u87 87),Z1131,Z1131⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7305 u16 16) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3635⟩,⟨⟨Z258,Z4954,Z258,Z258⟩,⟨(R u92 Z1394 92),(R (R Z5513 u23 23) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u113 Z2605 113),(R (R Z7654 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3879⟩,⟨⟨Z470,(R (R (R Z5088 u23 23) u78 78) u87 87),Z470,Z470⟩,⟨Z1776,Z5626,Z1776,Z1776⟩,(R u49 Z2902 49),(R Z4272 u84 84)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5199 u84 84),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z2043 u101 101) u111 111),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128),Z4534⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4836,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1219 56),(R Z5362 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u110 (R u109 Z2357 109) 110),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R u110 (R u109 Z2357 109) 110),(R u110 (R u109 Z2357 109) 110)⟩,Z3686⟩,⟨⟨Z300,Z4981,Z300,Z300⟩,⟨(R (R Z1514 u94 94) u125 125),(R (R Z5534 u23 23) u87 87),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u49 Z2694 49),(R (R Z7789 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4012⟩,⟨⟨(R Z508 u78 78),(R Z5116 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1858,Z5674,Z1858,Z1858⟩,(R Z2993 u124 124),(R (R Z4369 u23 23) u87 87)⟩,⟨⟨Z894,(R (R Z5227 u23 23) u87 87),Z894,Z894⟩,⟨(R u56 Z2061 56),(R (R Z6885 u16 16) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3417,Z4604⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1281,(R Z5392 u84 84),Z1281,Z1281⟩,⟨(R u113 Z2507 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3761⟩,⟨⟨Z354,Z5013,Z354,Z354⟩,⟨(R Z1598 u23 23),(R (R Z5559 u23 23) u87 87),(R Z1598 u23 23),(R Z1598 u23 23)⟩,Z2780,Z4104⟩,⟨⟨(R u107 Z554 107),(R Z5137 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1884,Z5741,Z1884,Z1884⟩,(R u60 (R Z3076 u28 28) 60),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z992,Z5248,Z992,Z992⟩,⟨Z2093,(R (R Z6973 u30 30) u94 94),Z2093,Z2093⟩,Z3465,Z4730⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4922,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u92 Z1337 92),(R (R Z5422 u23 23) u87 87),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u49 Z2530 49),(R (R Z7457 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3854⟩,⟨⟨Z392,(R Z5065 u78 78),Z392,Z392⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5593,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R (R Z2838 u87 87) u120 120),(R Z4160 u78 78)⟩,⟨⟨(R u45 Z622 45),(R Z5167 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1969 u46 46),Z5826,(R Z1969 u46 46),(R Z1969 u46 46)⟩,(R u110 Z3201 110),Z4470⟩,⟨⟨Z1093,Z5298,Z1093,Z1093⟩,⟨(R u43 Z2223 43),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3575,(R Z4759 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4799 u23 23) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1143 u94 94),(R Z5343 u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7318 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3652⟩,⟨⟨Z270,(R (R Z4966 u23 23) u87 87),Z270,Z270⟩,⟨(R u92 Z1442 92),(R (R Z5519 u23 23) u87 87),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2628,(R (R Z7658 u30 30) u94 94),Z2628,Z2628⟩,Z3883⟩,⟨⟨Z476,(R (R (R Z5102 u23 23) u78 78) u87 87),Z476,Z476⟩,⟨Z1780,Z5641,Z1780,Z1780⟩,Z2946,(R Z4293 u84 84)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R Z5203 u84 84),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R (R Z2048 u101 101) u111 111),Z6781,(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,Z3323,Z4548⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5367 u84 84),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u110 (R u109 Z2363 109) 110),(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),(R u110 (R u109 Z2363 109) 110),(R u110 (R u109 Z2363 109) 110)⟩,Z3712⟩,⟨⟨Z328,Z4991,Z328,Z328⟩,⟨Z1572,(R (R Z5540 u23 23) u87 87),Z1572,Z1572⟩,Z2734,Z4044⟩,⟨⟨(R u43 Z516 43),(R Z5120 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1866,Z5686,Z1866,Z1866⟩,Z2999,(R (R Z4373 u23 23) u87 87)⟩,⟨⟨(R Z931 u84 84),(R (R Z5233 u23 23) u87 87),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u56 Z2066 56),(R (R Z6919 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3437,Z4628⟩⟩,⟨⟨⟨Z141,(R Z4904 u78 78),Z141,Z141⟩,⟨Z1292,(R Z5398 u84 84),Z1292,Z1292⟩,⟨(R u113 Z2511 113),(R (R Z7395 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3765⟩,⟨⟨Z360,Z5035,Z360,Z360⟩,⟨Z1604,(R (R Z5565 u23 23) u87 87),Z1604,Z1604⟩,(R Z2784 u120 120),(R (R Z4125 u78 78) u84 84)⟩,⟨⟨Z559,(R Z5143 u78 78),Z559,Z559⟩,⟨Z1888,Z5755,Z1888,Z1888⟩,(R u45 Z3113 45),(R (R Z4413 u23 23) u87 87)⟩,⟨⟨Z999,Z5253,Z999,Z999⟩,⟨(R Z2100 u120 120),(R (R Z7005 u30 30) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3498,(R Z4735 u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4931,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1360,(R (R Z5429 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u113 Z2552 113),(R (R Z7503 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3861⟩,⟨⟨(R Z401 u80 80),(R Z5072 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1678,Z5602,Z1678,Z1678⟩,(R u56 Z2846 56),(R Z4172 u78 78)⟩,⟨⟨(R u45 Z633 45),(R Z5177 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1985,Z5855,Z1985,Z1985⟩,(R (R Z3235 u47 47) u64 64),Z4480⟩,⟨⟨Z1098,Z5312,Z1098,Z1098⟩,⟨(R u107 Z2229 107),(R (R Z7185 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3591,(R Z4768 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22658 ok22658)
