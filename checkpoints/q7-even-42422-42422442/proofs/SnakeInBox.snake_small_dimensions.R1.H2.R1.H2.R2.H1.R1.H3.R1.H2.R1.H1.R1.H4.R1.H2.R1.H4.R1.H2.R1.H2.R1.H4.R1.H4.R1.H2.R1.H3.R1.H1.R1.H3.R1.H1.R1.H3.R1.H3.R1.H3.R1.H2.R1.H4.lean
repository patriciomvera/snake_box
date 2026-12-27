import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s23362 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008922877850550356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772115115) (lf 1008922876038611028) (lf 15772115115) (lf 15772115115)) (node (lf 123709085524113) (lf 1044938478783889446) (lf 123709085524113) (lf 123709085524113)) (lf 141304291655872)) (node (node (lf 110511187435657) (lf 9371846788543219826704) (lf 110511187435657) (lf 110511187435657)) (node (lf 864788446778294416) (lf 1144024269400817736) (lf 864788446778294416) (lf 864788446778294416)) (lf 2056413) (lf 3293515)) (node (node (lf 10035389090457605734408) (lf 954876380901441614) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953575611) (lf 846758103201513484) (lf 12953575611) (lf 12953575611)) (lf 15638241445) (lf 107213659176976)) (node (node (lf 837756402512576650) (lf 1008898686111711262) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7969930299079227113608) (lf 12617859114) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7047094321) (lf 1008913529518686238))) (node (node (node (lf 1409359877) (lf 774698303697944592) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 927847087897952300) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 8707664940288851722288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3408145)) (node (node (lf 11476770955) (lf 139648178307100) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 950356288330924052) (lf 103915996881045) (lf 103915996881045)) (lf 15101305045) (lf 3490139)) (node (node (lf 12013723795) (lf 12080971804) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231151792) (lf 6494019602851450667020) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15503777959) (lf 107213927677996)) (node (node (lf 999903581552427150) (lf 1144013272002838558) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15906463885) (lf 134152364916786) (lf 15906463885) (lf 15906463885)) (lf 958549) (lf 878304193461829676))) (node (node (node (lf 13221666949) (lf 9371657637358869921808) (lf 13221666949) (lf 13221666949)) (node (lf 12819243179) (lf 1144016572014116922) (lf 12819243179) (lf 12819243179)) (node (lf 1728711) (lf 1062953978281427006) (lf 1728711) (lf 1728711)) (lf 3522847)) (node (node (lf 9731940485) (lf 123156577845344) (lf 9731940485) (lf 9731940485)) (node (lf 11585104751532957843482) (lf 140752455024682) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1585320401457315920) (lf 3482023)) (node (node (lf 954846693886673028) (lf 12886376476) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111478853765) (lf 12617629710) (lf 117111478853765) (lf 117111478853765)) (lf 16040960235) (lf 123156242301024)) (node (node (lf 99517413499013) (lf 8265096195010743402526) (lf 99517413499013) (lf 99517413499013)) (node (lf 61028197556295) (lf 127557308317776) (lf 61028197556295) (lf 61028197556295)) (lf 1040507) (lf 123157383241824))) (node (node (node (lf 1122313) (lf 900818891184865296) (lf 1122313) (lf 1122313)) (node (lf 855780697633505422) (lf 927847088837476410) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14564368585) (lf 1099008064067895404) (lf 14564368585) (lf 14564368585)) (lf 3506491)) (node (node (lf 10671497359) (lf 139650057568382) (lf 10671497359) (lf 10671497359)) (node (lf 9224227824150619963546) (lf 114358336749576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1990891) (lf 3441021)) (node (node (lf 119307280490633) (lf 927851479636181020) (lf 119307280490633) (lf 119307280490633)) (node (lf 1646665) (lf 846770198366470164) (lf 1646665) (lf 1646665)) (lf 8523735119) (lf 113262784528412)) (node (node (lf 128104447385737) (lf 139650057699454) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223439) (lf 8707655926492527198244) (lf 6510223439) (lf 6510223439)) (lf 2089087) (lf 109964250579016)))) (node (node (node (node (lf 1335429) (lf 83572547616784) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 105565197271084) (lf 26941055131661) (lf 26941055131661)) (node (lf 942163) (lf 846773498377797674) (lf 942163) (lf 942163)) (lf 3227907)) (node (node (lf 7379382255801213173892) (lf 9371900831738748370960) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 133603213615283) (lf 1144030866470584404) (lf 133603213615283) (lf 133603213615283)) (lf 1728667) (lf 3490127)) (node (node (lf 114910844559501) (lf 1144030863786229844) (lf 114910844559501) (lf 114910844559501)) (node (lf 17114341567) (lf 12617613324) (lf 17114341567) (lf 17114341567)) (lf 16443547845) (lf 105564056190992)) (node (node (lf 1279072873654468620) (lf 864785697058684958) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8560262142083443753096) (lf 17181261866) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1657385142991847472) (lf 102265857007674))) (node (node (node (lf 2483134469) (lf 900799095143366672) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 8265042159511796252716) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 1062952877964492848) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277077)) (node (node (lf 11476885643) (lf 837756402310529054) (lf 11476885643) (lf 11476885643)) (node (lf 846776247694688404) (lf 14966718512) (lf 846776247694688404) (lf 846776247694688404)) (lf 778319) (lf 3440993)) (node (node (lf 46731190509587) (lf 116559507521564) (lf 46731190509587) (lf 46731190509587)) (node (lf 565315) (lf 8707655913298387664908) (lf 565315) (lf 565315)) (lf 860261) (lf 13087703192)) (node (node (lf 352291) (lf 7822257243650597011486) (lf 352291) (lf 352291)) (node (lf 14832771213) (lf 13960183888) (lf 14832771213) (lf 14832771213)) (lf 134706416615636) (lf 1008900885470511148))) (node (node (node (lf 2617319431) (lf 105564391735312) (lf 2617319431) (lf 2617319431)) (node (lf 16040468647) (lf 123158188687456) (lf 16040468647) (lf 16040468647)) (node (lf 2023623) (lf 936856487249707076) (lf 2023623) (lf 2023623)) (lf 3326245)) (node (node (lf 1171471) (lf 105564660236332) (lf 1171471) (lf 1171471)) (node (lf 103916399583387) (lf 1098994319367241776) (lf 103916399583387) (lf 103916399583387)) (lf 1153045214564942040) (lf 3252619)) (node (node (lf 1237015) (lf 123157382692892) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 17181032462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943787) (lf 107212987154460)) (node (node (lf 8412490009117514285188) (lf 837764099965665324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100949364644900102929432590) (lf 130857453863016) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114816755) (lf 105565598990371))) (node (node (node (lf 84122371432583) (lf 864793392700669968) (lf 84122371432583) (lf 84122371432583)) (node (lf 1450033) (lf 7600959380553625829434) (lf 1450033) (lf 1450033)) (node (lf 14564270233) (lf 1153049061109858372) (lf 14564270233) (lf 14564270233)) (lf 3178821)) (node (node (lf 10671480967) (lf 954865385785163834) (lf 10671480967) (lf 10671480967)) (node (lf 106115557187757) (lf 846770197561163784) (lf 106115557187757) (lf 106115557187757)) (lf 1990819) (lf 3359103)) (node (node (lf 972861642219094152) (lf 954876376337989660) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 44535120437257) (lf 1044938477575929876) (lf 44535120437257) (lf 44535120437257)) (lf 140203773452495) (lf 139648916504604)) (node (node (lf 8560081976655523119240) (lf 954865386858905658) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750363153) (lf 1044938478649671716) (lf 53331750363153) (lf 53331750363153)) (lf 14093884496544365527102) (lf 123158187999267)))) (node (node (node (node (lf 1335431) (lf 98966248226832) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 1008905284121002028) (lf 59926403964941) (lf 59926403964941)) (node (lf 1990867) (lf 936852087995236394) (lf 1990867) (lf 1990867)) (lf 3178761)) (node (node (lf 7379454317793767399556) (lf 94568200896540) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8929061900174174208146) (lf 9371954905720602493000) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 9224371956932425629850) (lf 3490133)) (node (node (lf 7674638247921714299016) (lf 98966649946140) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 140200551866527) (lf 134149814779916) (lf 140200551866527) (lf 140200551866527)) (lf 7047274535) (lf 954870333050617872)) (node (node (lf 10551960965571011592206) (lf 8264916051025648255006) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12175328513094792527882) (lf 107763951239216) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846332147) (lf 116559508168788))) (node (node (node (lf 9463472261) (lf 1143993478645252112) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 8265096202707324796972) (lf 130304812884109) (lf 130304812884109)) (node (lf 679959) (lf 8707718983484380266544) (lf 679959) (lf 679959)) (lf 3473693)) (node (node (lf 24740152582155) (lf 954849992622374942) (lf 24740152582155) (lf 24740152582155)) (node (lf 1098981675319459988) (lf 12751364158) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1827023) (lf 3539297)) (node (node (lf 99516071190675) (lf 837764092583575580) (lf 99516071190675) (lf 99516071190675)) (node (lf 1630403) (lf 882808890453426188) (lf 1630403) (lf 1630403)) (lf 128108541542600) (lf 107214867202106)) (node (node (lf 1466531) (lf 927847086958428190) (lf 1466531) (lf 1466531)) (node (lf 15906611341) (lf 16376103028) (lf 15906611341) (lf 15906611341)) (lf 1103514964915290292) (lf 102266661527610))) (node (node (node (lf 10134560903) (lf 810742500590714896) (lf 10134560903) (lf 10134560903)) (node (lf 12819194023) (lf 1008916279774150728) (lf 12819194023) (lf 12819194023)) (node (lf 1777753) (lf 1062963873886077008) (lf 1777753) (lf 1777753)) (lf 3162411)) (node (node (lf 43432789794823) (lf 1008900884732313644) (lf 43432789794823) (lf 43432789794823)) (node (lf 138001528610995) (lf 7231754255613330292744) (lf 138001528610995) (lf 138001528610995)) (lf 1925349) (lf 3449251)) (node (node (lf 188423) (lf 927843783054671900) (lf 188423) (lf 188423)) (node (lf 6912860231) (lf 1153018271159943182) (lf 6912860231) (lf 6912860231)) (lf 893035) (lf 107213926793244)) (node (node (lf 15503532199) (lf 1008900885806055468) (lf 15503532199) (lf 15503532199)) (node (lf 8781650092566125297862) (lf 17181802604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846250171) (lf 900827140340645946))) (node (node (node (lf 110511187370119) (lf 9371783738148436525072) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686289) (lf 7822347331036307374138) (lf 11879686289) (lf 11879686289)) (node (lf 680011) (lf 1153055660864077932) (lf 680011) (lf 680011)) (lf 3342661)) (node (node (lf 1187857) (lf 113262583808078) (lf 1187857) (lf 1187857)) (node (lf 105565801365676) (lf 1044938476770623496) (lf 105565801365676) (lf 105565801365676)) (lf 7047258181) (lf 3473791)) (node (node (lf 2080612379) (lf 1144037459110920220) (lf 2080612379) (lf 2080612379)) (node (lf 99135164195684672269221896) (lf 12617809956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449976937) (lf 837759151492251678)) (node (node (lf 1400875) (lf 113262583939150) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 140750106165284) (lf 15101206735) (lf 15101206735)) (lf 141304358953199) (lf 139651064529022)))) (node (node (node (node (lf 1597587) (lf 927825095786348560) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 7822257251347178405932) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632900) (lf 1098981674580869162) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178765)) (node (node (lf 2885804043) (lf 109961363914780) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460787) (lf 116011094343692) (lf 134702859460787) (lf 134702859460787)) (lf 6510321693) (lf 3424599)) (node (node (lf 3422724115) (lf 927828389891653660) (lf 3422724115) (lf 3422724115)) (node (lf 141300197728433) (lf 846766899294666764) (lf 141300197728433) (lf 141300197728433)) (lf 15638257863) (lf 107212988153886)) (node (node (lf 86441664369572064459407374) (lf 900818892124389406) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893197963) (lf 130853695766576) (lf 13893197963) (lf 13893197963)) (lf 2007157) (lf 123156577386563))) (node (node (node (lf 10000375941) (lf 864777999537651728) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 900822192135667770) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1827033) (lf 1044938479589195826) (lf 1827033) (lf 1827033)) (lf 3408159)) (node (node (lf 95117487743115) (lf 12080971928) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228276247) (lf 950367284521107492) (lf 4228276247) (lf 4228276247)) (lf 12986944728738600517712) (lf 3375473)) (node (node (lf 117108257235077) (lf 954857684640038940) (lf 117108257235077) (lf 117108257235077)) (node (lf 11953940565910645915652) (lf 1071960074803331084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7315742795) (lf 109964250251336)) (node (node (lf 95119098552453) (lf 7822320294045380313118) (lf 95119098552453) (lf 95119098552453)) (node (lf 1062970472298791052) (lf 129755123646526) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 139654554599654) (lf 13087801524))) (node (node (node (lf 13355835527) (lf 7822194185559232315408) (lf 13355835527) (lf 13355835527)) (node (lf 16040419471) (lf 1008922876843917396) (lf 16040419471) (lf 16040419471)) (node (lf 6510288969) (lf 1071984267280367720) (lf 6510288969) (lf 6510288969)) (lf 3391789)) (node (node (lf 113809185431691) (lf 109963243618376) (lf 113809185431691) (lf 113809185431691)) (node (lf 138001260109995) (lf 1152999579059339272) (lf 138001260109995) (lf 138001260109995)) (lf 1925351) (lf 3219847)) (node (node (lf 10671546515) (lf 109964048269340) (lf 10671546515) (lf 10671546515)) (node (lf 13893181639) (lf 1062952875682791438) (lf 13893181639) (lf 13893181639)) (lf 15906676909) (lf 12886237212)) (node (node (lf 128104447402149) (lf 109963243749448) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 6494019616045590200356) (lf 1712209) (lf 1712209)) (lf 208915397509212) (lf 1008908582051905594))) (node (node (node (lf 92919001325701) (lf 1008911879311720464) (lf 92919001325701) (lf 92919001325701)) (node (lf 106114751766697) (lf 9371954898024021098554) (lf 106114751766697) (lf 106114751766697)) (lf 614427) (lf 3424585)) (node (node (lf 44531361898505) (lf 927851484602286152) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341791) (lf 846754804666581004) (lf 4228341791) (lf 4228341791)) (lf 6778560549) (lf 89620399390736)) (node (node (lf 10671579275) (lf 105564391850014) (lf 10671579275) (lf 10671579275)) (node (lf 114912455614601) (lf 17181212708) (lf 114912455614601) (lf 114912455614601)) (lf 7449944113) (lf 900827138461597726)) (node (node (lf 11611234443) (lf 954873083440300104) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573265) (lf 846774597621006374) (lf 123709085573265) (lf 123709085573265)) (lf 9408965512754617893054) (lf 954876383787122766))))) (node (node (node (node (node (lf 1106053) (lf 1144030866671910996) (lf 1106053) (lf 1106053)) (node (lf 8633913990596238000266) (lf 1144030864859971668) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1008921229322158224) (lf 1062952877293404198) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 141304291655872)) (node (node (lf 110512261177481) (lf 7822347307946563190800) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 954876383585796174) (lf 1466419) (lf 1466419)) (lf 1810587) (lf 3359055)) (node (node (lf 79724190736521) (lf 1008919576429985870) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115691405471) (lf 90169349013516) (lf 106115691405471) (lf 106115691405471)) (lf 16443613413) (lf 107214464483344)) (node (node (lf 1279038238836817932) (lf 1144006674933071902) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8560226109437932765320) (lf 114360618450986) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1657385143260479568) (lf 1144021518340046878))) (node (node (node (lf 2483101701) (lf 98965710405648) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 954868685662224428) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117540287063797563540) (lf 882808892869345328) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3490065)) (node (node (lf 13624254603) (lf 92369581178910) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460773) (lf 14966620196) (lf 134702859460773) (lf 134702859460773)) (lf 1843421) (lf 3318163)) (node (node (lf 12013756563) (lf 102265856147484) (lf 12013756563) (lf 12013756563)) (node (lf 140750441922736) (lf 846770197829599244) (lf 140750441922736) (lf 140750441922736)) (lf 9076870068535266164902) (lf 12080840739)) (node (node (lf 8191210140077751713934) (lf 864793393640194078) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15906513093) (lf 17181327410) (lf 15906513093) (lf 15906513093)) (lf 7852564565) (lf 927848737165393964))) (node (node (node (lf 13221798021) (lf 774711504548495376) (lf 13221798021) (lf 13221798021)) (node (lf 11879669903) (lf 109964049154120) (lf 11879669903) (lf 11879669903)) (node (lf 2023635) (lf 1071961177536184382) (lf 2023635) (lf 2023635)) (lf 3178789)) (node (node (lf 11611021453) (lf 139649252262014) (lf 11611021453) (lf 11611021453)) (node (lf 11585104749883086422042) (lf 116011094638640) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 141302345441489) (lf 3506545)) (node (node (lf 954862087250813074) (lf 109963242962972) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 15369674949) (lf 104463134605326) (lf 15369674949) (lf 15369674949)) (lf 16846266603) (lf 123158389784672)) (node (node (lf 125906229502117) (lf 9371900839435329765406) (lf 125906229502117) (lf 125906229502117)) (node (lf 100949364644900102929465414) (lf 134154378182736) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1007723) (lf 123158390014048))) (node (node (node (lf 1188959098322862084) (lf 954862086713409552) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1071961176731369638) (lf 954868686601748538) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14564368537) (lf 140753327587436) (lf 14564368537) (lf 14564368537)) (lf 3522875)) (node (node (lf 113810124972175) (lf 105565599760442) (lf 113810124972175) (lf 113810124972175)) (node (lf 9224218816401005428890) (lf 846766899026231304) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1925315) (lf 3473789)) (node (node (lf 84122707067016) (lf 954873077803057180) (lf 84122707067016) (lf 84122707067016)) (node (lf 44535120453701) (lf 8560054943508725055508) (lf 44535120453701) (lf 44535120453701)) (lf 140203773485263) (lf 116559171977244)) (node (node (lf 128104984289417) (lf 105565599891514) (lf 128104984289417) (lf 128104984289417)) (node (lf 53331750412305) (lf 855787294299766820) (lf 53331750412305) (lf 53331750412305)) (lf 1720444884832075870) (lf 113262785462350)))) (node (node (node (node (lf 1597573) (lf 711652313672171536) (lf 1597573) (lf 1597573)) (node (lf 59926672416811) (lf 900818893063913516) (lf 59926672416811) (lf 59926672416811)) (node (lf 679955) (lf 8707655929791062081578) (lf 679955) (lf 679955)) (lf 3252619)) (node (node (lf 7379454313395251101828) (lf 9371954874934276915216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 837768498751226002) (lf 1144037463540351072) (lf 837768498751226002) (lf 837768498751226002)) (lf 2056395) (lf 3539279)) (node (node (lf 114910844559497) (lf 1144037460855996512) (lf 114910844559497) (lf 114910844559497)) (node (lf 140200686117023) (lf 104463000387596) (lf 140200686117023) (lf 140200686117023)) (lf 16443547813) (lf 107215269789712)) (node (node (lf 10478164980977407000588) (lf 7379472335485979164702) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 97868346441776) (lf 1663051) (lf 1663051)) (lf 1657384043480219696) (lf 107214867333178))) (node (node (node (lf 2483200005) (lf 927820693310242832) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 9371846803936382615596) (lf 130304007577765) (lf 130304007577765)) (node (lf 729159) (lf 1071960077219250224) (lf 729159) (lf 729159)) (lf 3375389)) (node (node (lf 7453250302387237781643) (lf 105563720712222) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675319574692) (lf 1540179) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1040479) (lf 3473761)) (node (node (lf 46731190509573) (lf 123156577386524) (lf 46731190509573) (lf 46731190509573)) (node (lf 581699) (lf 9002803818478277361676) (lf 581699) (lf 581699)) (lf 860233) (lf 102264782405667)) (node (node (lf 1351843) (lf 8264979101420431556638) (lf 1351843) (lf 1351843)) (node (lf 15906513037) (lf 15570796648) (lf 15906513037) (lf 15906513037)) (lf 134706416615604) (lf 1008913530458210348))) (node (node (node (lf 2617368583) (lf 900812294115098640) (lf 2617368583) (lf 2617368583)) (node (lf 12819243151) (lf 139650863104126) (lf 12819243151) (lf 12819243151)) (node (lf 1630359) (lf 1044942878306795588) (lf 1630359) (lf 1630359)) (lf 3162407)) (node (node (lf 17043571204103) (lf 900814493675225132) (lf 17043571204103) (lf 17043571204103)) (node (lf 138001394393259) (lf 129756533588076) (lf 138001394393259) (lf 138001394393259)) (lf 1153045214564942032) (lf 3375481)) (node (node (lf 2080563219) (lf 139650057355292) (lf 2080563219) (lf 2080563219)) (node (lf 1630279) (lf 846766899428884494) (lf 1630279) (lf 1630279)) (lf 16846250155) (lf 11275624476)) (node (node (lf 8412526040113556504708) (lf 105564660367404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 131405666967751) (lf 134155988795496) (lf 131405666967751) (lf 131405666967751)) (lf 17114816747) (lf 105565599850554))) (node (node (node (lf 92918464454791) (lf 7379535378184181071888) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288702993) (lf 7822320309438543102010) (lf 3288702993) (lf 3288702993)) (node (lf 761931) (lf 1153049061915164752) (lf 761931) (lf 761931)) (lf 3195205)) (node (node (lf 13892706439) (lf 1008908581313708090) (lf 13892706439) (lf 13892706439)) (node (lf 103916399665325) (lf 1153018270757289992) (lf 103916399665325) (lf 103916399665325)) (lf 1597603) (lf 3383707)) (node (node (lf 118757524684936) (lf 1144027563506122780) (lf 118757524684936) (lf 118757524684936)) (node (lf 57729259970569) (lf 1153049057888632852) (lf 57729259970569) (lf 57729259970569)) (lf 17114718439) (lf 139651063988252)) (node (node (lf 1044928033423917192) (lf 1008908582387449914) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436416017) (lf 1062952877159186468) (lf 5436416017) (lf 5436416017)) (lf 141304358985975) (lf 123158188548192)))) (node (node (node (node (lf 1597575) (lf 837753103238774800) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1144013272942362668) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 1044938479052324906) (lf 1728659) (lf 1728659)) (lf 3211529)) (node (node (lf 1006739467) (lf 12080840732) (lf 1006739467) (lf 1006739467)) (node (lf 1089973376418857106) (lf 8265096221399022469198) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1810525) (lf 3539285)) (node (node (lf 936845489248256140) (lf 837756396002066460) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 17114325151) (lf 17181016076) (lf 17114325151) (lf 17114325151)) (lf 7449927719) (lf 1008913528579162128)) (node (node (lf 10551960982613777399830) (lf 9371720695450234617886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1695947) (lf 114361021104176) (lf 1695947) (lf 1695947)) (lf 16443662515) (lf 116561320149076))) (node (node (node (lf 10000343173) (lf 756691608480759824) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 9371900847131911159852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 581655) (lf 9002947953457562779696) (lf 581655) (lf 581655)) (lf 3490077)) (node (node (lf 15944059559941) (lf 1008893188150919198) (lf 15944059559941) (lf 15944059559941)) (node (lf 516147) (lf 2097235) (lf 516147) (lf 516147)) (lf 2089183) (lf 3228003)) (node (node (lf 117108257235091) (lf 105564659351580) (lf 117108257235091) (lf 117108257235091)) (node (lf 1663171) (lf 936852085981970444) (lf 1663171) (lf 1663171)) (lf 128108541542568) (lf 12886237336)) (node (node (lf 1351717) (lf 954868684722700318) (lf 1351717) (lf 1351717)) (node (lf 1062970472298791108) (lf 2097340) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 134705476960436) (lf 107214867431482))) (node (node (node (lf 11208302727) (lf 6862963493724590800912) (lf 11208302727) (lf 11208302727)) (node (lf 11476983951) (lf 1144024268595511368) (lf 11476983951) (lf 11476983951)) (node (lf 6510288981) (lf 1071971073140834384) (lf 6510288981) (lf 6510288981)) (lf 3195179)) (node (node (lf 9961593089371192508422) (lf 1144008873553674284) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015911211163) (lf 1152998479547695112) (lf 105015911211163) (lf 105015911211163)) (lf 1990885) (lf 3473785)) (node (node (lf 10268893331) (lf 954865381221548060) (lf 10268893331) (lf 10268893331)) (node (lf 5302181895) (lf 882808890587643918) (lf 5302181895) (lf 5302181895)) (lf 893029) (lf 12080930844)) (node (node (lf 1035920284480454790) (lf 1144008874627416108) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8191291231262545068174) (lf 134156391448686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144052310303654074) (lf 927848738104918074))) (node (node (node (lf 84122371432581) (lf 900825488254631952) (lf 84122371432581) (lf 84122371432581)) (node (lf 12953460905) (lf 8265069188806141919290) (lf 12953460905) (lf 12953460905)) (node (lf 1007699) (lf 1153055660998295662) (lf 1007699) (lf 1007699)) (lf 3162439)) (node (node (lf 9346855575561) (lf 116561118691412) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916332548268) (lf 1062952875280138248) (lf 103916332548268) (lf 103916332548268)) (lf 7047258149) (lf 3506559)) (node (node (lf 3959660571) (lf 774711505488019486) (lf 3959660571) (lf 3959660571)) (node (lf 99135754527527676485877768) (lf 114360215797796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449976913) (lf 878304192522305566)) (node (node (lf 10994736873683535806474) (lf 116561118822484) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027448465) (lf 7674728330355460833316) (lf 14027448465) (lf 14027448465)) (lf 9445881521099733975230) (lf 927851487487967304)))) (node (node (node (node (lf 7158066364012550996100) (lf 954846693550620688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292748) (lf 8264979109117012951084) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726248130400632852) (lf 7674728333653995716650) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3244301)) (node (node (lf 5033287691) (lf 113259898847260) (lf 5033287691) (lf 5033287691)) (node (lf 99517816152213) (lf 122608164110348) (lf 99517816152213) (lf 99517816152213)) (lf 761941) (lf 3490135)) (node (node (lf 10134659219) (lf 954849988058529820) (lf 10134659219) (lf 10134659219)) (node (lf 106115624304816) (lf 7231862344203410636812) (lf 106115624304816) (lf 106115624304816)) (lf 15638257831) (lf 13087604888)) (node (node (lf 999886538786652302) (lf 927840489888661534) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15906513099) (lf 134152230699056) (lf 15906513099) (lf 15906513099)) (lf 958579) (lf 123158389915744))) (node (node (node (lf 11074117765) (lf 7379409277394614468624) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 927843789899939898) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777863) (lf 882809993186279486) (lf 1777863) (lf 1777863)) (lf 3440927)) (node (node (lf 9731940491) (lf 102265856917562) (lf 9731940491) (lf 9731940491)) (node (lf 1531963) (lf 1098994318561935396) (lf 1531963) (lf 1531963)) (lf 12986944728738600517712) (lf 3408241)) (node (node (lf 117110136316053) (lf 1008900880973791260) (lf 117110136316053) (lf 117110136316053)) (node (lf 14295834821) (lf 1098981672567603212) (lf 14295834821) (lf 14295834821)) (lf 7315742763) (lf 113262785134670)) (node (node (lf 125905692598437) (lf 8265042151815214858270) (lf 125905692598437) (lf 125905692598437)) (node (lf 1062970471896088716) (lf 130854635290686) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 958569) (lf 113262785364046))) (node (node (node (lf 11208417415) (lf 9371720687753653223440) (lf 11208417415) (lf 11208417415)) (node (lf 16040583335) (lf 1144030865665278036) (lf 16040583335) (lf 16040583335)) (node (lf 794713) (lf 1099005865044639848) (lf 794713) (lf 794713)) (lf 3457325)) (node (node (lf 87420906365063) (lf 113261778501710) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010609527555859234970) (lf 96766150443016) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1990887) (lf 3375485)) (node (node (lf 10671546503) (lf 116561118134300) (lf 10671546503) (lf 10671546503)) (node (lf 13490512007) (lf 1071960074937548814) (lf 13490512007) (lf 13490512007)) (lf 130307833233580) (lf 13087801372)) (node (node (lf 128104984289447) (lf 113261778632782) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750412361) (lf 846770199440212004) (lf 53331750412361) (lf 53331750412361)) (lf 208915397443676) (lf 1008913531397734458))) (node (node (node (lf 110511187370117) (lf 1144019868133081104) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390276241) (lf 927851487286640712) (lf 97318390276241) (lf 97318390276241)) (lf 1007643) (lf 3457353)) (node (node (lf 26939175837705) (lf 954873082366558280) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523341883) (lf 1152999579327774732) (lf 8523341883) (lf 8523341883)) (lf 15906709733) (lf 107212585435152)) (node (node (lf 12550660251) (lf 900812295054622750) (lf 12550660251) (lf 12550660251)) (node (lf 128107132035269) (lf 12617826342) (lf 128107132035269) (lf 128107132035269)) (lf 7449747505) (lf 927848736225869854)) (node (node (lf 15772000427) (lf 1008916278968844360) (lf 15772000427) (lf 15772000427)) (node (lf 15101206729) (lf 855787294433984550) (lf 15101206729) (lf 15101206729)) (lf 141304358772929) (lf 1008919579315667022))))) (node (node (node (node (node (lf 1138821) (lf 1144037461594194016) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 1144037461929738336) (lf 1417261) (lf 1417261)) (node (lf 696403) (lf 1071960076548161574) (lf 696403) (lf 696403)) (lf 17248813248)) (node (node (lf 110512261243017) (lf 9371873810140984098832) (lf 110512261243017) (lf 110512261243017)) (node (lf 7718002739) (lf 1008919579114340430) (lf 7718002739) (lf 7718002739)) (lf 1728715) (lf 3440975)) (node (node (lf 114908697059465) (lf 1144027565251346510) (lf 114908697059465) (lf 114908697059465)) (node (lf 140200686117051) (lf 93467883945996) (lf 140200686117051) (lf 140200686117051)) (lf 15906676933) (lf 837759150552727568)) (node (node (lf 10478164980977407000588) (lf 810742501530239006) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560262138234951729288) (lf 129753781469226) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1657385143260479536) (lf 94569275613228))) (node (node (node (lf 4630585349) (lf 837748699420655632) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884139) (lf 1008911881190768684) (lf 130304812884139) (lf 130304812884139)) (node (lf 9003002018649834406036) (lf 936852088397889584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522833)) (node (node (lf 10403045515) (lf 774706007527227422) (lf 10403045515) (lf 10403045515)) (node (lf 134702859460757) (lf 14161362986) (lf 134702859460757) (lf 134702859460757)) (lf 1810645) (lf 3375457)) (node (node (lf 7748434236364146507923) (lf 12886278172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441906352) (lf 8707628891700623392780) (lf 140750441906352) (lf 140750441906352)) (lf 1908841) (lf 12080930968)) (node (node (lf 303139) (lf 7379535385880762466334) (lf 303139) (lf 303139)) (node (lf 14027366541) (lf 12752224318) (lf 14027366541) (lf 14027366541)) (lf 134706483601589) (lf 954857689941966892))) (node (node (node (lf 7231862348606289805445) (lf 98967321968656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040468651) (lf 113262584037454) (lf 16040468651) (lf 16040468651)) (node (lf 1827015) (lf 1098982775300456510) (lf 1827015) (lf 1827015)) (lf 3195173)) (node (node (lf 11610988677) (lf 98967590469676) (lf 11610988677) (lf 11610988677)) (node (lf 103916399648939) (lf 122608164405296) (lf 103916399648939) (lf 103916399648939)) (lf 9445746397716005191888) (lf 3539313)) (node (node (lf 954862087049461892) (lf 113261777895452) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 14295801989) (lf 114358739402766) (lf 14295801989) (lf 14295801989)) (lf 15906726091) (lf 139648916717694)) (node (node (lf 6641602578041397330052) (lf 9371954882630858309662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100948774286038799349235726) (lf 17181573200) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1007675) (lf 139650057658494))) (node (node (node (lf 9740205138888510980100) (lf 1008905282241953808) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176731369614) (lf 1008911882130292794) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15101272265) (lf 140753864458356) (lf 15101272265) (lf 15101272265)) (lf 3350935)) (node (node (lf 13892722831) (lf 900822190256619578) (lf 13892722831) (lf 13892722831)) (node (lf 9224227823600260169882) (lf 7231862342004387381256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1925283) (lf 3506557)) (node (node (lf 972861642219094152) (lf 1008916274136809500) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729259987013) (lf 846773496901402644) (lf 57729259987013) (lf 57729259987013)) (lf 17114718443) (lf 116561319460892)) (node (node (lf 792726454291169416) (lf 900822191330361402) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465169) (lf 882808892064038948) (lf 5436465169) (lf 5436465169)) (lf 1720444884831944766) (lf 116561118781524)))) (node (node (node (node (lf 1138823) (lf 92369178460176) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 927840490828185644) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 855787294702420010) (lf 1745107) (lf 1745107)) (lf 3293443)) (node (node (lf 7379454317793297612932) (lf 86871619387420) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1089973376486105250) (lf 8265096218100487585864) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 1663131) (lf 3391829)) (node (node (lf 792713258540826760) (lf 92369580179484) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12819325087) (lf 107761535320076) (lf 12819325087) (lf 12819325087)) (lf 15369543845) (lf 900827137522073616)) (node (node (lf 1279072873654419468) (lf 7600833264370896437278) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7181295691) (lf 12617908272) (lf 7181295691) (lf 7181295691)) (lf 13651140117478999998514) (lf 13087801512))) (node (node (node (lf 4630683653) (lf 954842291477118992) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884133) (lf 7822347323339725979692) (lf 130304812884133) (lf 130304812884133)) (node (lf 729111) (lf 1098981674983522352) (lf 729111) (lf 729111)) (lf 3391773)) (node (node (lf 1155085) (lf 900806797093830686) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574676) (lf 1728700) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 778271) (lf 3490145)) (node (node (lf 1243039678052057092) (lf 139649252048924) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 614467) (lf 1153018271025725452) (lf 614467) (lf 614467)) (lf 128108608430249) (lf 102265521373242)) (node (node (lf 1368227) (lf 9371783745845017919518) (lf 1368227) (lf 1368227)) (node (lf 15906611397) (lf 15839232108) (lf 15906611397) (lf 15906611397)) (lf 134706416484532) (lf 102266661453859))) (node (node (node (lf 4764852231) (lf 954855489643642896) (lf 4764852231) (lf 4764852231)) (node (lf 16040583345) (lf 927851486481334344) (lf 16040583345) (lf 16040583345)) (node (lf 2023575) (lf 1071964476071067716) (lf 2023575) (lf 2023575)) (lf 3211559)) (node (node (lf 43432789811215) (lf 927836091439497260) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015911276715) (lf 76974940848136) (lf 105015911276715) (lf 105015911276715)) (lf 106994141370981130044981282) (lf 3408249)) (node (node (lf 2080563207) (lf 105565598990364) (lf 2080563207) (lf 2080563207)) (node (lf 5302198343) (lf 846767998940528654) (lf 5302198343) (lf 5302198343)) (lf 15772246187) (lf 13087604764)) (node (node (lf 1324114368157466630) (lf 927836092513239084) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 131405666967695) (lf 17181769832) (lf 131405666967695) (lf 131405666967695)) (lf 17114816699) (lf 105565599064122))) (node (node (node (lf 110510650499207) (lf 7822257235954015617040) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686313) (lf 8265042167208377647162) (lf 11879686313) (lf 11879686313)) (node (lf 1007709) (lf 1153055658985029712) (lf 1007709) (lf 1007709)) (lf 3260741)) (node (node (lf 13892837519) (lf 1144016570135068730) (lf 13892837519) (lf 13892837519)) (node (lf 106115557138605) (lf 882808890184990728) (lf 106115557138605) (lf 106115557138605)) (lf 8929278100447367282850) (lf 3408255)) (node (node (lf 118757524668552) (lf 1008922871206674460) (lf 118757524668552) (lf 118757524668552)) (node (lf 57729796874249) (lf 93469494558756) (lf 57729796874249) (lf 57729796874249)) (lf 17114718415) (lf 107213659291678)) (node (node (lf 1044931881915957384) (lf 1144016571208810554) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6510223377) (lf 1071960076413943844) (lf 6510223377) (lf 6510223377)) (lf 141304358985967) (lf 123158187999299)))) (node (node (node (node (lf 1204363) (lf 105563317993488) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 7379535393577343860780) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 1062952877561839658) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 2885787659) (lf 102264782405660) (lf 2885787659) (lf 2885787659)) (node (lf 103915996995749) (lf 9371900865823608832078) (lf 103915996995749) (lf 103915996995749)) (lf 6510321749) (lf 3359063)) (node (node (lf 936845489248256136) (lf 105563719712796) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 141300197744829) (lf 6272631652368769122316) (lf 141300197744829) (lf 141300197744829)) (lf 16040927463) (lf 1144021517400522768)) (node (node (lf 10551960982613777399822) (lf 837768497341087774) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1925323) (lf 127555160834096) (lf 1925323) (lf 1925323)) (lf 16846315699) (lf 123156577386531))) (node (node (node (lf 11074084997) (lf 810734804009205776) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 9371954890327439704108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12617996333166321254422) (lf 8707908134668730171440) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3522845)) (node (node (lf 24740957921293) (lf 1144001176972279838) (lf 24740957921293) (lf 24740957921293)) (node (lf 417831) (lf 116011094540324) (lf 417831) (lf 417831)) (lf 1826975) (lf 3309923)) (node (node (lf 117110136283283) (lf 900814488306286620) (lf 117110136283283) (lf 117110136283283)) (node (lf 1613893) (lf 1044938477039058956) (lf 1613893) (lf 1613893)) (lf 128108541313192) (lf 13087801496)) (node (node (lf 1315106069256880132) (lf 1008911880251244574) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 990906280788394124) (lf 114361960628286) (lf 990906280788394124) (lf 990906280788394124)) (lf 17114783987) (lf 12886376483))) (node (node (node (lf 13355786375) (lf 864785696119160848) (lf 13355786375) (lf 13355786375)) (node (lf 16040419495) (lf 954876382780489806) (lf 16040419495) (lf 16040419495)) (node (lf 5973385289) (lf 140751448539216) (lf 5973385289) (lf 5973385289)) (lf 3244331)) (node (node (lf 87420906365067) (lf 102266662223930) (lf 87420906365067) (lf 87420906365067)) (node (lf 138001528610987) (lf 78074452492296) (lf 138001528610987) (lf 138001528610987)) (lf 1876163) (lf 3506553)) (node (node (lf 10671562903) (lf 1008908577555300380) (lf 10671562903) (lf 10671562903)) (node (lf 6912794631) (lf 936852086116188174) (lf 6912794631) (lf 6912794631)) (lf 892973) (lf 13087703068)) (node (node (lf 97318121824421) (lf 102266662355002) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297806) (lf 17181868148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1711434936395595868) (lf 954865386523361338))) (node (node (node (lf 92918464454789) (lf 927847086018904080) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653521) (lf 8265096210403906191418) (lf 11879653521) (lf 11879653521)) (lf 679963) (lf 3375433)) (node (node (lf 26939175854093) (lf 123158188458080) (lf 26939175854093) (lf 26939175854093)) (node (lf 105565801316524) (lf 1071960074534895624) (lf 105565801316524) (lf 105565801316524)) (lf 7315693605) (lf 3539327)) (node (node (lf 3959676955) (lf 98967322083358) (lf 3959676955) (lf 3959676955)) (node (lf 99135754527527676485861384) (lf 127554355527716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449976881) (lf 105564056305694)) (node (node (lf 10994736881380117200906) (lf 123158188589152) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085573321) (lf 8560172045895129923620) (lf 123709085573321) (lf 123709085573321)) (lf 9445881521099197104318) (lf 954873085252239432)))) (node (node (node (node (lf 1089541) (lf 1008889889079164944) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786243596) (lf 9371783753541599313964) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 134704738771093) (lf 8560172049193664806954) (lf 134704738771093) (lf 134704738771093)) (lf 3244303)) (node (node (lf 9597722763) (lf 116558433779740) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573477) (lf 140752454778892) (lf 134702322573477) (lf 134702322573477)) (lf 6241820701) (lf 3359067)) (node (node (lf 10403094675) (lf 1008893184392282140) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231151792) (lf 8707601870102859120652) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16040911047) (lf 94568200896547)) (node (node (lf 999903581552459926) (lf 954862087652933662) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14027415693) (lf 17181311024) (lf 14027415693) (lf 14027415693)) (lf 7852679253) (lf 98967590559788))) (node (node (node (lf 13221601413) (lf 7822131135164449013776) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 954865387664212026) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2023641) (lf 936853188714823742) (lf 2023641) (lf 2023641)) (lf 3473695)) (node (node (lf 11610988683) (lf 12886278296) (lf 11610988683) (lf 11610988683)) (node (lf 34638576115755) (lf 140752454975524) (lf 34638576115755) (lf 34638576115755)) (lf 1585320401457348696) (lf 3441009)) (node (node (lf 117110136283269) (lf 1144008871808172060) (lf 117110136283269) (lf 117110136283269)) (node (lf 13490495621) (lf 140750105968652) (lf 13490495621) (lf 13490495621)) (lf 7449960491) (lf 116559172534356)) (node (node (lf 99517145063557) (lf 9371846796239801221150) (lf 99517145063557) (lf 99517145063557)) (node (lf 1062970472298741900) (lf 17181425726) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 206715971502168) (lf 116560313475156))) (node (node (node (lf 13356032135) (lf 837768496401563664) (lf 13356032135) (lf 13356032135)) (node (lf 16040386703) (lf 1144037462735044704) (lf 16040386703) (lf 16040386703)) (node (lf 729161) (lf 140753059151976) (lf 729161) (lf 729161)) (lf 3359035)) (node (node (lf 9731956871) (lf 116560313385044) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029098) (lf 12617580552) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1892547) (lf 3391869)) (node (node (lf 711652314142883974) (lf 123158187999260) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13893165191) (lf 12617678868) (lf 13893165191) (lf 13893165191)) (lf 1957999) (lf 109962102112284)) (node (node (lf 97318121808009) (lf 116560313516116) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465225) (lf 8707628904894762926116) (lf 5436465225) (lf 5436465225)) (lf 1711434936395595868) (lf 1144021520219095098))) (node (node (node (lf 110512261111941) (lf 7600959357463881646096) (lf 110512261111941) (lf 110512261111941)) (node (lf 106114751766673) (lf 954873085050912840) (lf 106114751766673) (lf 106114751766673)) (lf 104576584825608356753915930) (lf 3490121)) (node (node (lf 44531361882121) (lf 1008916277895102536) (lf 44531361882121) (lf 44531361882121)) (node (lf 69823216705567) (lf 81373255860236) (lf 69823216705567) (lf 69823216705567)) (lf 16443580645) (lf 107212047613968)) (node (node (lf 12550627475) (lf 927833892818894878) (lf 12550627475) (lf 12550627475)) (node (lf 128106595131529) (lf 17181229094) (lf 128106595131529) (lf 128106595131529)) (lf 7315726417) (lf 954852741804097566)) (node (node (lf 102815948431499) (lf 954876381975183438) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027399313) (lf 882808892198256678) (lf 14027399313) (lf 14027399313)) (lf 17249059040) (lf 1144027568137027662))))) (node (node (node (node (node (lf 1204357) (lf 1144037463741677664) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 837768498280611884) (lf 26941055131685) (lf 26941055131685)) (node (lf 680003) (lf 1098981674312433702) (lf 680003) (lf 680003)) (lf 3195139)) (node (node (lf 6198790635083801870468) (lf 8265096187314162008080) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102816485367955) (lf 1008922877649223764) (lf 102816485367955) (lf 102816485367955)) (lf 2056403) (lf 3457359)) (node (node (lf 114910844559503) (lf 1008922874964869204) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953575583) (lf 96766418878476) (lf 12953575583) (lf 12953575583)) (lf 15906676901) (lf 878304191582781456)) (node (node (lf 1279072873654468628) (lf 6862963501421172195358) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8560262142083443769480) (lf 134151828045866) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1657385143260282928) (lf 107213927809068))) (node (node (node (lf 1409392645) (lf 105562780172304) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 7822320301741961707564) (lf 130303739125901) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 1044938479454978096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227925)) (node (node (lf 11476787339) (lf 98966650945566) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 14966669354) (lf 134702322458773) (lf 134702322458773)) (lf 794719) (lf 3408225)) (node (node (lf 1220629) (lf 109962437656604) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 846773496364531724) (lf 1597507) (lf 1597507)) (lf 860263) (lf 12080840771)) (node (node (lf 319523) (lf 7600896314765679738910) (lf 319523) (lf 319523)) (node (lf 15906611409) (lf 13154877508) (lf 15906611409) (lf 15906611409)) (lf 134705544077493) (lf 954870334929666092))) (node (node (node (lf 1006706695) (lf 837761899331797008) (lf 1006706695) (lf 1006706695)) (node (lf 11879637135) (lf 116561118920788) (lf 11879637135) (lf 11879637135)) (node (lf 2023647) (lf 140750240579646) (lf 2023647) (lf 2023647)) (lf 3309861)) (node (node (lf 774698310208405636) (lf 837764098891923500) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916399648923) (lf 950367285326413872) (lf 103916399648923) (lf 103916399648923)) (lf 1013431976714764496) (lf 3424627)) (node (node (lf 954862087250813060) (lf 116560312827932) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 125908377182341) (lf 134149948997646) (lf 125908377182341) (lf 125908377182341)) (lf 15906726059) (lf 139651064201342)) (node (node (lf 8412526040113757855906) (lf 98967590600748) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100949364644900102929465358) (lf 129757942218856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523833403) (lf 139651064430718))) (node (node (node (lf 1188989884648439812) (lf 1144013271063314448) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176731336846) (lf 1144019870951653434) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15101272217) (lf 1153055657777070142) (lf 15101272217) (lf 15101272217)) (lf 3547567)) (node (node (lf 10671480971) (lf 927843788020891706) (lf 10671480971) (lf 10671480971)) (node (lf 106115557187765) (lf 846767998537875464) (lf 106115557187765) (lf 106115557187765)) (lf 1990851) (lf 3539325)) (node (node (lf 118757524684948) (lf 1144024264971190300) (lf 118757524684948) (lf 118757524684948)) (node (lf 57729796874309) (lf 882808890990297108) (lf 57729796874309) (lf 57729796874309)) (lf 16040943823) (lf 123158389325852)) (node (node (lf 1044931881915957412) (lf 927843789094633530) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6510223433) (lf 936852087592583204) (lf 6510223433) (lf 6510223433)) (lf 1720444884026638398) (lf 116561320345684)))) (node (node (node (node (lf 1204359) (lf 774702708455473168) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 954862088592457772) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728707) (lf 882808892466692138) (lf 1728707) (lf 1728707)) (lf 3514795)) (node (node (lf 7379454317793767399558) (lf 11275534364) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1089970077883973778) (lf 9371900862525073948744) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 2056347) (lf 3424597)) (node (node (lf 936828446616682632) (lf 774706000279355420) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 17114325179) (lf 129751768203276) (lf 17114325179) (lf 17114325179)) (lf 7047274567) (lf 954852740864573456)) (node (node (lf 1302559) (lf 7822194193255813709854) (lf 1302559) (lf 1302559)) (node (lf 5302214667) (lf 104465416306736) (lf 5302214667) (lf 5302214667)) (lf 16577896691) (lf 113262785265742))) (node (node (node (lf 4630814725) (lf 1008885487810871312) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 9371873825534146887724) (lf 130303739076749) (lf 130303739076749)) (node (lf 680007) (lf 140750106263600) (lf 680007) (lf 680007)) (lf 3440925)) (node (node (lf 15944059559947) (lf 927828394858102814) (lf 15944059559947) (lf 15944059559947)) (node (lf 1098977826827436180) (lf 1827004) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1843423) (lf 3514795)) (node (node (lf 1243039678521843716) (lf 98967589584924) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1614019) (lf 855787292689154060) (lf 1614019) (lf 1614019)) (lf 128108474212521) (lf 102264782479418)) (node (node (lf 1400995) (lf 900825489194156062) (lf 1400995) (lf 1400995)) (node (lf 15906414733) (lf 15973449838) (lf 15906414733) (lf 15906414733)) (lf 1103514964915290292) (lf 102266662314042))) (node (node (node (lf 9597689991) (lf 1144006673993547792) (lf 9597689991) (lf 9597689991)) (node (lf 16040468623) (lf 954873084245606472) (lf 16040468623) (lf 16040468623)) (node (lf 9076798002143725928598) (lf 1044949475376562256) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3309863)) (node (node (lf 43432789794827) (lf 954857689203769388) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015911276699) (lf 846753704886501384) (lf 105015911276699) (lf 105015911276699)) (lf 1892581) (lf 3424633)) (node (node (lf 253975) (lf 900822184887795740) (lf 253975) (lf 253975)) (node (lf 6912811079) (lf 846770197963816974) (lf 6912811079) (lf 6912811079)) (lf 1941613) (lf 94568939094044)) (node (node (lf 11342766215) (lf 954857690277511212) (lf 11342766215) (lf 11342766215)) (node (lf 131405532684431) (lf 130857722298476) (lf 131405532684431) (lf 131405532684431)) (lf 16846315707) (lf 107215270133818))) (node (node (node (lf 92919001325703) (lf 8264979093723850162192) (lf 92919001325703) (lf 92919001325703)) (node (lf 12953460909) (lf 9371846811632964010042) (lf 12953460909) (lf 12953460909)) (node (lf 761883) (lf 1153055660595642472) (lf 761883) (lf 761883)) (lf 3293509)) (node (node (lf 7600770206283894702214) (lf 109964048924744) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105565801365684) (lf 936852085713534984) (lf 105565801365684) (lf 105565801365684)) (lf 1876069) (lf 3441023)) (node (node (lf 1269787) (lf 1144030862041055260) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485877828) (lf 96768029491236) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1144045712696983758) (lf 107214464598046)) (node (node (lf 1044931881915941000) (lf 109964049055816) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027448521) (lf 1098981674178215972) (lf 14027448521) (lf 14027448521)) (lf 141304358985919) (lf 123158390112352)))) (node (node (node (node (lf 1597579) (lf 900803498022076432) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 7600896322462261133356) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135043605) (lf 1071960076816597034) (lf 64327135043605) (lf 64327135043605)) (lf 3293449)) (node (node (lf 5033271307) (lf 12886147100) (lf 5033271307) (lf 5033271307)) (node (lf 103915996995733) (lf 9371954912317672259668) (lf 103915996995733) (lf 103915996995733)) (lf 794717) (lf 3408215)) (node (node (lf 936845489248239752) (lf 900806791724777500) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 141300197744817) (lf 6493992581253686394892) (lf 141300197744817) (lf 141300197744817)) (lf 16577798375) (lf 13087473692)) (node (node (lf 10551960982613777367054) (lf 105565197156382) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663115) (lf 129754184122416) (lf 1663115) (lf 1663115)) (lf 9224480056519836713138) (lf 123156577935456))) (node (node (node (lf 13221568645) (lf 6862900443329807499280) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 105565599989818) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777875) (lf 882808893003563058) (lf 1777875) (lf 1777875)) (lf 3359007)) (node (node (lf 9887652990688889487364) (lf 94569275523116) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 516135) (lf 122608164306980) (lf 516135) (lf 516135)) (lf 1843297) (lf 3285391)) (node (node (lf 99516071190661) (lf 927836086473162780) (lf 99516071190661) (lf 99516071190661)) (node (lf 11953940559313576148996) (lf 1062952875548573708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 128108407095464) (lf 109962102767688)) (node (node (lf 99517413531813) (lf 7600959365160463040542) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062963874826322060) (lf 127556100358206) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 17114783975) (lf 12886376611))) (node (node (node (lf 11208351879) (lf 7600833256674315042832) (lf 11208351879) (lf 11208351879)) (node (lf 12819193999) (lf 1144027567130394702) (lf 12819193999) (lf 12819193999)) (node (lf 729173) (lf 1062977068025610344) (lf 729173) (lf 729173)) (lf 3309867)) (node (node (lf 9731956875) (lf 12886376600) (lf 9731956875) (lf 9731956875)) (node (lf 102816351084699) (lf 846754804398145544) (lf 102816351084699) (lf 102816351084699)) (lf 1876131) (lf 3187075)) (node (node (lf 10268893319) (lf 1144016568389681180) (lf 10268893319) (lf 10268893319)) (node (lf 98531217785703672605851654) (lf 1044938477173276686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726061) (lf 107214866432028)) (node (node (lf 92919941079177) (lf 12886376616) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092016033906830) (lf 846768000416923684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 208915397509228) (lf 954870335869190202))) (node (node (node (lf 110510650499205) (lf 954868683783176208) (lf 110510650499205) (lf 110510650499205)) (node (lf 12953460881) (lf 9371900854828492554298) (lf 12953460881) (lf 12953460881)) (lf 1007691) (lf 3408201)) (node (node (lf 26939175854089) (lf 139650862874750) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564735) (lf 78074720927756) (lf 1564735) (lf 1564735)) (lf 7852564549) (lf 13087473699)) (node (node (lf 10671579283) (lf 837761900271321118) (lf 10671579283) (lf 10671579283)) (node (lf 110514274869385) (lf 129753378816036) (lf 110514274869385) (lf 110514274869385)) (lf 7449944145) (lf 107215269904414)) (node (node (lf 12550774955) (lf 139650863005822) (lf 12550774955) (lf 12550774955)) (node (lf 114912858284177) (lf 846770199574429734) (lf 114912858284177) (lf 114912858284177)) (lf 9445881518900173848766) (lf 1008916280780783688)))) (node (node (node (node (lf 872488965) (lf 1143997877900525584) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 900825490133680172) (lf 97318390292621) (lf 97318390292621)) (node (lf 134704470204565) (lf 9003056036550084984874) (lf 134704470204565) (lf 134704470204565)) (lf 3375377)) (node (node (lf 10403029131) (lf 123155503644700) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573461) (lf 950349691261059092) (lf 134702322573461) (lf 134702322573461)) (lf 761885) (lf 3391835)) (node (node (lf 12013707411) (lf 94569274638364) (lf 12013707411) (lf 12013707411)) (node (lf 140750441922748) (lf 846767998806310924) (lf 140750441922748) (lf 140750441922748)) (lf 16040911015) (lf 94568939978796)) (node (node (lf 999903581552459918) (lf 1008905283181477918) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15906463941) (lf 12617924658) (lf 15906463941) (lf 15906463941)) (lf 958565) (lf 837764099630121004))) (node (node (node (lf 11074183301) (lf 8264852992934283558928) (lf 11074183301) (lf 11074183301)) (node (lf 11879669927) (lf 1008908583192756282) (lf 11879669927) (lf 11879669927)) (node (lf 1777815) (lf 1044939579771912254) (lf 1777815) (lf 1777815)) (lf 3490079)) (node (node (lf 95117487743109) (lf 116559508078676) (lf 95117487743109) (lf 95117487743109)) (node (lf 11585104751532957909018) (lf 122608164356138) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1585320401457348688) (lf 3457393)) (node (node (lf 810731505810817156) (lf 102266661453852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 125908377215173) (lf 96766553096206) (lf 125908377215173) (lf 125908377215173)) (lf 7181262891) (lf 116561320018004)) (node (node (lf 125906229469349) (lf 7822347315643144585246) (lf 125906229469349) (lf 125906229469349)) (node (lf 61028331806735) (lf 114362363281476) (lf 61028331806735) (lf 61028331806735)) (lf 2056315) (lf 116561320247380))) (node (node (node (lf 7305658333200028598407) (lf 105565197041680) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583311) (lf 900825491073204282) (lf 16040583311) (lf 16040583311)) (node (lf 15101272277) (lf 1071986466303623276) (lf 15101272277) (lf 15101272277)) (lf 3391803)) (node (node (lf 113809185431687) (lf 123157383151712) (lf 113809185431687) (lf 113809185431687)) (node (lf 9224227824150620029082) (lf 104462731952136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892515) (lf 3416479)) (node (node (lf 84122774184073) (lf 139650862661660) (lf 84122774184073) (lf 84122774184073)) (node (lf 8486430125394151096454) (lf 846766899831537684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449927759) (lf 109964249595932)) (node (node (lf 128104984289445) (lf 123157383282784) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535523123217) (lf 846773497975144484) (lf 44535523123217) (lf 44535523123217)) (lf 208914994790492) (lf 109964049014856))) (node (node (node (lf 92919001391241) (lf 7822320286348798918672) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751733905) (lf 1008916280579457096) (lf 106114751733905) (lf 106114751733905)) (lf 1810635) (lf 3244363)) (node (node (lf 10035389090457605750796) (lf 1144024266716463176) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8523341855) (lf 6493920523659648335884) (lf 8523341855) (lf 8523341855)) (lf 15638241477) (lf 878288798419763216)) (node (node (lf 12550627467) (lf 954855490583167006) (lf 12550627467) (lf 12550627467)) (node (lf 8560262142083443769540) (lf 96768432144426) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315726385) (lf 954870333990141982)) (node (node (lf 12550758539) (lf 1144027566325088334) (lf 12550758539) (lf 12550758539)) (node (lf 15101206673) (lf 936852087726800934) (lf 15101206673) (lf 15101206673)) (lf 17249059008) (lf 1008922875703066708))))))
set_option maxRecDepth 524288 in
private def p23362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10b624c85c702e60bf4675842d05b933962558ce5097133e62c183c30a9e33e26a2c0c10035350e22d84991a3135060aa84b505ee03840d04d3f869a0dca69ec6d10d79331624e8cc48c1b0004351860c9a7705fc1cb849095cb12b417f8ae49a731014093841a8c5b1a9c36f862d031134de09380ad030934d622581648c4332fc31046918d5e1a42699c4af08ce1322312c6670c491a0e37586829a6300c40634d09895e3422697ccdd0d7134b623d846d030d108620684208c97103432546bf8d821afa65dc311096632ea68ac155096a066c0b5816701aa04c44e34425881a109236ecd150db934ae17e82dd89560b72693c13d026a006a691c52b06e5339e25384970b82339a346c49b0d19345636f86cc9a1b18cc35786e48d1b170420284570b421a3216ec2dd032533ce231816693a710142d0841a93a3049c0c349cd88c633fa4e5c08119191a3620d868d0d221b7c35786cd0dda1b942de85e3139315c42ea49c780e601a400d4973894e116c24b8cc2923f0c2418d465f8dbe197a2b2c5650f0d210e1a686958dd61a5421a47878b6a16dc276478588f6336a343c6f10c6f1b0434343b9923e0ee44b987870f0a272c228843d029e05c42568499097a1a94375863715ca064417b82ff05f2274c4e485cd19e6271c4214787923e05c44e589cd13a212bc68189d30bf61e1a681c4ad05fe34324e6c91f1396053c0b884ad08b6126425e86a50dd618dc572819105ee0bfc17c80c913a6272425985cd138e210c67980cd089227342b6839307ad271e13b89c6939f049c67f49c786360b9c4e348b788b6126425e4787894613221dcc91f1a060ee43c2c9d108ce22da1e6c4ab1a290ee6228843f087a10dc25a87850f0e129c25b8499139634444e481731a32274c185819d034232e4241848d091e05dc25e85f90d4e171436f862d0dba061c0c485d90bb6049c05685990b42153c4e7842908c20ee41a283cd0036036c2014d19894e171c17d8ce69a0712d448f8d1913a6272c1858d231a32274c253845b0932349c4e484bd0d4e1b7c31686dd02e617146814d27861612d46934d29896a17341888c77089a18142f94d199396170469486eb0dd23462694c49f0c561b6c69489c902e6340e0c385d9024e16642d08d029a5312d41818d27997622da692c4ab0b821792691c9d10bf6132424084830be611340ce4d2187fe328a63bc4b5062231da212c13b0849347e05680fe897311641f384b89a3b038c6414d1b8b82336a68cc4b5095617942f182f705f615844e489cd02f603b40cf4d17860e0c7a68ac2fb0bc9344e28081c69a2312d46884d0d8b8234345724d11860631da659c40d1965190633386409a1f128c1ff84c699c71bac6714d0d8592336a685c4b51a130c3465d4d0789660c2c0ce848f0be533a667486369a0b172c2e484ec8b2f10442e485969a0733fc4e74d018966173418885f899ff1034252842499fb103421244218676108267dc4fb0ab533e61c583ba99ef02b40c44cf5881a1082356c6af0d5902460b98186811f023c001809099e712cc06689cd061e15b42fc4cf18aca15ac2764cc5880a3312677c5c50bb133b62538b1b0d4a1bac31b8ae499d712ac6734ce98dd61a92671c4ab19c5339e25e8ce58d4a1bac671c6e90bc933860bc80d50335332e665868c99bf1a9466ec6eb0dd1336e25582ff0bc933661ac838699af1b7c36e4cd58d4e2c6a669c6910d5e1b942ec4cd18d122c6a347c6d10d1d333e20284530836322c58d4ccd8dba332e36f86ec999312ac2e08cbd0dba1b7c37685e4998f0c3c2f94cc588361a3c368862f030d330e2ec84bd0d131a2436e4cc18b32176231fc6af0c7d32fe36f862c997b17042ec4cbb82aa31da651c4af194532e60bc819c8c97129419d84228a43019432586d70c2101760d6852100b9089e2a380a1044e080a65bc4fb0a36076c2994cb58a1216aa659c4a1084932c628c838086730ca419c466f8d4619ba321c5150c8532be1d083b109210d6e1ad801a995b13f4299405d80ba074a655c5410ab532a60bf817d0035181e3038000994f141c2ad44f7865213dc20b8338994b06ac01f82a10395194e1d6839f09210a460d582908a2b1b5c32543cf8a2a14ca02cc33100b20f3c28e835e8ca3150c2a284908c331b64329447f877a18621a4c32f008614341a443bd8dae19421dbc3bd08fe0eda359c1ab008614340e442918a16164c14880070395182e30586b30999328e250845f098d32863758636993f13fc2984511809214440e64c9d83da079428085309937164c64cc4fd0b51325e369867b8d8219ea29bc4af08ca100426345358a6e133c29a4c95895e103422f844e992712bc1f8839307a5087e050821f018d324663d81a3071305e400d4383871210ec1c14c8f88d205a2646c46902d5322e3538c898dbe1a32643c62d0d131b7c353460f8c1e1a22642c13b02d1320e258835907260fbc1e94c8183ee09b41324c7f8b9a17d263ec4af07f6128c26242dd8bca0b2631f86af0de505b60b982be82c705b421f816281530b24054820285b70b7424782da98f705640bb81a298f313f42984c7782f6067263ac449087a02141c245738aee15cc62b4b1b894e114c24a84bc95cb053c0c940a3813e028c2484ad189ca134401f81ca80532b94014802315a12b9658d801f15c9) (q (ReplayFast.packedGroup 6 0x14bc2764de5839e07926f1c3090be528862e682de941317042ea85bd0ae2178a23cc0cd08f206d2499c20105c1232606681908ccb09cc18e46498006074a2b4c6650c91158e2b4856309d91a2e22e834d095205c406683c70d0a1a2c51186410862064236ac6d5119228244994a1f82e2064a499c8c912661b54250846719fa328c2118d5b143e0fc4510834d0b320cd41ec845d0a560dbc6f0c67b0da616f2695c14f1a5526264c48418944b17143384a239a9210d41b9814914491b5636a81271446126c4998d5b143e11542d0852b1bbf106c4c4cc891aa91b5651188c91266119c36a898910ab05540b346d59266356c50f88c908ce128c26283f114420d3422a83d91a1e21540668167029236d46b4467f8b7a19fc36a4ddd829e346c21a86ee992311746484d619ac206426edc4fd18f2376626d85aa8cc7053c0c842bf857e198c3734dd7872e0eea6eacc87097916462c885aa9ba7055c0454dd1813a031a6e7c5cd0bf1372e0938168944b01840b543d186b20f42499c8c912662894504c13b141128965128497119224cc231845b097a1aa434b8dcb143e14ac6e6ccff0b3216f26e5c8c91266118c3254dc98d5a12fa6e3c44d02cd037e06f801a8d871b0c20d4dc58346039e07380e90035370e3548dc18d2e16f229cc5390ce136fe67484ba9b7b01fc0b14dbb8a9e0eea6dcc3c701ee162269ac43b1a6924ce5128933143e0f9c5118453092a12ec6dbc6a91b6b1a5c6674c9b8552326c1584db3889a05aa6d8c15502d5358621983c4926723242348a251446125422989330772021425e86a7197e05ac0b181551ac136be12a81ff03ca06f400d4dad8176006a6d5c2f902ea35ba23cc479032136a666e8d929b4f15742fc4da580a6079a6d1c44907ad368664489d29b3f15742f14d9d9ac617526cdc3c30d0e178a6ccc44d0339365e1a680cd1ad235241b94d95815a0eea6c9c5c11b0d36460448d8f801e04fa6c6c3131b1717342f94d898c6e18f269cc5991a71361e2b085e29b0b00e40634d838786360623b85e29aff07fc1704ae580fa0d041c04785994233743c28ae49afb1bb466b86c69af717042f142d985b212426bcc405070e0e0c1a583350ce6322420c4d7782f6068a6bac033011135ce00a813e9ae313f463c8d6d89b616a26b4c63b0d0a1a7a6a7c5c70bc9348e2cc8d4e99f30e5c1da4ccf8b42324629585bc991709742fc4c858a06156a45bc4950b422c6c64584188dd7126425e81710d4a32840c846df99ba178a361cc890d4e12f2307c3c30b06183c36146d9869a348a36bc48d07ad1b46064810e8b670e4c1e845ad8b66134c2d646cf88f20f12364c2750229183624a85a10976322c20d44cd8c1a1332363c49f19dd1b062a482028d6f010c28681ca8c27184c05b46b587260f4a30dc39b0921184e000861a8c0f181c30946af86b20dfa01bc033006e108a351c055089d1a862548cf88d3f12a46b6469d88c635a234dc4b519211a6624a8cce8ccf116c68c45e9894e22da260c463190906562568194866f129c26041cd834e07320f9c1a903e507d60d481f486530ca419b43c589520f1220dc405083510662028418897f129c25f45e5895617920ccc4ad033106462568190832f12b40cb45e38956178a1e4c4ab0bd10f1e25483c8878712a41e141b589520f1a0d2c1a50369198e333866288fb1abc23e467f8d5e19fa311c6af0c4518ce35786328cfb1abc33e40018d920002313c6c90c4d185636486148c0f1b64303466b8db219aa322c6d90c89196e360865a8b1b1b442c644358da210d234bc6d10d9d1a0636f86808cb31b7c32c46718dd61a5a32ec6eb0cb91996332867087231a8c1c846178d46185a314c6b70c510d5e36b83568b1b1b1c2c644cd8d6a133223ec6a108f91a5e34e847c8d031a7c23e44358d3210d233fc69b086919ce34b843487231a041c846098cfe0e421abc67306ad000630480009a57171c0ba8d2a8973129c25c4d6f829e064e25681928977129c25d442188c212942104d4782aa06722f3c4ab0bcd343e2578d0e997311a46a34c7f896a32e227bc02d09ed0a4614e8290899712cc63f41cb8356072a054c1af015104962098124838f06ac0e341c9835607220e2c1ab0389074e0d681d2899312bc26544c7895e1322262c4af098d12c625784c4885310342144423881a108a213c40d084d0f4e25883d286bf0cc41af4203835e080a1eac4b107a90f4625883d087af12c41eb45f9896617e22fac4b30be90a4e0d88292851f06c4147428b83620a2a146c1b10519068625a81a0833712d40cd419d896a06720cfc4b5033d17ce25985f28bef12cc2fb4d5b88ca356a2cbc5b50b2d089e0d7822698fb119463e4c7b896a31ea0d1c4b5034535b60c88479078935ae32f86389ad3059c0b58133138d338625a8ce09acf0cd41c04ac9882e2b226adc4af1ab5359624f80909a7b05c468146799a7a19e26b1c6910dc935864c481271abf05c40c34d5d8b82127c2ec4cc3894e330a663c4b30b9a331a06ac0d501b7036c00d4d5b89460fec26344bd894e12f26acc5c512e5355e25183f10765355636685bc9aa70f6c69f4d5187ce1622689c1ab1a25353e0938cfc9a9b049c0b34d4b87e60eca6a4c6d10cf118d633386349a8f0554040816499d705c457246e98dd61ba41e6c5c70799) (ReplayFast.packedGroup 6 0xd661ac83989e3f142c2d54f1d99ba349278dc26f06393c660d582a880fb01f40de81e49e2f06fc1584f15806e0592789c52b1095336623283f519b13c464c98a2f019a216a787c5a1148d3c36198840f089d2cae05c80bf00350a1e1438dc695ff2cac20b8afe9b8f054c0924c23887a371a02fc15700bd2d966118c2d082e2d92785c605198d3c263b1876500353c1e09d8dbc944b05d4512441b88ae106a782c2b10552164c1494f03810a058a780c30d1ca53bfe2e385611b353bf62da828e9df71684664419f8342067c21f848309893be621d84c49d27137c0d681af09ca15bc1314e21893239ba572c2ed1d2522de1038e208b1b1184572440988a622da1c8c4090b190d5e196839086570cac1ab4e8b89463a2a346c4ab0d1938760aa8d108bbf117c2ef42a7854e387277bc2890b2d3bd614182c303e208e414a82369de712e41f386ab0d7e162a1e1c3db069a0f0a1bbc05506ee0d7a762cec505613bc60bd819a9ddf05540b58ce1138d3b7e197833109ba13542308ede9ddb0c0418d4eeb8b421efa774c4dd09aa14ca669c45319a53b9e3768cd70ba9355e19783331aad3b9617b831a9dc7117c2508cf49dc30cbc19984a307fe0eca76fc37f0702020c2994edd84fa3b6e17683249db30c241914ecb87fa3b2a76bc32f09ce1354231842319ea04ec2d5441b8b42106a0afc15f089d3b563cd8ecf810a3b3a769c1dd03913b4629587389d9f0cbc198846907093a7e74f8c109d9b0b4c2484ecb865e0cc4040846907013b0e0ef8ec29b3b06dc13c81ee8cf30f7469f86790b150e6606c839907a5106e24d8d9d08353b2617581f7046a0a7416d45df8942108a2ebc26b1d9111b62eb846d0bbd3b262aa85868c1b116c3064663819a198a6fccdf9097d3b1e15885031d8b0aa42c985a895532b145548abe9d2b0c041134ab79c2227da035c06b1bc914462d089f2834f069c2884aa9840e2ada553c03b1d292a8e5518aa9040e2a9a761c501158300ec0e44a9d9582083454e46278c4e1952760c50103c23afe01a81c89d7b254c17d896e80a7014c0e9453b8a7607ca1e4c03301150b2616483c88c87190c0254ebb83a2079a75cc45914f93ade02481cc8a2712cc25785fc8097012c0e6c51303993ad62ab84ec813b02740774eb382e212640c24def88a637ba671cce3097d3ac631684be9c7f0c1c71f45dd8b8a0be424f81711ade18e465f865f19ae062416082110bb93abe2338d0e9d5b0d341ed83c49d570f840da4ea988ce059a753c27706353a962c9828e814b0474052801a985f116419b4bcf88ba14ac6e04bc9964e2f7c10c8c2893f714ac4fd4b99979e2e642bf8bc897e30d8429849d98a56276259ecc2f17e2084c59e4ea398262fa41038c269d432fa459a8213184d0236019808c9d3f2f9c1068b329d3b0ac408f82929d0f3a747438b23041e2c62743c2111d0d3a7659b8beb041a305274dc003001e050274cc52b0fed3a5e0c084909d2b141c0e44e9384f20c72748c7f707ba1fea747cc3f057a304a746c27706413a2e1f884b09d1314ac62e41c78a16071a743c21917b53a160518d849d0701e4740c06f003539fe0518389018d39f601c81449cf700240058786831b128422f84c68307060c237818c9cf3125c73bc45b097939d623584ba9ce70c2c06a4e71894a10a2021c03f0086108a708c14f08b60bfc7088e6f9bf212f2736c63d0c6e18ec25680cd069a10d423883c49cd715b42654e698342123422583d69ccf02d413585550435399628185aa9cc733d467e8041027d3986240848305c1397e17c8ba49bd70bfc6f58cea9cbb100c325c4610c95396e26c8530871300e401e842281ab056406a815b82b206840cf815b071139663c385f681bb035c06e801a9caf01d4035801a9c2700ec7094e5584d62e5a2b2c5f30aca17d26f6c14f02e20bfc6f681929ca705ec0cf4e51887e112c1c24e4f87fa0e0a284c50907093936003828e82b305dc0ac819c8d87125436145698ad20ca2725c303033d39260ac8d109c8f07dc16d4e45891617d22f3c5610bcd390e0be828e9c8316541474e3f81c2067a716c4a31c59210e0a788429c7b115c22e88fa9c6f17ec71b4e3b860e38e607081a09c6f38dc263843d087e341a71bc48309020c2c6cc830b0be538d618381a09c6712a44214e318b422f52717c52b1799383e1748e0e9c5b0ffc2644e2b81da067a714c5fb17a9334e24d85a119a6106a713c4970ccd38962d08a589c3f387c7138e251811389e1038213164538961068b269c3f2f7c70f8bda9c47081c10a8c149c43083c6144e1f84122c6270ec03f1c37142c0e54e1988b6115c48345178a32145c2274e17892a106a2d7c50b0b5d385667184ba9c27141c11781ca9c2311bc23682dc9c1f0c040fb82e0967f09e411e46e98dd21b6a57bc173093e062256acaf715aa03ec59f4e0d87da12fa6afc4991abd382e2e082fd0d8e33342f24ce399c61a920a3ccbf19a9050e0a38007028538262d085d89c0f1b1c702ccd70c71380e00280889c0300ec0634dff814e006a304c60b0c1137f63348328994f151c6534dfb851213b26fcc7850d4937de19984909beb16844b94df38a1616a26f8cde7097937be24a84ba9bdb33a458d4deb8592179a6f4c44d0345379e17c81750d4a32846b7452f8a0e00ec0e5452d8a5a))) (q (ReplayFast.packedGroup 6 0x18a43364fe9892a10627f3c5c51fcb15542ed405f839e017a7f1c085191d3f861f180cd1ac31a0c650847b08ee35821a2c34508453f6e0db823488f33f6c1f184789fbb03347ee4fdf8b36167c2664fdd88f23f6e21983c69fb315547ebc26b0b1527264e485bc9f8f15b41e8c39307de0f4273ac30f0ac90f1631e8ca10c6e1a9473a83c49f7703346b04f9989323f5c25d4f9184ea3eea779c52b1de5375624c8dd51d6529ee1f08a7a9b6710f46d94f8788b638826bfcca91afe006a7b5c153026205926dbc2f914c53686041827b088935e61a2842886a70d4c2664d67841e2e026a8c02309ea069267bcb2b02192f0e10c8b96956714ac6a8428782620a1a4e9c1b91951262613881f704c10d0623481390681210e4e88cfc8d9b166465946c9838208ca350c0830d9119fe0d881af05b511161fe8f9886c702b47594343895a0d0c20285a108ae111475786050d42053c1b183f307fa2a1453f834d0a5619fa1b1ceaf08ae168424d84050d9a29fc29585bd13121b2c34a836317891b3622b85a10936020423486cc8d43111475786050d4205c41a184570b42126c58d84090d4e0cd465f8c8919ae33dc4e981271b7a11b42a783b707fa3e42366cd790a4a16f40b186cd024e3682350c4451d5e0d0c22b849b12ba1a844ac8db709711a8622b85a1093612b41fe808108d2053c6bc8525139626242258d66888b11146ad88ef0a560ffc1a184570b42126c20a8405095a053c2de89890d961a541b18bc2888b0d0c22b85a111ea18147c68d590d4e235c4718cd7176611b417585550da90d0e25686a11d5e0d0c543895b08b6125c0b88f8d0d4a1a9c6508cbf19ee1814559844514fa0f9c5e283f310862a0a222c3fd0102043c06481910292272a1a1ceaf094a118c76b8605088a3dac7ec8fc7149211747c3834317aa376c71743439f1a1a946508171094a166467a87b7068638846b78a4b05ee17342b24fc78c0a3c1c7e34fd993de3c1c5214f919f8e27ba7b5c44508c63abc4ae845b092e3dac354869712b214ac6e6813b128111161fe84449ed712ec25c83d9088a2562727c69708ba16f2222c64b027204ec2108e4f088a13f47b5444588c61294206864b067602047c88133070211141ad80a3072e3ed2350c8f31a423f64477845d094a23d444b849702e23e3435286a70d521aac650868319ba32fc6a486bf19ee18147e3852b07ce2f345e283f311e20d346c98d3f06de23dc03083350d42157413a810d173a03242ba819517a20bdc7b885b70bed3f66252864b0a6e049c47a889708b63e347ebc6a7197e357a36ec6dd0b793f56132805703a53f4e282850319e93f4601c81409f9f018469f4fcd84e204327e5c5050ab53f260db81f705d608d235ac3f30d693f1e29a8e2e9f8b13642ad4fc387ce0f845344fc19b821bba7d7c4d7035613a47d740a98a8e02a2665cd2519963d0a7dfc55518c13ef637286ad1cf13eee06e810c9f7313942ad4fb78b4235627dac3fd06760ed27d9c07502193ec637286ad0971161635f85849ad735ac1604faf8b520aba7d6c52b11310a1e0be82869f5701e409b81629eff0bac7bf4fa98b4e3e9e1a184289ef73dec3534fa59c0a33ba7d1c30f1f393e8605a818897872f0c6b88bc09f3f15542364f9d85d6391a1a0c341006e0e2402180449f37049c7a1c49b1e85393e19d80811c9d01b619d846106b601b41c046dd8dba11b27ccc0c3022d3be625183f11df216ca7cbc3f109893e562008ca29f27119c2624f8f86863b8a2c8c5ad091612042c883431f1d3e46245848108420cec2c88f8f8a060eca7c6c49709793e2e7c583e507d623e27c5c81707ba20627c4c6e70d8d3e1e1778bb2996b108c65a8cfc9f0b34340c44f838d7e1b8a7c0c5a1176118c635f86309eff07dc73046c58c4a1b126d7c52b13f12d4629589ee965b17341878dcf05c209146d74aeb965a2bac0798b509d8b0524647450988d202140db8d351d8a0ac464d85089e4732840a7817505f228940cc838b1e45262622b89889dcf16847734cb388be32ca7bec1c304690d6e198835a9ef7335c2364f798b4221327bbc52b14853dd62ff818c9ee717042e28a669ee313ec2984f478b323d1a290c1a7009214827b7c6050be53db626b8f6b89d216aa6ecc4cf1bb10afe15f8cee9ed3135427385aa9ecf137427385b91e193d9626a84dd0a613d8e28b85309ec3168452d4f5f89ae137c0d681ab0a62079a7aec25103cd3d6e03c81629eb300fc06f4f57836e0ac274ece9d05553d5618485fc9ea7151c1014f51835606bc1194f4f83de14b47a44f4d85f20bfc53c4f4b836e08ca7a4c1ef03ca146c63c43998bf60c141cc84c69e5717ec7954d2f9a5e162a7a3c28305553d16192831b060a17f259fc1b7167d0b7e08f82de9e87115c4e94f4184e60c6a79fc0cd07893b9e2e08ee69e4f17ec7934f3d89a213842d44ee79dce349279dc43909213c7e2c98f1e9e73140c28284289e6f09bc18d4a25895a289206fc5070395036606c80de83fb07f41704f358a9e08e2799c59905060ab2623c309188d0d761ae83d69e6307dc1324f2f83ee098a265c305099536966d281ee9e5b1a246774f1d9e3a1b6a6cecd9d036e36966d280889e570c1418f4f2985fa353a793c309063d3c961828d8a9e4703241eb4f218b8238521ccc43d1b15) (q (ReplayFast.packedGroup 6 0x3fee0938f989e6309bc7984ea585b63a941704feb806a058a752c17d1d493f96064856d1fd53cae1738f2a9f6b05240b34d2780fe05a219ec0e11e01097e1e8825f190501b619e848d09060ff43258fb5068204746c080bb00da349a19ec48d09060ff419e80c107693f160aa90429ddf13c47774f9782f6173418882e0805300940144f47862603b42fc848b091e0f5c22581a29df7126c77d4c8d810a3232778c1ef03da06f40e78d7e9c4710842014d638b5a2ec262fc14f05f2117406681751cda0662623c26b10912b6e58380f315b52f7e5ef8b6e97b308445ec4beb899e3f125efcb7f041a2c1a45bcf3d190917c62f88266911316842fb437986f201541af457d8b4226722b9c57d0ae6313c2b88c508afb314c62c857d18bd221e4438e23116e3022443cbdf17d6082c5ed48838b421b1c43fcd631e8521de042901890db05e40cd486383be344a038c07100f607f600d8ca903f921661f2900e907b0554778460f8ac240ac6c945f790c617dc43b830110ee183c2fb82e7063d20b617383010cc9206e03c8137037a3fea307c82d10ee183c44385fb111217042fb881b1c3a20f468d86ed19ae1c3c80d8858909b128c7cb470f893e3f92307c82d0bee21dc43182e7109a116c40d8e1d107a388444483051e8117de42688630bee06dc43b860f11120bb443682fb079a1bb432f8cd7105a05b47a386c68c1f21dc43185f705da1c3c44385fb10da38dc41e82f9188e21da2fbc85920961c3c4438d5b10fe21dc2958555094621b42fd84c9098e0f641f8843d11060d3418485f70aba3fcc30786bb08d6335c7f3504b911220b424f886d0b8a1c3c4438fe70db633742f18d930aba3be4441470f90da125c38788591f7a3f9a387c87710c60bb4387827910991c3e387831b10ed1c4613482ed06351c3e3878889061221da387c86d05f6171c43b87110e1e20b42168499107a206c18381551a8e068405280ed08a211a44418e1507b621fa824c26f1de9411e24c8df082db17140b64ce788b6339a822c6c7024e0a0c2cc82ae9fd70fc47f5504388ce410633580a503390afe2e282bea07f055c0388c8c9bd337a42fc4f9d8d5a17a2715c0bd018a006a5afc3010405113e1d7842880bb2e9415e8b8080b701740e9805b089d190e1808f9c8673190c0d2409f818e027c0cd412d805a0ce2015c12d005600bc5b3412d96be00b45f24119823204b2279c4f3034933e61838e2a86b7049c70b4341810211a4252833b0c960ff41a0838102660d6c05d8cf89ba7059c6e98162867304b43148338a0370c0480d4ddf88ae377a81ec561204140ee0d581ad03c91116040827d088940e665f86a7097d3e6622d8f98a06f116c375503385d23d127adc08102c533066608cb286a70c2c2f08f5b20660d4c22d849f1846049c25e8c87990e3592819c353087a0554185819d0ea61d540524dc388b614ac6e184b886a70c2c2f090331eb50d461a88352a06740dc1858d590b4240cc4ee503782aa0c2c0ce848f0bf212242418c7f02b212d42318f15089e01641ad84d709d216ac21050358bf209742b58c9ca067055463f8159033a40d48198eeb1ab140d67db87bca067123c052843d0bf20974819801b028a013c0b1503380f2058c01f824f03c93d6e8198155033a120c0ac87c30f8225240738f151c4a296436386e50d223d0c0938f5b13bd40ce0aa819d1c6e119c3e287c7014b05ac0b3804f00660292818cdbd00fe32940f2502f882610340a24e3582aa38d278ac46302723c52816c1551c7540ae34383c6a053030408b502782ea053c17c8198a04b13c419481a69793349c65946cf97921b3a212c4630849408e2a58202a0431a0c66e81b48d9b18ac36d8d650d8e049c366501f88c6129465a468996361a24363501d8bf606325e4d01d1792084c59b501d8432085459346cf97d61b3c5e4501b84de0ba418d501982aa32327ddc68319423eea357c3ef0d5d360608e813e836b36040da466b82aa0682194c64d0cd60ca2777c36b0651345668a81771ddd33a66d58ce91cf137ce6f982aca02f0bdc6765015893212f2809c5fb063d40466cd835d88e2288a075c0eb06b9403e3418ca11fb9403624b84be88570f8c0cbc1970d4a10aa804c4971fcd385e2298e169fd3114c7f4468b87be1a2a511c45d1445373622e8dcc9b730f946dc4e7f881a39fa6dac4551b6939b61ef8e6c9bbb12ac6ee4fcb9f960ed279fcda30bed3cb624b8f2d1f19362666e8f2885bb053c16e442b819a0f8c804833708de11ac21581951b123cfa23cc0cd07c6402425f82f70d4a17e465086830aba11e26fcc3ed1bf1402e1f48c2ea0130f8c25f81970d49401e1878dce963315747f646cf842e2c6220fc41f0d9d16c628185b09f4f386c7d381caa00b16647cf500386660cbc1dd50018b82176a7ffc41308220a3a7fec56d1fd91a662cc8698815707fc055435d87260d7253dc3e714f501ae13a806a9b93372437946cf990a0eea0cbc683194203340cb819508661b3a762c0851ca10fde0428ec486b30fdc1ac4e5188d239440b44ffb993607ba7fcc26d03dd37de1f08a54881f103c6fb4df39be60aa27fbc3ed066d3fd61f383ed10e53fce29585829fe30eec1db839308053fbe06683e30d3d3c660d88f18991f01c46474fed81ca0fcc7f5c39307a919b634485da8c53) (ReplayFast.packedGroup 6 0x1aa434b876e8edb14ac3b687788edf116c197876f0b7a16642d08e770efd1db62928ecf0ed91dde3bb878317a61dfa18ec3050bf636ec16d824506392f4e3d187188f0717745e98dc90f052f4e20a84e709aa16a42d084e309ba37242b78bd29b93105427384d50b52168471447838ac21e0a6ddc5fb09952cfe7c190008feb3b8484787f485930bfc1648cea90ef156c36747f985ce41ea2c1c5250aaa160a3fac32f06660ffc25183b48f4f0b9c753467382f6392a1e0c30715c90cde19b82bb0bba0f0422d867307c2125c25d86a719ae3f9c3a8875505da139c00c84d50e9a06dc74e8f050b5204ec38b4673878212642ee833708b60f8425d86a719ae32fc3fa85c51fce1b1c2d085db0f4e1efc2a782ed15ee02b459f86728feb17741e083e11b7519ce7db87928ba7171c6c343f788b6411a1e0c3c1066e17741fb85d30f4641d440185611b261bbc3788d490c6e1afc7578d5b0bee1fcc3fa45d3865e1cfc6e4871687ef0cdc2ee800b09ce006426a841507ee05042e285a10b521c5c36386db19ba361c3a385fb18fa3d943fc43f7866e168420a84e709aa16a423384af0576138c71485d31ece128c0aa906887831774254876702e61d0c2e2849f10ee1ff4400840508ae168444186c7024e1b6c66b867107821fec339879b07ee3a6243bc74310ee1ff440048778ece1d0c2ee84570b42220c36381270db61b9465086830cfa21dc74c8e910fee34fc03081629fbb168440048779d961c4c1f28fdd0f0221dc3cd508f8186156a6cac49f065e0ccc65f8cd7031236542ed508d999a176a6ddc49908b612ec3538cd7197e0cbc19985c515ee176c05684a51b751ee63dc908b8616351a844c0cd06d61c32843c5a10e7d42162d08802a107177427184dd17aa17ec2b78bd30ac21f1a840c5c520ff16843fd4b6b82aa2daa76cc155139538562928ece98df31bc63481270c9537262ef8ee31b7f049c2cc8c6898df16642104c69893e359431a86e719dd2dae1898e388ff30cbc768873f18de2dac20b8c688fc7126c3fd47b982aa3d9a3c6c20916250cde3c685dd0e6a1fe43f7845b07c20cdc2ee87e30e161cd43fc87ef07c2055422d807f092e12ec3538cd720121ee436a8c8d04f606dc7b281ee866f1ddc6f383369b7302b457b4d558bbe0a9c77147e38fc61cd43fcc75b0ff21e8c2e287e70b42127c22b87fb8bb2335c6aa47e38bba0f943f7875b0fc61cd23fcc5250a563b3c3f047e388b6126425d86a719ae1f8c3dc47f387ca1174295834d1b711f8e19786c71f6e166473b87e68c5b02d431647bb84de0c8a3c7c7c71a061dba3bdcdc907991d866df8a1e8e7709dc76c447f860e351a05bceaf0df9009e2e2849f15ee35942ed8027012a02dc23f853a8bbb17743f146c388c6108a207c4b502f6103a2eec5dd065e1eec3fd84a708b61d8435286a70d52322434b8e150ff210142d086c31fd21cec70e877b029e16f434a878f0a4a0d9476287f29c2b1cec3fec4a51dad1d863b087bb0bd21fea361c7bb0ff6116c09386c28fa7116c36147bb8ec21cec2ee8e1d0ef605c43dd8f2b1a061ff23d1c4a11dad17763e987bb0ec21cec2ee8127027638522eec7d30ec241fc3bd8ce90ff61eec00c84e705260cbc2ef8df30ff20bb42d085dd0f4541fe3b087bb0fa61cec0aa8cdf0ff2115c2d088830d8e049c37286e11d52059c35686910d2e1fec2348def1fd216f41b387f2a0e30bb459f4e7788c641c270ac8830ff1359e6b38b709aa711646a94077818201dc08b4ccf8ca233ea31ec03f05420712304c3ed0c790d3e1a6834f0c11115622a8cce9b7336e469f4acd81ea2b326becd250b4235f266fc13b19e51b0666f8e768913114c70a4267860e016e25a80e1067a38fc71d827704ce12240bc843f089a016c26c851f04060992133c0e1067a38fc13b826104ce05e4360507d84ee06bc0d680e1060e098283dc27f06351b7e2b086dea0f339b46d54d83869a0f742b08d828db3117436c50779f56039a6cac54f1b2941c609d84268bcf33742f346e99ab61ba270dcd0b05e1289e06682fd02ea06d40ca46e98daa41c449a8e1b131638dc70e8a2b142a1ba436385990b42282c37a8a269c3741c470d8a2b20eb17ec839c4a31a6541c66ad88ca9c3734f449a44759cda10d423a88c89b2f0f7c6cb40438086386a837c3010645071e15181c69b2300cc6c84eef804a3bba0aec01300320574786506d824e3d6a835c463096a055471a8f151ece039a834c0170032060420740218042019a812c46319e904be1b58025204900b627b802d082e04ba6b3cd6717593b4e01a8ed2a0cf2e041068b70a0cb0ad45bd4b6d8b762f32582cb6d160a081c5814b6d842608245b64629961208245c0412f8c5204ba831c36101114186830821704222dfa830cb8504122e5a34dc0e70d35417e7d5801a9d631acc21346f5827632ca320c26d046518f624c8173016a3ac20dac6410dea18f431b80cd0ac206d282ecb8f06322e9282dc27f00fe043282cc34d07be0f1a82bc3cd147511ae22d847708d63852430cec510c1024624c80908d871684361505581c203541c480370219414e13e831a9e7f05ec24842d985ae0b62722ce451e7d41463028bb29e6f0bb479b504f824e060a826c5fd1059412e6868d5ca087328450f502b84ee0c8a80cc07902d1)))) (q (q (ReplayFast.packedGroup 6 0x17343c1893e8f1f19b425d47838f062524674848f1282224c84589108f07250424085fb1a66224a0cec48f033913fe2fd8d3289fb13fc27e8cf48eef0c7c191827d05e51dae23187488ec3271c0b243cb88be32d21afc3cb06bd1d6e2318cb48eaf3a3c61c4749893e16fc2408cbf19ae061c69185d88e7301fc13a81ee861b0c346e2471b945a1584519471993fe0bfc4be4717927a0bfc487471583ce0ee2337c5411909191e208840d193113de323866f09ed1c4e1b0808e8e1b1684507470b807240ba381c4371e751bde82186a48daf30a4593821118111a1e3438213042e08245ee46878d0e2c741038b248d0f082c10a8b1485ab0b547664141823e0502342cb0517bd183e0bd8a2081ff09ac07f46078b9a39d203bc3fd00ed017e037805e8447088c65346018a8233ea014c061005108961148ec281530894054422f845e2a9a2f8cd57010d17ae13c8d9c8bbb12947d345ab8bc61a1c82c456f9c0e36aa26ec4990ec1107e0b88fa0881f00c46e841c7838e3ac21edc215042e2c0a1a2c4a506890f1e5cc83c70aea15e45e343c7972e15c45ca4381856e2d0a1bfc5a113650c9e18180e31ca50c761368fc8833f15b47a34197862615b40768e451e8e17ac6f441858ada055418980ed1e8e068c22486d681a30ffc0cf40938126034430940ef828a006c0ab869c816f1274059812b0309021e1e3814f016e03bc1e385dd010e05c42f486a5194223240cb429f8c0a17d20cbc3430e1503be0438735010e1fbc2ee83c7010e063c273801709aa004c3d185a9068603bc3f3870b0b4203345a34087878e02dc043819702e2063c3c74197832e0b9c043829f060204162fe831e810f065c182831d0f4e021c05b81050bd21a9c65f86a5194212641e38171065e139c00c8f69051e35bc1938eeb08c62744213432785662e8218ec0b7020a17a43528ca1010e0f1c0b885dd063a198c381431d8bd21aa434b86a5194212640b8866308b60cbc380815d1b8616f470a870c82bb16642d08e770bed041614f8087078e02dc0b881970bba0414389814f119218ec34b87fd10023f7422b84550b7a1fdc2928ed4820b1f0c18287a6810f065c04390870e36138c39482e7001600640a084e709aa16a415881b70ab63efc39040cf836e326a043c29f032e0cbc005833309c60cc400b80cf020a118430082e7010e3ba47a2827903c6031c1c08e5d1c46129420f4087832e118430082e7053e0cbc005833309c60cc400b8013070a0dfc0438e5d1c4612947a28279018e107a082c3c7031e004c00b80ef0bba0cbc00580891eca100c0828ae117822d148448bbe820b17741f08e90819f065c18e830507b60b9c746819707b60b9c18e8305019e41ec77440cf832e0c7418284b3078e063c197833109ba004c06784611dbe04141c2810b0106074c2f8815c819f17741e380b7053e3b44078874307c217a43548d490d4a116c2548327029e40dc39c86f701a2033c1a6836f06e61a5401280630816181a1edc32f001600641ed431d865e002c00c831d07b73da409f8e70863b065c173829f0bfa065c164c3011d190a7e0cb84e709aa0f6c14f830104ee0b2214fc4e709aa0f6c2d5832f0b52177c14f819705ce1e8c2cc831d194602dc1e381710bba0f641fd840f0e1a1c5422e852b1b8216e2207c747036b033430781b5086623221edc32f1dc60f1c05b8171032e0f6c68188031e561efa1edc5a12106065c1738bb0866f138c26a87f485931ddc2d540b78e2e02dc3b385dd0016006400b80130ffa3c241648ecb0ebe0f6c30681271b7a1d32164c013002e00640058f090b421d9c1e385dd0dfa39e406683e30d4a35844b940b78eb6065c1e385dd09461c5c05b8d5b073203343b540ff816a03fa0cbc337032e0f1c2ee87dd0b8215841648756832f0cdc2ee83c7081e15bc2fd87570fb60f8422d849709761a9c65f8171032e1c1c18487b304ee138c00b84d51e6e1e84101855b20c206220cbc3e108b6125c25d86a719ae1a940cb8fe105ee1c3c3d98f370f4115be19b87ce881f0cdc2b783370eae31f41e3840f024e0cdc2ee87db07c23e62207c337081e1f6c2ee83e1178a1a141fe856e8d0b0f1c0c783370bba005c00980ef0e0e03345a4456f8e921f42207c337065e177c3eb84e709aa16a471843c7878e0cdc2b78730878f0f1c207856f0e850f1e2ee87190ade05ec3428e371c9603246ad8747078e1ce23b5c76b0ebe0f1e2b083c68d0b15bc39a43c7869a35ec378863707ba0f1a2b7c7191a161c6420783370fb615bc3e745b98d0a1bbc6c1456f82aa12d42338f0d09ce137471b85b8881f1c6420783370ade387425a87830fa211a43dc848302aa177476b87d707c2353430647838ade387422d83370bba38d418380c91a8e1d5c241816f093212f435286a70d063ab423b8d948f030a6c14e84288eef0b9c18d4105865e0cc41bf810507091b062d08f088c030cbc0058019027e3da4213456f8ade1ca417383031e821c6a2b7c3370e61103e38c8337081e1f3a249c1551c71103e25a876f081e1cd40aa84631ecd103e249840f0b7e37d43f3449389261dbc2ee85610fe1124e3b7849309c613742b784e709aa16a425b860118e642143608d7a8edf12dc694476d9a02113463b47499eca38ba38cc7190bba1ddc3c083e10eda116c3a484990976) (q (ReplayFast.packedGroup 6 0x14cc5d649f9a02216e223ac4751ad111c6239847093cf16e42b0834d202111c62388d9a8b2b17048468cda82cb119c0aa8164851712d4147828b1ffe165479f49e5822a00c408949e197de30b41098b3a92fb25f45f349d18412304a4e4c36b0a4125f660882071849200e5b887f79702081c5c647f599d627023eecf4d13560bec4e242038142080a3e8cc2d1676082460c46d7958a2afc1048a9a82c31b5c0b087d104122cda3e8cc1502c3085c1058b2282bf0584817815e8f7f003c00181448f7300fc2e547b381ce056a287c1ab1c6a03b4043850f01cd016e02d80e11f6518f60e2863d00e51a1e2aa879b0d0e2e5a3cdc55517091a1e1038b7687b71a1c1ed8b7704262c3a343cb6f17862c1a04fc031081e027a2e5c6870b951e6607680868f2b0bec17f89948f27010c67a45cb8b961e4c10c8bd88f272c5c1078b208f23005400380c68f1705d46b58daa8f1307646894783806a07123a6c05119291d2e17d8d7c8b6f133c6b6453397a20c645cb43cf860a14cc1e785b71b9d140628085328ad715ac2db900689930fc4264472782ce054c7824723824e3cca388c4a31f25162e1f6858a8a7f04ec0b143f59f8a119c009800b010e36c41fa84c48a1f00fc7f543f587ea022a266c2db1c820b82039c07302c501f6139807c857f055c64741c78bfe13220bcc04d02aa422c18581a102f21d343a5892b092e248466f80a5125211a42d08dc3124d05e602681c702f227540aa830b06a606820bcc15519be127c18581a12116013c3c5878913d202942d084691b862792027c15519be0c2c0d0908b02ee05e42e282bf1b62059c0938cd30066013c3c9879100350afe0aa8cdf093e0c2c845848f087a11a42fc855d1ab216844fc8daf09720f9c35386ab19ae1afc80485890e220ee20e3c49f02aa0c2c0d0908b0f2e1e6c4f585c513be337c0528a0108a211a42d089fb0ff50136026898112ee228c3918fb71ab225fc2cc809b88c604ec67f404d831e01344f589230e4605c473c86a5194235bc17b86a91a921a9c65f8d0313da278c24b8d5f024e22ec79b83b9083e211c7ad8ffd02c627944f380610a56354a026c18f19d224ac39189f50f2a1e6417c804d1402230409d856f0b3236ac04d86390506197c0b6409b88c6071a026c49f05f205d42e2814f095a101422b85a111061b1c3fd82bf025604a436d86e5050a328432e8a250d2a1a4481382c10a7e026c026850f083213c426641c7855a0abc17681c68e471c9c39189de8e4f25d449089d505f2275c39388b913ba35f483a89e08e4f25d44ea81750e4e340c4f047278942275c27f88b88e4725d467489d48d0301fc13f903103ca14040f6460f8726352a2e1ce8302c514e62e185390bb517be2e682e48b971a1c5f08c0b041a2ca20a0c14302820aaa2c8ccd70d0217641c5859907760d24158457b8622183a290c01f0a4110ce28081df0a6508b6283822d194903ae24c9039030502e62d38cfc8083010407580b90a3202e402088dd0b4203ac2d685ef061217ec71b8c6705f2229a0cbc5c90b9633c472c40b9817217bc020878301d6237c71b86cd194215ea05cc0410f0603ac0b9819711b21084230859101720ff44084197808203ac3c1845b0e4e1c8c2538173093e123c24585bf090212e429583e70d4a1a9c3548cbf19ae352467785db0b3e166c2a785511b720eec19a836f086610bc1a6867111b60d3c0cb809b206e229a3bbc6351f111d6e0b9849f1f0a1b1a2f6c45f1cc5017602e8b9e8af736ac45345759cda2322296c0031b1d146646f8fb711b9121e65f89d081730fb43dc40418f0603ac2f787f50eee010405c82f9090213fc247908b02e6121c28c8d590b3233d419d899907ce1eca28ccfb71339121e24f846908c626642be87dc817317b4247908b02e633a42df897320ba2eec2be857b0f7d01062f787770bda1fd43c180eb090213fc247908b093e17242e585bf0f82267c3e18041017241745588bbb0af215ec4ef8575176e2ed429685db177213ec29884030db6146479140b9890213fc247908b05f2267a020c5ef090213fc247908b133e03ac17c85ef090213fc24787f50f06127c2e485cb0b9a16fc24384b300820bcc50885551882333c6428c3f0b763112020c44514a2117429587fb0b3238942318cf50eb6010409987c30f8203bc05c89df00fe3e423bbc7f501d617bc24084ff091e422c3bb87d1133d1dde3fa80eb0eee1f4617c8bbc8eef17bc24084ff091e422c3c180eb02e617342df87770fa21ecc4b984630af91fd618485ee8fbb3ec436347d187da33a441a47bf88c61ee624f84bf0e921a9a3d9c5bf133e40344b986a70e9215f23d3ce0d0bed1dae0028d728bdf1734177878301d605cc247876b0bde235c3d184630e9218e46a38dab132d1e8e7878d628ed7235c24085c90f0603ac3b587a31e1e356452447a382e6127c3ad8127030e32fc3538e7914911dae46b84811a6517567d889a481d7173451b8783093e17242e6848f091616fc24087af0f661e8c51f845b0f4e422c4ca90150d4a1a9c3548c8919ae1a5c3878a070ed628f42d08e170832175409383350a9e0ecc1dd83d90186031405e885d0f7228ec2b680eb00360a346e347b99392403a3b5c45b0b9a123c8458995202a1a9c0b8876a8f4f173446a47a38b9a120427f88d48f07) (ReplayFast.packedGroup 6 0x143c1e4889d119e1df439e85f71c5a17ec484477d8792227446787658b8e1d8e1e6873f8dda335c387473d82e6164231bc5610b55143e06c896d120e18dc54b850f13820be41848ba48a1f20043ff82bb0a1e296231bc8010ffe0aec1e686f314b218fc3fa850f82aa11fc18380db02ee04dc2878f048b231714235c49f0e1e34347d043c988d616442518eaf08ce13fc2628d5b07b20fc41ae84ff0bee17141e48a8f152a127c22e852b0ff63d8479b830713860fd60a79078879317dc1e4827906360bdc6a786ef0de21bcc6a486370d7e18fc1838ceb137226fc2b087f287930f2417d8d4f0de618fc675897e8793119c0aa8db102ce0f24008830707e90d764b7896312d212ac29585b9069a0d7477f459181b225b423585910e7a09e448f473d857605e22c8ca97079a1bcc31f8a9719d62704137859088d711ac79384bf81b2241a235c90908d612fc46e4591860e0c6a25fc3071e6d11ae69588b0885b116c25f4327892e17143c740d9864e013c4ad889d085a11ac48d845b097e17dc3b18765092e251c2c884b90976258c1f0846901023d6c4b48f6b026e036464145918d4a1a9c6508cd7204e3f9c06489391252030c82d44bf9bce3fda235c7630eca05541858d470342123c24b8947014a10f423485f912c6157412c83e7185e14ac35386ab19ae1afc7f385891fe624a449c82690a9e0bb47ed442d92b610b444e902d12de0f34378863705763af444e842d0bee0fb471a80c901da25a42358a9a885b246c695896e81b7056407381a0809f1644027842d064e036c36a86090bee1cf45b58499097e2a242c1c5c719c5036e193804f0b2210b40b9849901b617dc39186a50d4e197465f8cd70312061c2e285db0d8e02b4093854f0b32291c4f981b704da160a06dcb6b01b51cf61f383e114fa347454140db8fce1f940aa8499097e2a242e383cd148e1bcc67286ad14fa1c8c2fb80c319c232e404083fd026e04c406d810e8e4712647064591864e013c2c846619b561714702870e8b230fdc4d944bf85f62a22027c42d064e1c8c02784be86fb049c2e1404f82aa0c2c0d0908b090631fc0ac817309320df481685f70b8a17a43538353197e36543ea8d650f4a049c2e1804e86fb055418581a12116123424181730932129c2e285e912e61a9c1a98cbf19ae0bb457b8d650bb62aac05681270a9e16ec0b1859107760df45d544bf864e126439e8f9d0cc21dec39f82ed04de17a425f86a68ef73e7437284991fcd1cfe674898e8e7b0fdc4ce4723864e10b4391902d0bee350c3048a33096e09bc52d85fd1db51c8e6a183f7138517d61f6877a8b073bd4157442d91e610b419344bf99ae32fc2e28582885b171424c842d0bee18241f684bf119e1a9c65f8cd715ee176c056854f0efa2372216c73f0e7a10b424c84b704ee3ff448083e11c3217d425d8e7301c21f5c35480c111f63524086852b1f9d160e6b285d90e4605cc2c182c2885b242421688b10932171c39f873d079a0bec3798ce50d5a23ec3d387d7860e09dc55f47d582e63e823bfc0e113c91df683888be8beb12646f888b08b0707c43bf4327864e160c4a9895b0ec61d9470e8301123617d42fb8e1112de173424b8e7907da1aac4a389290d7e0b9c1438273140624e413585551fb23bcc2928963010a3bc22fac301128e1fe449445c98bfa0c8a2c1c3270b06298c3eb87d50bea29dc184877d0bee27a451e85c9135238d40ac90768b9312644f4845b1fee1a9c65f86a5194228f41848171029e107c81b88c91432032453882ed036e0e4c2b68c8307ae29ac2248dc30bf216642e48e9c8efb1f5c3ea902d04ee26a40a7903713d228f40648dbd00fe41ec7d5905b02620a846f28dac8beb116c2fa8e110bee26a41f68ff71c6a1a9406480ed207a29c22fad02d135237ac2ae85611fda29c206bc15518fe417a055c0bb072e05fc06b80aa8b070c9c3be85831a1626ca2c1c3270efa12dc3f287e7029e27f42f490370b9a0c3c35580c90d7e2c7454180cd0bee291c30286070bea0f842ae89f3140606fc36a85830e7127f67088a888efb1df419349dd87ae021a3bfccbf19ae06242ed80ad1e691df670e8499162a27743be877f13860c144ce82e71d4e17dc73c86a712fe32fc66b89fd140715ac18e8fa30ab2155c6fd49fd958a263a4eec499029e0c044ee82e71d4e19fc2fb85e9206e1a9c06480cd197e280c58e8087083e27f45168fa305122ac24eec301029e126458b85f70bd240dc35380c9019a32fc52d841f14aa283c2b68c8113b92c761c9856d1b46401a58bca5b1ffa37dc4ee8ffb1b792c5670e84b70bc23e1c4ce8ce705ce0bdc2fe866512fd2c1e27685591ef91b2606286c8960b32fc3539014864f0c9c46e4b0381763512416c82d0bc212dc2fe4ac59f4211ec3874abf80ee0352553c3a50479280e25b85fd0cca280a193c8e9064e23ca1e8c2eb03ee3e5a193c89d05ce0f440bd8327201a1a943538cdd0cb2335c71f85f7154e24242e68f971c1e07c473388ce954f0c0c2e085e30e1e361c2ae88cf154e2402193c3ed07c217dc193890087a30b9c44e88b107a224241828f41117d2ac618e8c810ab233c2553c0ed1e610f467108deb08b215742b088fb07a2240254dc5611d5529462cc854f05da41241564a219f4a36aa503cc77089a36324ffc55504d6))) (q (ReplayFast.packedGroup 6 0x36e23381711a42328c1ec8867083e11ac315884d08ee3eec52b409f8516297447089a114963874520820505e605547578867016a036c0bc85ad1ec2220c59d8127013e059206dca4b0f8e05543e284a101b517b670e85ec81b73c5406d45b98e7e2cda2c4c0ad0d150a2e2c4890105150b7617f82dc8b130a2c69e828b0b1223845098eaf10ce119c4268d5b2036295c5298c5f1481162669e8a4a89573624366448b860e414a06dc30701b50dce295845d07d618dc2dc834d0b12352407b837288e31584245834d08e1122e255852b0b720d34511428b8516284414588c5130a1b54183879d0cd50a2e145848b1492267c2f6c8df08fe120c0bb87c120d605e452e874b147d122e145848b133e387446f448b936a342c47a428b8516122c13785ed146628c44ca8795079a35f466e86cd02f128ce4d08a319c6a0c1c0768e930cd517b645388e1093e17042f68179146238222f6c30702b212842f685991aba28c636d8cdd079a23524f3c30719f203b4734448b85163dd478785ff13cd0a2e145901b1a12265a145c1f711ae122c18082e91cc20b6c4538e49051528b62318ed70149286624f8cc8941f16642d0842501292806484830d82f60c32297c205040e08245b8852f161127f62528e7e93f3170438749f38b3204f44f4c4a51af11e6651c8c8d13a9162629585888cd719ac3cc8fc48c4f1554313841e93cf16b41778c64937b31ac6b88c6c8b1315842c486b90d0633746c1440f8a5626f21d4c5cd0751040e081840e939f0a7478f495b82f2256a484c4631211270e81d8ef080e319fc03849c1a0763d3a1a7c32d069d26fe33f8d7e883f127c20f49b992a61e2a1bcc51d06f126ce56a8adb01ee2b324d4c64b054a108207ac0f515b1267635b8d54852f0a5c14c8cb2931f169c7c7497f8f1617fa4b7c1f710020ebc18e496999ba1b324b1c0e111ba4152298c4fd0a61254e09e8344928f127c65f8cd7209e330249cc15519c21a723b0c15519c21d822b2cd050bf1065e0cb8564925309ec67b491b8b32273a3ebc1f70fad242609c8344920f0b6c72182e0920334f452e48fb8722401a421c1330272039a213c48302de210a1e9c3d3010d0cfe19f842691bb06b40d78260917f19442ad40dd810e037244ec89d0555187e0768c7a82a30004305815106aa10d207fc3e501fe1584810861e9163055c034816a913b34e415445b387e216ca400c26d1e95190617581b703ee19023ffc0ed10791fe620083828feb06dc31c80d9997e197c06c47e78ab23ad23f2c43d089a349a3ebcfd51e5d1ef609b90188f170c4c0cf8159010e1eca0cfc313033e03b422681a0833b10f421f819c8ec72d745d3841717611ad66808311089a35da1d4c31102f60b921cec39d075212420cec19d0be50e462b6808719e1036666b80d8850b0a141c84699824e1a62313cd0d08d914ee7e18a6d1f860f7453941b581c61ad2013c2c30422009a06cc16d208a3592035c1b71b7a01fc0358fab02622cac7c840958ec605e406c8095023317fc839409582f203643b1809513661f9c3f283131f8902563b180d908ce05e40b883430bee025454485ff036a3a2c541409582f2036404a8179068617dc0a78a4713e605c424f87e70fca280c36a841f0c56328446481911fca2a0a04ac171068617dc53185c508d6127c6db8dab0f1618e465f865f19ae2bdc6b2816d0bb602cc04a853b0c4e046206cc17901b11e9e7cb876d04b23c023d2cc77087e343a3bec31301a1036606c8a868ec705e4479473f86322ca238dcec7046919ce1808ea68b5709dc1738eec8793055c0b54073826e01ca0bcc3c9094605e41cc8d5b0b5619cc75784671c3a17dc26289c313720fac1f8852b095617044f389be8ce716ac1e48d5b02f2128c1cc88b11a2219cc21f80c91a1e13142fb83f11212170447d8637120116ae1e48d5b02f2128c1cc871b1d5e119c2fb84c507e21cfc4b7896312d21d8c2e080cd0b551cfe2fb873f02e234f422e8a95029e15d238dc71b11391d8e2ae85611df225a238dc3c902f2128c1cc871a8e7f34f4547448b89161234707471b9a7a24220dac3e5036905e61e484a302f21c6c23384ff098a356c53b83d907e229ac25585c114e214ac4f3471b82f223a2345c0c920b50f2606c817914ea29641738301063609cc500435d855a34dc11c41798ec61cfc0bc84a307921df475784671a6617dc26283150b8a356c1ec83f10e360d741768a5b010e119c52787bd14aa14ac7e285610d1626723bec3c90e7e233c17688dc8ec705e42fd84a309fe1cfc1e484c7087a233c17680411bc51cfe0bc84a30e7e3abc23384ff0bee13146ad83d907e21cf41ae473f913a1d8c2e2873f079a2422068c0e101a11d8e44e817302f217ec71685910bed12fe3878f830bad05e61e480d902f228c41768a5882f303644b68765152e036425f820510021ffc1e482bb05e60c240bc89c102aa036c7d58a0082f303644b685c50e1e1b6c32e83090dc61afc37286331942127c2aa84bf02e60aec17c9027083e0b0406485f703e209dc7fe8265152615742878a8d07fa1a840bc450f87ba3fca1e4c3c90a1e128c3be8eaf08ce13fc2fb84c50b8a356c1ec83f106ba1c6c3b18a8f0e1e14ac3c7c6e30d7e3f62310c1830c42040238dc4670dd228cc38d8a2d0a5612ac1a689f88efb) (q (ReplayFast.packedGroup 6 0xc6418a83a91a4205e424e8abf066e343c2f18d5b01aa1d1414a87368753086c25b85fb013e0b9c69081790bf6343c7578d5b08a212741c488ed11fe14ac8404389893a0a542d088ad1c16239214ac4510a561f1210dc29504360e2455f8896852b0e2410d84b7052a027c1778cbb11ad0a5610d85ff052a0e22188c297093e1cd439988e315aa17144c7852b08ba0fac3fd85991dc632cc2cb8335024e35943178d4906de0d2c1a688f10ac616ca14acabf0a7e0c443b68e53049e096412e83a9052a079445e462b893e02543c184570ff614947fc453f957e14fc04a845f0e6626e229fc49f08ae168447185c51ab61fec29588ee87130e2410d89410712086c42f89970712086c25b809f05de127c46b817108ce058c6d9816b024e05240c3862b1942287c46482f71b9e15b4522438984360e2444b821b07122454318894d05d61b542aa853f02c6256c519812710fe11b2318c53f144112ae6d5856f1942168436680948713086c1c488ab102a356c477852b07d612ac36a82eb11c60be46d587f5117912ae20f86311fb10e2629f8163012a049c7a186930d1e18d43708d2d1555086e2fd84ab04362afc25f421b8bf612ac55f821b05da0b9c4048895114222442aa826b0b8e0a640bc82a50a650a6624d8e0908ae2c2c3e2421b85da0b9c2558abf0bf60c6418a88dd11a6207c3a388ed0e8a155413580b5093e17142ed86e30cb6086c3d9829908be128415283890b710a66135855505da05e42d08acf053222dc61082bd1861237617684ab157e17ec18c831511ba117c15289ff0df61be448049ff93fe117c2e086e906e6213446648dd8b82127c17681791c12115c2d086db0dc62bf43e28a1919ba196c2aa85250a5635ec6c9857911ba205c66c881891bb0bb417380b5159e086c14c82a3116e30840f782bd117512ae2fd8adf095612fe25b809f112512ae46e82ed054a0b9c56f85fb06320c5425584be93ff155472a44bf9012223444a88a111220bf42aa826b186112ae65183d90956234c4ff881e8957128422f85c10956202c45280b5097e15541358b290aba0e240638dd10142099256fc8dd0bf612dc29f809f12222c0441182e90bf614fc25b809f1296328c18c831505fe24bc56f855504d60eac6184b019222252c695893e91bb05e42fd84b711ba027c58084b7013e126c22b85a112961f1465e8b0b8a4a3eb436d8cd919ba364c44d4b0182f2058c093868d1295237617682e702f217ec6ad88dd1c7a2bf42d0855508da1b6c66e8b01111a22847948894960316842aa846d0dca18cc24d8b010a561f1445a841f103d2c0640b88ff0c6e22b257ec49b0dd214ac3e288d291bb058c09382ed05ce126c2d088dd1e861a3c370846d19de155450e4af389a2396a56fcb8f161603ec56f4aef8aaa126c59f8fd885eb103417a4ae999ae2aaa56dcabf0686245256cc2591ca50dee1bd8ee29443256c24d8a3314411ad61d4824504861ad256ac9a911dd2b3e1358b9a959b117c3ac89b886f707bc0f2837b0a36327a480c9530f650a9648082a510a91ece0ac87b293cf15744f344ab82e21704255881308d6231a46ec163024e04ec34681788bc70ffc81445d79632178a2c2cd3d10f515862aa85b882b714ac2c240bf8626038456688dd017e056a1f2c56107ca175a566c0e11f992afe2338db0956302544ad4aab89363822535ca6b15552a6e54d8ace9557313c577836b18912a6e574820d15c50f4e58f8b35159e04bc598433386620ccc1e94a95801a380a109cab51586084c54c4a9396022cc420b8b3a951f2fa459a820d18252a365f18c0d041a2cba541d067161129de53b8adc94fb000c00680c6844302841108e0094ef2c240798b408d4701443514a75840a031a538c76302f103f656e8b0901fa2ea2194c4e706660e44194428d9d3a0a32535ca6b18960db45764a6b86ce0da45784a5b94b6315a107cae315e6083c5744a5594aa3142529ca531805296e5f4820f182529665a5820f169d295e5f2820f181d2956608820f17cd294e5eb820f17ed13f625284fc949f16840bc49dd842a315a194c33113b9073627c802f00920da419481cc81a7011c07c80d28457141c1158ed2947b33347044281840a0a022f9c48309020c4c6cc85f2946716844ad4a3195fa2c3420b8b109447119c511884d010d215642a8ee29447119c7e2884d1d2524062ef88558746328a3e3c4d309c2156a3e2c5c120fd1f065c38b9b04122c420c5c49d1e861a4c34786350dc2062c23d8e088f3b049c4698a1d0276220c04a47958a5641fa3c1c5a111e51cfe23388548d3b168453142df827e360416f468b8aaa2eb22f6cb8d1612084c5b842f59fa622fa0e2c20505e500fe3c181c5007e058a145c1530d39027e17a809f12020a2c04f85ed133d010e23186b70086409217ac09f11bd0a2e524809f813e0a2c17a868b0e7e119c2518eaf1ab6213426283d90b821c3c36d879519ba38746d490568b7302d413585b88f2b20d42e0870f0dc61afc25f8fd90ac214ac4db473f8e7e05e424e8d5b11b21d2e2e085a108ae14ac3fd473f9a42117c40885c11ab6213446c837311b51a2e24f85550b2918de825841e85eb0a2c7ba820505ea1e8a06dcbed1672083460b409f8516027c06d8a5c817702ec34e815302ae2c0a06dc8e101b63abc7b0862710cd) (ReplayFast.packedGroup 6 0x25c0bc808518fa0b9c17685a117aa03fc6b88e2f119503fe05a875b0c4e22a2068c097096e027c04b808f02f2021417382ed01fe168406888af120a18dc46640d1810a31f42d080d1054622d2068c0cd01a103fe0bc84a318fa131c7c5843f060e03fc47c890504f6233207fc1790b42068406480d181a214ac5e68d7117a9034647f80ff0dd102ce0b88590812f021463e8899011e202444d852b07be025c2d0849b11260b9c176889511221e3c6774097831a05e2047c09705de023c0428c7d112e2054188851a812f023c2518085098e10f4663408f8946021426488f7011e3dcc0428c7d112e025c55880b311de0dcc47840b390d221d44b485d2812f127c70486e11b6a23ba047c8f7096e225c04f82eb0daa158c40a40898dca188c080405580a2015464a4085810a022444b8089010a235c04b80890bfe023c04288ab0f4a348405940978946022406882eb0daa15542ff85cd011e021425788ab102a05ec13580b5012e205405a826b0aaa127c3c1809508da115c0c586e50dc21b8c09586910d2e36d432d84190b7a0874294821b8ad20692068c0850112205404485ff062202ce47181730b8a128c24f8783012a146c677840508ae11941fd86e50ff61a44292875b083202b419a83b50d5e0e2c47884a908f9025e14b86b508be39fc17a8b28811f02240478085112d023e044808511ae02241a18089011e0bac36a8085102a02d431385550b321e0c42a8ee319460e94587408f8112021425588e2810b3abc04280891282021404485ff05de086c42f8cbb132e356c52184a308ce018465d884d1ab613141ec808f148a14ac22e8171095a127c0668d3f1b2e19d433b8431029605346b0867110b2251c3fd832d012e0e342af80b30f6a3f7a047c997012a115c7878171198a291452181270a563ed46cb40859d5e023c17580890daa15542ff8cbb0436128c04280d112b610944d48599054a2562068c4a30aaa0224507809508da26a437286e10c661a5c64880d0810b1b542aa85a108da1b846da823112b2021449242318daa15542d0846d0dc236d437286331976034404289790c4e2122068c873083e26ba047c08905e217fc068894d0b8a023c48a8d5b159a2564519895b08ba0a62047c089104e086c03084a3011e109409d89a90bbe16644ac833508ba14ac1f58de106e9023e25185c5011228cc4ad840508ae126c55586db0dca1b8451286910716106419a808f07f636d44ac40d181a20554044846704360184251884d1ab613141ec823119be0252118c4570462297c530852b1a7e325c22a42319106049c39f40d18946283c2338089043601844268d5b01a2025409d8167029208c422e852b179e1b8436388691346365c53040d188ce128c6ad884d141e02240688db50463297c25589ae81a318ec3708aab0d8e11ec43489a30cc62982047c3b304620ed2044c5fb063212dc0448d2102f2023c04f894b0b5a115c2e0849b0b421f14555852b0db633746bd8d870af215dc61983f908022582047c08f05da022469081790bf6356c757858e811f02246908179011e115c2e0849b0f8a2aac29586db19ba35ec6c3855d1ab61582047c31501120b9c69081791d5e343c6ad80d1071102262fd8089096e0a8404f894a811317042fd84b70542027c18c83150436356c04782e9068a364404483e4868b356c25184671446213426283d9068a178c41443458bc6253c48b8a2712c10a8e24d8344811f356c2e0892f06ee023c6c882a307cb05e424d84570b423eb43fd43779ab6128c233884d098a0f641f28944854b117429586dc854317ec10d806105da0a94150893d106209ac2aa8d5b12ce117429583eb1fb219e435e896b1b6a213422f817885430a9417682e70bf60c6418a821b00c2356c1bb82a102f2163e46985550b4223fc236840f9b6a1b821bbcd5b0946119c511884d098a0f641bb8555141e11b437286e30c6619f435f840f110a1b64440440f883e103c7ec43778dd2216c3ce8993145e11742958ea90292365a152c315063217ec17382ed054a0ddc2e0821b1ab60a840bc849b112215542ed86db0dc2337434b8d7b1b0e11542ae85619df225821bbc4670946356c511884d098a0f641bb855507ca20ac4a88961123209ac794852b1a5d0dde23384a3098a0f644268596854b0bb418c821b1ab60a9454a82a11a6205e424e8d5b0bf6170471e85a10d1a2aac57e87fb024e1b942aa852b0d22205c20c826b016a16e445b8afe854b128c23384c5109a0c642fd83151446356c17682e70b82127c50783451aba05e436d86e102760a9466e85df1b0e0e945e786e90ac221f21a2c5c108ae2aac3e286db0a5633746c389b71e5229a2044cd5b0946117c1a28cb30bbe0f2c42680891bb20ddc2c7874c8547117c1a2899d1966376c6d242a1811e12bc206845f131e254c04480511ec6369415182a11965178e238894487cb11c46c988290de21afc1f2459788ce1ba423889368ac7170447883e50dbe1ae228dce3d11de238c3c188f30b8a0a6629587e2852b17041b9427b8a562bba10dc27b052a086c56d8896852b09ec10d85fb1a4205e475788a10b820a6213dc2950436158c19e8abf05de0bc447185c5117a09ec0db862b03de079422f84a11f2a146c2984563852a086c75783a88a7f0d0c4bc43a9868622aa14ac21b0bf6))))) (q (q (q (ReplayFast.packedGroup 6 0xdfa1fcc2f1014a1b541be82eb11c633a4455437d810a029417886d505d626d4532895d062215bc2cc85a101362a1a178c511014a081417883f906fa0214785844d0b1e337c4ad458f8b1e1f4a28dc08512b914461be80a5112d0fe6052808506fa25721bfc59901360dfa1bec0a5040a0bc41be8cbb0a36116c04280a50c0a0df410282f1093e0a5c187808707f21dd44d88555032e0f8425d86a719ae11b4193837e87f30214052820505e23c2c21e83f90a36116c1be90150d4e32fc66b8d5f024e1f942aa846d0b3233fc28843f98a36029410282f106fa02141fc8f0b1cf21a9c65f8d5f0b1f049c611451b810a0294302837d136a05c41d48085014a0814178837d0fde1fac3028f0b0c0e10f422680850fde1fac14380ab138e0c9c54384570b42372c662432782760c9a1d4c085136a155443c80b50c4e2f4458983b1141d0df618880a5040a0bc4042860506fa34a41d4437d940e0df41fcc34510710df62f486a7197e107c40a4311814a05be04288f4814b0c44052816f05da021449d82e7126217141bdc15b12e505be1bd82ed05ce021428d849f05da0b9c2f483f90d4e1e843cf8987197e0c2c845815518fe05640b783b906fa061a1fccd591f6e0fe4507451b8f52286c3d589910a1e0c2c0aa8c7f02b2170c1dc415b8b3216840ad437b85da0dec2c783770a35163e17682e7010a286c287851b9b7a0ee2287c1270276220c0bc437b82e20bb4173850f06ee17a41bd86a5194233a4429814f1ade232417b8a170ada308c2fc450f85da0b9c0428a1b0903146c2b7437b890216fc507897286ef049c09d8d5f028e05e21a2c49f06ed0296052831105ce02141a289550aaa0dec412850f02f23c1c491450f892e168423686e50d5a1a4425c8f4320da253a1bdc55505ce02144aa845b092e0fb425d86a719ae11b42d0850f02f10d1618880a50b8a0dec25683448abf049c09d8cd302f10d162e280850aaa0d146de892a86f7171425680a5010a20bc18885c5014a02142aa834506f625b4231892b1e06259429583eb1fb21af434b8dcc86f7021424d8e090dc236d44b28f0312550d16093813b083605e20adc09b02f102962af831105ce0214052807302b60dec2c7830b02aa068476c8cdf01c605e4043853b01aa0d14306458f810a0b9c2af80a5062201cc0ad837b093e15542c781791e0e25da2c7c5a108da370c37289a50d223e6c7ad437b93561f6c3ec8e72868b049c0d88fae82b70c440528b6b0b1e02962af849f06220b9c1a2815b06f60c2c84581550342120c0b78a0f0ac21c1c38280a508d216466e1886a8ac3127c3168e7886f70dec41b415b85ce02144d5886f0fb61f64185908b02aa06842aa826b0906123c0528a0f087a11a423685f914da1b8c2ae815a868b1dec04283110abe127c1a281790276337c0aa883f1fce1b8c35f89811e0626ec29583eb1fb10d1618480850622157c2e2849f08ae16844418127184638243fd86e10d2e15840aa8c7f033e05640b38d07010e11a418c83450b8627ea2b0c98108aa3c0c4dd455f831e0c4417380850abe19842c885e90d4e32fc2b08d5e8b230c4417380850aaa16440bc8f0713d5164604285a108da1b944f586911f3636f22c7c563062115e67a181788ac70b9c042856302f23c1c0264563910615860938dbd0099157e188855f0bd21a9c66b85550a3611b22afc31105ce0214330886f0c4e146e50785a107f312940bc431185da0c441fc889080ef09fc03b450f85ce02144aa826b1de626a44a744ad892e0e6223ecb8906322dfa23ac31917a90fe618882e7010a227c152889486f739e435586bf0d4e335c2aa83ed08da16ec7eb431186220dec176808511a21c8438f82e7118e0fe44528e7308633edc6ac89f302f10fe6176808511a20b9c67488c687eb3edc0bc437b86220bb417383f506320fe4218845b093e11d4396873106f622a223ad0090dca1ab425d83d907c211d483e877f0f1511d67fe88ae8863021445987410e860dee73980c106f50fe61fa831107f239e435386ab197e335c35f8d5f024e0c54173855520121c3c23685bf0b3216847fe817911ce26a467f88e5087a369c28743f982e20fd418c8315093e0c44173808511d617142aa8fe70db61b8c650865d0d7e0be481382c1019207c4132855d0ada240c28788fd11820ff435043f58e760c421f2c17105f233b21ccc555071319b473c437b84ee0c2483e805b0f150d167af8796867f118419f4327894a3ea2188c311093e0bb4173808511a2231c407871d094e0fb42f4845b02e617147db8d59064e1a9435386a902f2167c2cd854f0aa232fc6a489a9094a2bdc46580ad015e14ac7f8833506de10bc1a7867086230b9c0428311093e0d141bbc7230d4e32fc66b8ac4868b0214173873d11d50c4640e8813054b3ef480442a3862615b40768e44854336ac5304299922e36ac4a74297861e39aa0cec3130be60674263427b8b8a05cc33840f581ea2b4a118cf4906f503fe2cc87fa811f0d3422e84ad029e11d2042c4a3010a34cc0428e2d011d034629589bc812f34f4515408f811e128c04284c8811f03444088085031a034404782e71026171404b849f010a31f440b845d0f2a05e2068c085031a023c0428c7d1c7a034471b80ff0316236c45388d907ea23520c5c4a3073103fe04780d11c6e) (q (ReplayFast.packedGroup 6 0xa9419181b708b6356414284318b320d1e09382b0864720341a8907d08621e2a152c35106160294191843f0df61be4407845b0aaa3e3415286a70712204c65f8cd71a5a15ac0bd857b08da049c1a382890b3210d4276451b8eda2b647cb42a5854a203a1a8c4b706a109ee24f827a8713125c1c44511814a3a72284c0a51e09071605281c489e3029404f44a9814a3d5a23bc0a5100111ae05286c8887f029483d4435814a3c5a213c0a50cc90ab605282ac8563029415842ab814a0aaa154c0a505510bce05282f285df02941774423814a1c2a203c0a51e310fe60528b2c879702944e140ef81de04fa049c0cd0125016e183805a81af056406b40cf814a033a1e1c0a50a110ea6052889c82bf00cc0af4399814a18f21c6c0a51be50dfe052881a86fb0294763437b814a326a175c2eb12dd0dde0428b8c86e312841e5435d9f1e388a1a8c0a50641039e076808701cd070605281c1056200e411943478ba224ca196c33313ca0352191c267101907c61a288c682db1704052817303e205b2160c27d04fe099a0f8ccbd20020b0414185990a9e07c41ae43218bfa2eca188c5fd06410bf682e82b716f50bb61f084530a560d341b784171b850b9e22c8d188543055482041938b4223a20b7c84f0ac224b2059c3190d0902960c980a5010a05bc0598a7905ce2a2a059c0a5010a064c0b78a8b054217140528085032605bc1768a3512e21c3c28786e10d2e0bf40c780b30ac6222a17ec805100e271418387b305e2058c03d8a9708aa2a42157cdab13890a860b78085014a064c485416f810a02941508603055e064c0b782fd0646146c04289f90db60ea466e8d7b1b2615747f68a8485fb064c15082af1a5602144da416f832605bc150c2ed05ce0abc2e08193014a02142fe82a105fa255450d89ab13f21b6c3728cdd0c66179420f82f7205621ba17ec2ed010a0bf448e893b0aaa3ca43768cd702b611b217ec2ed010a1d944c882fd02b62862150c2ed05ce0abc2e08193010a0a844aa8a1b135627e40b8846b0db621bc66e8d7b1b2615747f68a72855f0c440c982af065a0c8c1028e1a865b0abc188819302aa021417d8cdf12ba35f45434323810a1b541758a64855f0c440c9808505ce0bb41788179055e126c2e08a3d07990abe15789548623064c0b782e7032602141508955010a0b9c17682af943627e436d8cdd0b82361c6bd89e714e50a861768193010a234404281930eca227a14fc69d1b86297a142cc871f19064e0c98285053e029417382a105da38442e084971226261c454823713f2157c7ad85d485430bb41738957135a28741a288ed10e20ddc6de89ec853f0a140c980a50542116c2e08497055e0bac14f42af934638844a642a192be299c22d82eb11ee405436a86a70aaa335c23685a105410a160c980a5092e0abc33382ed0b8a125c1cc8ce91325064e052828503260bb41738497062217041cc85c1092e231c0aa855f19be059c0bc84690e962852188c49712ae2874476834502aa21c466f89cb02f229bc2d08dc283270a1405284970622170414f80a5050a0c442e082eb11c6026e22d81930b32026c34e431191ee0ae66858a66853f0e6436a4285814a02142fe82af05da0a1414f83cd0dda335c80483b8853f171413382b9053e0d1442742f182aa337a15cc37b11a50a161398284855f0294713895f11ee116c2e281931f6e0a8602784a5141d0a7e80486db19ba0f344964285860e0c8a11bc345106d068e2aa846d19a2013a0cbc4531d71064e24b8cc282a3120c21f896282570cb4203827a814b064c0528197010a0bc436a83d114ca25740d18a870b421ddc0528197010a068c54382f10daa257422b83d114ca05cc2d08cc5025204ac1898311092621e40c28a85093e1fa43f68189015e115c2d084050952171470487fb0db61b943708691083213c41428150834702940cb808506260c442498879030a2a140aa82f10daa0f4453285c512ba127c09d8463010a12943258cff084629fc2cc833508ba0f7c1a685d902d21b94030867d06e1054632e8671071a054432a81f305860b0415c83510869065e1508185010e0c4c0aa849708b6029417886d507a23e3435286a70d521a0c6448cd70d2e068c530819714c61a747a18e0908da049c23b85bd13c63f8c2b883c314bd065e05287cb010a026c2d38605032d068e22d8f8d0d4e335c352865d0542125c05282f10daa17146778e09071216642a781a30136256a0d1c49719ae33bc2cc85c5197e0c4c0aa80a5010a05cc6b28af7009e049c05684631cee1d242138f6f03460a7c15781ab035e08da14fc24f053d0abe0c2808702aa0c4c77a8dc71b8a07041a3823703f639ea150c0a505e21b5417588e31cf21a9c66b85c515562ac444b84971cf21a9c66b8cef0b3232fc0b98187024e0a844f4878a854306c40d582ae83270fe41be82f1014a1b54175819313460dfc6ac419386fa39e43538cbf0d4a32841fc849703260bc405286d505d60214674894d02e2061c6b7812705ee0a842df8f6f0fca0132150c2f1014a1b54175837d07f233a44a681711cf21a9c65f8497030e049c4b98599139a1a720c9c2f1014a1b54175808506fa39e43528ca107f214444d18869129a053c0b890370326232406482f7054215b43028e448a2339e43538cd70d4a328424b8cef1b56) (ReplayFast.packedGroup 6 0x1140bc807b093215f46e18999010211144c2855508da043c372407b808a229a038c2b9014a026c0bc8453080a126425382ed032e0a1c03d8b1b0d4a1a9c644829f060201f42e6814f0dd61a54064834b063e01c4139837f00be26fa038c14f16361a942028453094e1a541a58070863f1354194407196361aa434b84531ef21c042048455034616f419a884b0772149423480710709070e0e183910fad038e052871a80fb12dc826884e80f705e404d82b905da065c14380a5008a126437f8841060a17342d08dc3107633546448f431fd2049c19a856b057e26fc03d8e5101c60dec0ec807c832f065c0b88ced05ee2034186c0a51e810bb615c809b02f2114c7108045105a20ca0cac17103290b0602288a2832b36f421f812705ee37542c48194857316ac04d429f836206ac1d44197808a202a04dc17907ea026c46a819302e216b442e819719da111417b82f31d4d065e51c85a10fa614ac0938bcb1b7a14d20c9c0451329026e0bc83f50326065c58d86a90d2e114c24c809b0b421f4c2048127066a211c2c8825d8b7a066e2928ec4813705e40b880a50135065e022883700e601143b98771093212dc2d08dc3134a02047ad8469207e272c09381310036112c3068ddf06b2149412e4193830e0fd4409817102f2405c05281930346414c463418787ea05ee02288a8821f1a441ad816281c714041bd40d187fa14d204dcced05ee3a9a03bc46309821ef474040458136011202cc137069d01160228077030a01dc068805900ba0114071886907da12dc177860502f628dc09d810e82f7100c62a40d180b2017402280e310d2298c1f68077096e1834093810f030a0342087c1551fc6278a068c69d0c0a297c20180d081c72dac03b404580ba011402c809b14cd011604d805900ba1f2c2f080448137342c03b404580ba026c525804500ba026c02c818714cd011602e809b01c639e435886250fe20164533807702aa2a2420487d314960cd4093828713ee3f8c54083e9107a0c34064837f00f206f41348d1f0089026e087809b00ee20f43ff8087108603240bd805d096a39e43528683030e29140cb864b1485065e2068ead0716129480f85cf0921061e03b87ff010e05541438a008137017402c80771ee6026c51b410f82ee013a071c07701c6342c02c805d00ee1f3c49c886881c7017402c80770572016402e807701c6342c08741778b820b02087c86914c6124c65c82f7024e332a071c0771a16017402c8499053d022e045816280b301646378fb701290246177905080b3116c02e849900b23fd425d86a7197e038c093809081c701dc071809502aa33ca071c05901c612640c3805d08b63fd425d841502ee1aa46a4817300ee043c17681851489038e02e8187148501660c38077032e01fc02c809508c636c202cc077030e017422d8499082a016425d86a519ba0f345b58a4a80b3017403b83d914f60f9c071839307aa06d43f087df087601620cbc05d13ad061e052805d085d05de24c81971a32292a0a3c1b103560aaa087c499030e051c027405982aa338428e8059033605dc4e387611cfa1efc1af810e84bb0f641c3853a80bb017403b8e1d02aa09743d78cdf06e9097602e807702aa10c418581a12116120c70e825d1cf21aa434b8a2d0f3211540bc425d80ee0554218830b0342422c0bb848f1c3a337c0bc838d054210f42fc825d014a0c6c13482fd063d0e3627382930fa6049c1c6405d80ee0554218830b03420d4c2188077014a0c2c18d8269063e05540d0908b02ee123c70e824300ba0a4c2da85f904ba0bf2266c137001f337c0b1808b001e142475f84d305260e32244c3070f650ad65d182b516f910d6001800f01dd022e0b384690116001c01a8508886301dc25b85fd1a2e387417983070f750dd60d884d7035613a42d482aa865b136c2db851084f740b403bc27b00ee235a0a8c43d0b6a32d2070c2e91e3501de13d8151008203840bd8e0f00ee20441a288c482a309ec0a888e0858317a457486a682a3170413d807710220384181817b0e460d1435288c519ba0ba40fb8d87099a187c46d40e180ee09ec46a881101c205e40a880410616356473c845b0b321a9c35486ab050a32fc6a486bf024e2bdc67f84a518de10f421488d90bf20cd41f4855d156614ac07d837482a301dc13d881111aa238424c85f481c309ec7db88d480ef09ec46b827b01c21c943948e73093201dc0bc82c102a101de2d08dc3117201dc46c40e181c209ec46b40e1867a09ec13b88e104f6126483e830701c20cb41ec872911aa054417d85c7091205e213dc27b014a10be25b905087a302945d9434f837a0ac20a8c3071c76054471f43238b8a17943768cbf0cbe335c0b642a583a209542b2427b854a0fb480686a719ae32fc13d834f030706dc24c8183015a41c42a785db08da10c46964183893206240c1847b024e0c8c4b9434f84f60d441a783d111750d3e15283ed201a1a9c66b8cbf0d4a197413d849902e62bdc6b286c70b8a176c056812714a109ee1a882a504f60c2c052851b03e109ee15287230d5235243538cd7197e1a941f680f1093218242e28af70d8e176c05680af0a9e154c2a884b7094e1c7422d8fb70b36233c63784a511963fc4295833506de10bc1a7827a8647166415842a586a20c2c15283d10646204c21f88ba8647))) (q (ReplayFast.packedGroup 6 0x14d41e784cf012d032e09d84070602190c0708f7f04de0a242128ed70bfa3b242b587e68127024c013830120360c340b883b90ac2203204dc67f03f9025e1e78cad067d024e0528673004d020604380e5063d01f614d8eb080f736f403f80c9116204cc49440278126020403d807d004e01040b887230d4a32840a78d6f206e232417b80c914760e4c2b683d7089217e2049c08100f601f469e8a40810301ec216802680f701f4022899500f6026c000407b80f601f60138001094a126403e8463084a04ec2cc864b012e02040b88561012617a43528ca102e2011425b8d6f009a0bdc13c80b68127370c50a4081808a26942f4852b1c9e1aa203ec02700fa05ec05288bb07da07c422d814f04f23b9426e407d86a201f418480a51cbd01f6013807d008a17a435388a3197e335c0c1402788b604a480a86a90196009c000808110ba056c09d864b179e21aa040c001082a04ac040845b202a1aa46a486a719ae32fc35287ad0f0a1ec451c8a41029e024c7fe8a3a8257116c80a86a5194200044848463014a0c9c09d81950e4e3ed40e48a1f04fa0bdc05b41298196009c0228837008a00043b88341134a118c24c84b90a561aa434b8dcd02762652065c001004e026e231809788b6026a040c4211eda0d02013c097004e0204409872b0e5e17a43548d490d4e335c65f86a50002105445d827f029e40dc0648ffd11ce024c472864b07fa020c09383630221024e1f0903708b612642958dc3069a38cc6a9859f06de11cc205812d004a1c3c0498eb2812f0114454802787ee0114453845b1ab20a142cc8127004e0a0c156402782e612642f486a7197e062466b86a50cba171401383888103011406585e90d4a337404b845b0101025e4d68097106d032e22d9047008a0d4445340b7814a0c6a04dcf2d12360a1204bc5c11b0e175c4d340819c4223b203ec0451152182445240719cde284a000c00100fa020404b809b0b9a05e4229849900e212f43538cbf083e05c418086a90d2e02dc2b68dcf0b6a032c17481f7120d032e22a8fc7141502de22984bd0b9a0c0435486970d4a328405782e903ee241c2da84790fa61684204845513b6049c19a85bd03362932057c6631419026e0bc8453093201c4000807d097a1a9c65f8097083e0c0425b85fd1bda0384509409780020c040bc8453093201c403e84bd0d561afc3548d490d2e1a943418081008a0d144c282e903ee0b6c04b89a10b9a383c2be817d0fa6102477e8127066a373c2ae856d133625d43f9825d1331025e0bc8453093212f435486970d4e335c3528cdd00fa01142be8a0880fb01f4038817902e2114c24c84bd0d4e32fc05b86a90d2e1a946508405094e053c37588c90196168420484550b7a1a542938529065637f203ec097000215ac05283050cfe02040388179013601f47d181f704de0a243e9812701c60f0c0e1409b80e20d140bc8453093212f43548697014a0c1433f8045013611544bd8779140501f62298499097a1aa434b807d0fa616842048127066a097204dc4551315025e0008081013604ac24c804502f2114c03880f1097a1a9c644829f197e107c04b814f0dd6032464180c906020a1c0438f1103ee190c137846b04c20a2413280af0a3e1f9a04bc001013601c40bc8453093212f43538cbf083e322414f812b02e233b40a786eb0d4a3284464817701920c0404b81f70c8609bc130828904ca147c2b3818700260ccc09481d2830f0294583409780e205e42298499097a1a9c65f841f0d521a5c22a809682ef0324180807101e201140438f1103ee190c137826504c20a2428f87e7063a1c62095c49902f2114c737809a82530c741d58640813700040388045096e0c0404d8345132617f407040af814a08d411c829b017a0afc00d409b82ee05e203ec34507710006000817908a6126425e86a90d2e020403e87d30b42102409385bd1b860cd44ea85251d8a28e203ec09b000205e42298499097a1a9c66b8045032615f4363400180fa0204022817900e2114c24c84bd0d521a5c3538cbf083e00040578cd7096e060c02640af88a612dc3e985a10812049c19a84550b7a01340cd8a148003114c24c84bd0d4e32fc20f8171016e335c35286830cba328420284a70d120a142e2812b144a2bdc2cc85a30b3a049c0948539015e0ab414182c3035207cc32a86570002182c1ab814d06aa3fba04dc3e502f101f60bc8453093201c425e86a90d2e1a9c65f8081008a01f41fa89870fa6049c22a897707862692040c17900e2020458d809b030e1a9c65f841f118a0ba42d68f80830f05e40388b1b0d4e32fc20f901b02f205c467682f7021f0c341dc409b896e026c28c88d4813702040bc80711636026c0b88ced05ee3cda04dc6a7197e107c7db88c68103061c02288a700e2029404084b71e8a09e41604081808a0d14452407d81e2011424c87d5046d01c60bc807100fa2224040881108a6101425384091cf21f4c19a86a50d52049c34b814f0d2a16f4422852506ca2182040c045106901f60bc807d16361a9c65f8d5f013605e4038812702c60204087409b82f201f458d86a90d2e05c4038809b08a6126439287291cde053c67685a111c21bac22a82f71172068c2de85cd0192236413b8083118a14944c48e0f03de073c4e9410f8b5a049c6de85a10a6a27645e5407d80e2) (q (ReplayFast.packedGroup 6 0x1a946f78891121204aa094c12b01b3036436a8d21101e348406c901d10b6328c1ec86e908be11c4426885681b3056409480d908be128436a84ff13261ba42e08373109a26320acc1290942056427f86d482b304a425081551e2a3b5c25b86d502b2337c04f41598e9e1222094c6e901b204a436a8e37114904a6094812d88be2132094c8d3052a233206cc45f01b21ba4094893d0b820dcc426893682531ba422e845f02e2053c69e8575109a28ba06cc6d5094213fc06c88910956231a06cc4a10daa17ec27f83051e4a132c257845f01e217344fe84a1096202142da867f0b9a03c414b839106ba169c7528151048a096409480d8825705e436a4121953a2af207ac78d1711038e35b879281bb02cc54140bf894a3f4a03dc55504d63bca03acb7917a20864589406b82f200040288453092e12f435586bf08121f4c19a8127125e208c2aa826b1de624842c5819b1285014605f806b00ea0214028807b04f60ba4052849701c624fc2e082fb19ca250c76c889280f701ec05fc07500d6029404284f1129101d606e805104fa048483e878b010202fc03a80f4824301ac052808511be01ee03582e9004e0294042807a81eb01ac052808513be01ac17480a5046d01ee3aa807a81bb0144222806b014a010413e80c30612037403f905b1b6640d206ec051205a01ac17480850099033e252902480d70144245806a816f039406e406b80d601440908d2102f209f418d80f5016e04ac0ba82f7025a033c0938883199623b2096c8c31afa22ea095c1830243014405b85fd01ea01ac1648159009901ae0ba805104fa048418d80f51a420dd40bc80b7066e04ac03580cf024e04b2095c12b00a1060e757805082eb014413e8eec82573abc4474121816e03d402885fd1db903de6e1894e81eb014413e832501ea17ec25b80511a4205e413e831b05ee027c22b894b035214ac4908da1128501ee0288027122224fc3a98497029e05d417c8893088a250c25c8dc30d4a16846508179009a0664231807a81eb02dc2fe40e39296011452e405d9216017445040d995d603d407b80fb15f502de137891e80a3036480d812b016e06dc071818508be103425782790306263c0908ca31ab608c42f58f6300a235d2090c40d036e0aa4284864b02423d8c2f5418588be0214130412d914204b466540e381b2406c071812a825b223417c889481c704b405b81b7065a021413c831b019e3a6c6ad8d75193a3d2412881c10281033e0db80e3019e3d72096c375016e06dc04284671f561c9c0748131109a021c00d8e2b03f211da095c0d9016e09e4042832501b217ec25f80d908ce17ec25b84a31ab6213426283d9013e252c2f1894281d301bc1e440d9825a03a406c80b70bfa0f0206cc12b030a009c05b80e9036e09e409687dd032e03640f88639055d056601381b70bfa2b9417b819701b218e437683cd055d04b60fb80e9825603a40ca812d01d304ac0ac88df008202dc07481850256056424f81b908c6267c0b88a3f0ade36ac2cc8639090e33fa0dcc99f147e38942b74185816e09e48194159816e09e48198026825705640958307016e09e42e4415983ee02dc0958041112603a618382791c6a05540c2815901d232340438f5f0d360a8403c81b9087a322c0f2412b8256406c05b82790bfa097476d88091222074c4a4412b8256097605b901b050606dc12e891d12aa36ac31c863b19121a5c1428509024e04ec2bc428582a604c42548fe30b3232444b2425d836e125c73c86a519420a14284812702760972142c153026212a47f185991b860a62141d01b1292208c1f68911201a1a946508dab127d098609d872684bb1f4c0bc41d383a617046fc846f05b9074e216895682db0214809412b83ee224a05bc0b7025602141378325063617ec13082f71186127c69286ed0de632fc32f8cd70c7e33ac4518303117605b445c412b84de09740e9892b03fa07cc137892b03fa0c0c09541d383a6098605b888e84bb09bc819804d06160c6c05289df046f009c49041fd89e20c6a0fbc3091e6d07ce183804c83a7406c01340b7816e021413783250bf60c6c17b84b703a6406c1838977121a260c24f81f2816f406c026826f03ee009c4f5849f04de02dc17b830b03e6281205bc0b713bd07de4908307016d074e0e9826f2036063c026808506360c2480d84ab1a7a27b20e9c26f2036063c026808506360c244968923079a248437781d30d2e05e422a8d5b124d07ce191809e83e3127c19141d388c604ec0c1864b1ba5070e2e68ca905c106a62d08fc11a49068e2fd8e2c832f26ac69e8a78832b009c04f41938002027a0c3c045013d060e22f895282f712dc04f417786a624fa0b9c3a3154d05be55c8a9f082e2aea096c2e9060209bc188412b940a260469e892a825300cc16f40e193be000449040cb8126000401384b70196038404bc5cd096604ec20384630b5627f404b827300fa16942d38c2311f5025e2b585ab0b9a0c1409d8407050e118c05280970252130469a844d02ae373c2b680871cba0f2c1fc89bf0906163429841298b9a01e403787fd137d025e2b583050276101c23180a5012e01f42d285a7072223ec22681691d7e014c1318715040221da070c4b7004e032c0b883010b5617f42138d3d02de0ee203ec2b100fa0ab2065c093004e000425b80ca812f) (ReplayFast.packedGroup 6 0x1c0c7e980570bfa373c077c255012f079c052808501c1015e2218447195d00360528e13075e0eac063805100ae321467d855b09de003404b8b9116de2e4c0908b94812f0144038809701de081c5c18207020604845b14103805e04840d284f7183d03be5b9858116e9025e04b8bf50b022fca04bc207183a160460d400d814a0564042800d008217f2006c00b00a20bcc2118039014a384c1d880c7010205b40064057814a01443e38e650016150c1d8815900a21f1c06380a51c26015c179808102da025c01c8423001b3a14657800d1951025e05283af026e05e404b8caf058e0c5482e82b31715025e5638ac91541015e02882f3014a384c1d78159062a031c028807102c205b402b840d154a108c0bc820702dd015e0058543076215041d783ab00a202940408097014605f402b803901de3a1202bc00b014a0144038808104d60994131810300ae058c581881082db0144551807082c301443e380a51cc9056602880c720de0bca07ac0f51739048627c802f06ce15a427940c780a21f1c05280c70b620c645ea8a4f018f01443e380a5094a031c0908f39026e156c35b854702b1048606384a5081a0c640288071045a05840908439083a333c18c8b6d08e904867e982f50ab6151c0904161845a031c0548159863209a4028807116262de4106847c826f12947328428818f02941d784a500a21f1c7328429019e00e43b58277018d043e431878904c503de11481d51581022e028868700e1021e02882f28103005c3db407b84da01c203ac1af03563d4470f8070809f08d44438070802f005c027831900a201c40d781ab0d0e139426b806980a2156a027c1ad03620ad200bc05100e213940d781ab09ae156c6b34013801606bc6ff400f802201a40b1800d8016003421a4003800605540078c8d1241000e005800309120bc40bc84070d32051a007c00b001e05e417880170ea61222007c00f1c3a1254009804f0b4203da027c00b0b8e0bec67285830eba0fb41f0882912c206d421d8d14802f003c70e8003121205e424a8013927e0b9c4a1400f8026003c4a580038006055470e8fab026e01cc045400f82aa3874028804f1f5604dc039800e8027002c00b8013009f055470e830b02ee068200bc00b05e2005c18583750f65005e00580138ed21222005c0130ffa1cd40288013010e0cbc00584e3002e1354252804f00ea031a027c01309c6135402740758ab6183a027c4a5021d0066028807102560c6403a401380260564009808709c6135425185f107e2156c02881c6802701ec00980810b42013a009c00b0032005c00986c080f701ec30284e709aa16a45ea40818fde01ee0b0876700a201c42aa807b00a2138c26a855b09d605b404085fc80f7014427184d50ab60584038800b002e031c24b8087065e0edc1f786fd00f61d7a0b6c4e709aa16a46388eeb014a318a0b0c00102c202943e1416180a201c40008fdd09ce13542d484e30ab63efa0acc08709ce13ac19884d5072216ca0a4c27100e104ae02883db00e1043e2ad900281b3058411c807081af15545d68b810a5e2e32065c48d09060fec1da40af84763a1c0384097872a19441d9407181ae025c038809f012e02bc06c86d50bf616b43868bd4815f025c5088071812e035c022898501ae025c24c845b202a1b5403883b9004e053c81b80c90d4a32843538cbf02e2062405688c520b6214458e80ae812f043c065809711a104a6183830c8197025c06b8045114a032c36a4097821e025c06b86d50576009c1dc81290256115c24e85c50a1e168455587fb0dca14943488419066a3b142958a288253035c36a82bb004e0bc42408990812f035c08781290256052404b83b882931b540138a1a812f1b540878097209a1b52094c0d70daa043c20a800114361b5420a80011c3a264469e8a3507721b54182830c821f035c0948415021e05241ba83d108ce04a43748457080a1b542fd8159143a115470e86cb132621340a78e33145d056623381290dd2168422b8d3d0a5606a42de82f70d96337442680871f8a364c4c6414982521ba422a815902521ba422b84050daa1b2c66e8d1b1af6231c452855d1a223be40a48e331199056636a88c70316234a087c1290dd2168420786c681af22440ac80d7021e350438b415b810a3a9a087c6d5021e24c406b85ab125d043e087890f05f2056636a80d702b224ec37481290a5611740d481a3127905661dc86d501ae09fc0ad84b70bfa0564497415b8daa0c241dc86d501ae10fc4974159814a0c92087cb6b01ad03b624b8f2081af0564076893d01ae043c151890e821f03b449e815901ae043c14b8930821f2084087842d127503b6087893b01da384448740ed82b2043c49d80d7104203b47808931079a0bec37986ad177a402c12f893482b3056449a810f01ae3f1c2fe4159821e24ec44886d5092e24bc0ad8dc2821f035c087893d0b8204a437484550d963be466e8d9e821f035c36a85fb0946132206bc6d501ae24dc410810f1c6e24f414a86e8821f035c49b810f061205b2087c6e9069a243c49e812908ba10146ee40d7926e208449d86d501ae243c21582f7021e24ba06bc93b0daa1d443a7830702b224f43c58003112211fc0aa8e1d09063c5403580d709990566410893712761b543a8874f091205644988e1d112105661f182fb0bce)))) (q (q (ReplayFast.packedGroup 6 0x6a000c001010a02945248001014a021446f8085014a000400181c510c900060528001032602940008017014a00040c98001014a25040528001010e02142f486a7197e357c09381fd1e1616d42c7901f148d005e7088a4a8003029400081c51046000c4494001840603ac0b884990002053c0438017003239e481b86a7019232fc6af8189024e02b4095401980a2021c10180eb002e12cc2e6800102a2001c2528051014a021400c819b01c611847f8415182e2126405681cb03121144582412b860a014405284a502a2362c18c810d000e04ac01a818a802f005c0528205040603ac0528171040e340c4334207868a0142102c1c51045080e04380a5008a387444941c580a209ac2aa80070a65021e04381c5014a28dc1fb8940838b02940c9c0eb008a2502075c0a5114e02944cb8203014a02144cf8003106a07144d085c10326118c48880b5040a16642108cff1332049c1f480ea840b02940428973133d064e0528193122107160528085133e07140008910838b12cc0528003106a080c042899f08c6129407181c5132a173448881cb0ac2006423d854f0711071610182bb0389080e0528051132d07f605288d6807f141c077400b807e002c19e82ef1765016e28381f8801706ac005403f835617fc005c051060e002c13b803f00b5038610280e08183081406041fb840a080a0fcc205195502a610280a881c7081407140719c8e01c20b9c17300e1026e04d807080a3014403841f7840a2faa0f9c20505e907c61028a7c83df081456041e5840a1f1a021c2050085074e1028d84839708144fe41c9840a26720e1c2eb00e1070623b8070816702cc03841bb840a22fa02dc20500b502ae05580708373081474241b7840a38020dac20519f506a6102866e834708147e541a1840a3d4a0cdc2050d6d066610288b6832f08145af4195840a408a0c5c2050bb906161028c8483070c7403840df840a037a0bbc2051eb105d61028ec082df08146e8416d840a0a9a0b5c2050d650586102829082b7155c0384159840a2b420a1c205039503160628070825307ec038412583f201c205ec0bd00e104860db8070823f08140e44113847a01c2087c55900e104160dd8070820708cc03840ef840a156a061c0c300e1039e0aa87bd02ce03a409880e710da006a076caa51586081c55a408d811a0eac75040e187fa1e4206ac2cd0635031e3e88b65152608245b08417181d0306153850b1d7e058a035c55516ed00fe060806a804f01440388013975a2dc410a8b8c801f005c00780270026000c4594013807e34f4009403f801e000c44f4027804e00fa005c00b091101de00580768137002c04d40bb80160a92059c00b0fcd02ae0058a0280db002c03640a7801626fa04fc00b1ce5020e0058bc880fb002c4e04073801632a2035c00b01a90176005878680af002c276401b8016006a01fc00f0006027c44f402780a204a413340178026014403885c10959004e007801312e213c41904013801e000c450805d116a024c470400f84ee34840bc808500060c6c17b800f1df6230a007c00f1a4205e4009805100e2127400184570b423e7c37286e10d221a5c20c84550b7a0cd447f852501061fe2009c00f010a0c6c17b805100e2170478e870e801f021418d82f71a4205e4001805100e222842aa849b1dcd000e757800304fe0144038800f038a01aa007c00f010a19ca007c00304fe41bc001827f1e8a029400780510d02001c03f8db3207636f403883150bfa373c12a80ab0026047408f85ef0bf9004e005801b16061ee2001c00b0026015c0018d2108c6005c1508341004e249c496892b121a11641f380b2804f000c02b80131a42009c2788104804f000c0058027002e00fc0288071017609dc339800707b5000e02b80130006000413b81fc800705e4009805100e224b42aa849b00e624ac0018595121901ce0ad805786023abc0f9401384ee3abc028801305e60c6c185804c80273abc259805100e23d142e680a50732001c040800f01c2002c2068909094a02ec65485cb0922004c1cb80570219004e00580a70516004a01fc46300a200fc039813b00fa169c0e440b385fe03b2054c4d71f71025e00581c2811b2fa44ee8c2680d70c6c7aa832480af0a2c4e3400d84ae0452003c05102b200340038cfb0a8e0c5403880dd0c020294087400780ae00340ac8315018e01443e38071014a02142a782f31cca17f4020806b0d6e037c283822d026e001c2ad8545051e0b9424183b507b2023471287c0811b05e46f785a11ef501ae0ac805100ae0034059807080af01441798159010a17f402885470ab6141464280a90446003418a80c717d61f1c05282c500ae373c21e844d017e01ac09281670206094c0468053021a26cc422408d801605e40288071014a020404281ef03fe395c4498a3100020232035c0510a8e156c0ac8315010a17f402b8dcf087a02fc2268223018e2fac052854f024e050c0b5809700a61ce40bc80a5010a115c20d806b0b4211ec6628948811b02d44324057859601442a3855b0a0a32140548223001a031c3e380a504b2015c12a81e7020603bc2528421019e1c0c296839b011a044c4d9880c8207029409b809680af01442a3855b0446031c05f80ee801b056418a80c700a2029404283b10742384c00685470152089c1658cfb0ab6) (q (ReplayFast.packedGroup 6 0x17e4131817d051e11340294017813a037c23382810032005c00082870b9a0c3c1228243200e113422487bd00be029a00bc00101be010c00c81af050202740ff82450486401c22485b500be005c78785ad1f7d005e2338017094232d2021c00100320a0406f809d0a8e010c013800f036a09147c78505200e3c3c63a8f7718b5010e04e80df08ce000414085cd061e081200cc0010502004c04e80df08ce173425980190942010c0578fd3015207940f9830f11f605f40bf8907089a01da021c4a1008604ec039401980020a04009809d01be119c02c80af01da01a400c8f0f183231841088b3a80330004140801300b202bc06f809d08ce03b40348ef7003201ce14081dd02c501a600081ab0b9a12cc79e85ad0a16273c0b681bd00ba01a403940598332000400980591e1e2cec05a885e80b3027406f805907461c4202cc281013a051c02c801301be000423385cd061e15ac04b82e105b6055c0e7806f019605a47b8815103d5004e00080df094602742e684b31f260eac0708013044206dc0bb80a281c30004259809d01be119c2e681cb05020c3c10287a28027000404e80df09463e4c1d58012813b037c25180e101be1734259809d086e117c5588001012602d420f8b090c6a06e40518a750dce00f48028762813b024c07080df000202d40c7884d161207c404e8b41019a23c2070c0010f4e22aa06fc00120a1037600087a681af000459e40d5800229aa067c0011755031e000868a816f0004401406982ae1a8c0b440518002359a01dc001176500e609f80cf028900360068bd0801f151c077400d979a15fc5ce400b985a085c59d4007966a27446134003818e001c0008003075e0ec42a3800b026e01a2005c00101ba001c06380030756014455781af007202840e980d5022a02dc08e8413195e061c007400381aa031c00380a1035e0374028800100262ab401d81b70006002c55780d70636064c06f854b0a9a03847e8811d073a0032070c4a5026a0b5474b40d78002014455780c7000e028406e8013036e00ec55680d50636064c26884e10a96050c06b82ad059a095c08a829302460e7206bc051018e03740008013000e028418d819309a207bc2a584e109b22abc0d7803b036e002c55680d501ae0b4c1288257030207b408a80e118f1037e02881c50326056400940d58002037400380c700a2037c06a8012826f140c79c8a7081bf001c06380dd00020144050831b032605d406a8549078d035674a831a800f031c06e805100021a2c00383ab0fee2dc45cf822f063600045d49065000207645d5857704b62eba063c05101ba000401f85ed044603740008051013f18a45c6403f975a2e3410b8b088017027c0054007807e014400380d502a20ec42278179075e00043b1403f81be014400380c701ba000401f81e50446150c36b81a90ca6048c167829281bf000410140c7800e037c09b829b00a2035406e800102f2088c0634137894a1e0206fc05103ca001c0288e4d01bd03560b68593053a16bc0cd8136800f0374028800101aa001c0818113004f151c0c2400781ba000400380dd0002009a06bc39509a2124425285a881ab035406e800101ae001e18d8e95000d061e2e6819481ab000406e804f01aa0374000804f022601440fd84e1051904e600b846301d1005e09c801681c7356c29a8bab01c601445a840e381c62e346ad8535175609ac2c08ba907fe3c4a071c0dd05023abc45e40a5835606bc0274053853605a40eb805280330c3c052867f037e0a6c1c8801905b502160c488270e12038c042887b030e024c424846701cd021607181fd010a1e9a0fec8690b8a209c1048093040e17dc4418aab024e1b6c39f8ca103f9082643c80e319d220e2103c86910be209c24f86f50b3233bc3708bcf1ab621ca102c28701d23eac05341878bc2061a0fecdab107104b66ad81fd1a42290c0968a4510be2424102808f132d0816040897e83fb12846994019835e080400c412b825627d2049c815040a207c049881d0bf60214028855518fa318c40b81fd1d11024e40480451016024c4084205902a01442aa8205040e206436d8cdd1af615747de8ef91039081e1028da90db50816800849f1011080e06e831a8377049400d41a9954a2a641048ac281db000455640d781ba0144045c0010bd901b609d86c2800f022c06b850301ba014400380ed02062aa405481f7037608140d48c7900da06620d4c0dd000e040c04580d700a20eac4be81a90405081606e8051000e040c04580d7075625f40c2854303ee0ec40d480ed155206e40cc864b18f2080e1018ea283770ec40dd40d781ae081415580dd000e040c02880ed1552022c10382d1059e32ba103c0510116035c0f28510840b0374003831a840715dc2c08c2a81af037400380d700a1001e003808b8116037606e8317063209a417e411f94b22d6206ec0dd06321a2c02840dd80a207dc101823f04e6014406e85070c92047a101c24906322ebc1d58ba90aee32dc5d541fd83ee3dc20e2c5470325065e00183428327065c02841039c3e040a0a3c1470101062e203808082271b3c0894189907216144134177954a2b0c1058aca811f03341ef808e82a30a6c0bb41338b4a1bd2095c045124901ce03982e281d72c4c5e882171739038e43c8045104d021e1d3861a8033017480340178266) (ReplayFast.packedGroup 6 0x42408f80d901e61484067411f807a0642084c0c101e6000c08480d18002077c0684109818203cc368800281fb000c0798243037103de00180f3048602fa045c1df0a6a10cc2008465196100fe00081d5009900f601e811d007e00f400080fb0006090c0f8403f807e005c108879a807b022c00080fb074a00f401f821f0006080c0fd80f902de047a045c08b1ab6027a045c05f074a143400080f701f60894001803f07d607b409a824d056e051a01fc3af007e018c000808b04ea05aa045c3af00060e8c07e403f81160ebc000824307460cec02f80fb007e000a07dc1090001022e1d780010116017c1a483a3075a0e7c07d8243007e000c084c275009900fe1f58ae1007e0fac0c740fb80be07ac100836d03462bcc10240eb814608340ec40438086075a045c3a3075e022c07e800281170eb401d853701bd00fe07c80f30245004e13a80018002031c1d7809f018e00041d580c703ee0354063801308ca3dc2009c0010026031a000c03f0002088c045405381f6047200ec0eb02120eac00b83a500a6091410f801d033605140e5818103923adc27a81a58c9a19140d2405383fe014c10141fd8756031a0cdc571030a05dc097818883230304067836b0335063605f836b0371043608689b3000505960c2818906d6060204dc0d3032a0dac0e540938a56033a042c20f0319000e049821702ca027c042846703fa0a1c2e6819100063eac074830f0135040e232805e8017096412781028007000c00541fd800607f2042c003010904b6001812c8463000c4a0422f80062992116c00311ad08a60018f0e844f000c3ba422180060a0210cc0030e65085e0018848842b000c4784213800623da0f4c0031299071e00187cc833f000c3e441978006238a0c8c003104d05c6001889682cb000c42f41558006268a095c003115503d60018a6681d707a402640d581aa0e0c02f40d78006181407a80eb0446035a08cc00314c102466ad805e80e701cc04840e780060464039cd5b00e5029e1ee80688123000c25181c680e7000c03980910eb20c4c3358003112e01ce039805f014e02ae04a85c5081e2aaa053c0730b8a024402f80a708ba14ac00184a1093e1fec507812c814f000c0488733014e084c46b40a7831a0246001807305760242039c00300e6029c06e886914ca25344718003093e02ac0cf8a608157000c02f852b07d605543e5845d06261e2c6a384831e2a1a7453185bd1bbe1b4c093867b1f9e0592053c33d000601cc3be8a6480e7000c022894d00061dba02fc0031486000c477800300e626bc02f87df08ce039c4f74073800625640b880731a062a02039c0030322017c4ac84a300e6297c2b78a0f148501ce00189590322065c0058a4300061f7c05589ee80bf000c095895900e626bc2f486a5194205c40a78e111b5635bc81b8a8113de297c17b80c90322000c2e68f0b087a11342248a430f7a017c14380a68427000c22f89b90bfd064600188ee8257000c53f40878242016e03d8112809b000c02d812b009a000c02d812b13ea021c4bc89250bd21a946508171029e0644302829713e2033429f8848810f000c02d812b12f22adc4fa405b9ab6000c5a8853500b6021a107c0030bfd00c60188035022501ce00180728417010c0ca40df8006181204fc00301bd0006000809e807f000401f40db8002036a003c001000d029600080a4841300043ab420780020f4a102c001151d080e000820e8403000454d41ff8002296a0fdc00114a90236000808c80eb000403a4071800201c20b9c00102e5026e000809a83e7000454640fd800203f20f8c00114ed0506000814083df0004833402b800200aa053c001014d07b6000857282270004089411f8002047a0f5c0011d3d040e000810283b3000458f41d780022f5a0e7c0011669072e0008c00839300045f441c58002301a0dfc00117f506f60008b30837300045a941b7800230ea0dac00115d906ae0008c0e8353000461b419b80022e9a0ccc001189506560008bfc83270004624418f80022d520c4c0011899061e0008c52830b000457a4181800231620bfc00116b505f60008c4282f300045d74177800230120b6c00117d905a60008bda82c700045f2415d80022f8a0acc00115c5013e000804e82af00045b34147800230f20a2c00115e1050e0008c26827f000462d413780022ec209ac00117fd048e0008b32823b0004584411580022f9a077c00116d1038e0008b4c81c300045fc40d980022dea069c00115cd032e0008b8c8183000456e40bf80022d5a057c001169502a60008af8814700045fb409d8002304a04bc00115ad021e0008c5c80ef085c00b407394fe01144ac406980022ea2029c001002e014c0978a5680cf000408183ab009d000e001803a80c70004541405b8002038a02cc095093a377a029c00114a5010e75b864f0c2e012403383eb00c500661df80d2802f00045d6401387621312005c001002e004c06f8043022600640e48f0f0b5a002c63040198002005c00980430226027406f8019040215ac187807508ce173402980571dee08140604053800206fc286850b188e30b459380b502b9010e000809d01be004c00b801908ce17342598223004e003c10984a3017e278402182d7010e3e4a021c2ab1e1d006600084670b9a0364081830f0ad6079402d82e105b6))) (q (ReplayFast.packedGroup 6 0x1e012801f00be002400184a3000200ac1dd8395090a12bc00384c3005200fc03d8030801307840f18112800f017c002c07b0019000e008800900c90006000800f02ea031c2a781fd00060014003400f818e07f4001800f011a0016295802501ad000e00e80050756000c031400580a2000e063803b041e00ec28983a3074e0014001802707360914803844305b200f2002c02703ca0aec0d08005002a00bc2888038800f007c1358007075630d2003c00704460082019c02f0066005c0208055010501060a0802e801f13ec00780b6807f1a8c032403d8556005a005c1af001500be158801680570134015807b02e500ae00b8121009900a602e820e802f005c118401982e2005e00c80170b5a08a409b4019813e006400b802f005600a465983710b2600fa014c09f005214ac22f803d09fa033a01ec03d012600a201fc30f00e100f6014840d013e128c2578017005e01040158d3b08be020401f8bf10a2e376408d81391cc500ae04f8003005600f46df804a8057000c2e2849f013e14ac22e802b01fe3e3a015c0170006027c22f840d094612bc0498bf10a2e136c6ec8371024e046c731802b18d100be04f801702f5006600b809f0032011c11640198aaa000403080b5005209ac1f5852b02021b147eb4017813e007c00c80b500020184014826b0aaa0fac00b804f06ee18842cc822b068d00a6048809e8033027c048804d00f60134090809f005e128422f801f005204ec09e8219098e00640218ee30b4a169c107807d00ba01540324043813e00bc651804d024205ca014c029008600bc04f8cb30bbe169422f84a10172013420684af03160122014c09f005e128422f840d005212bc095822700da04cc09d80b9009a0126090807b00320aa402b8ebb0a2e054c0e18292805f01340248127012a04841be802e8087027c2518042809302542d0852b00b100be2d08087015a1d6c0174043803e027c022809f011e0fc410a401f813e012404f84a3098a10ec021801f008e029c10a40438086324a027c001016a09ac7cf8061011100f601e8ee2809700f42ef4029813e012c03983f1042a013c025809f0946007c04f802908aa1b2c6d48212809f027c251801f00e6067418980dd0986000c29580ab12a6263c3c581b109be06bc5f882088097039c04f4045898a01a41f58102805f060c001402d8196014c06040238262054c0b3401f82060094262400b80ba002a001c197003e08bc011802507e2046400180e702a9000e0cb808f0005008e0cb801f0e2208ba00fc197096e07a40228155029e000c24c845b1c2240dc07a80c9019a007c08c856d01be391200fc22f05ee0c4c0aa814f097a1bdc0f44003808e08bc0018155008a07a2001c02d008e08bc06080010096071c0cf804f021a008c001811d019204641ec802f003e30bc22c834d0d4a0f14341869f1d5a052c0a6838f0c2500b6016804c808f01243884023808e010c011406581e2418a02fc0f10e25000e08b8002805f00bc001404f8186000a025c149000501261ff8002808f0fcc001404381ca000a01fc3610a6900f619d805e805f0ff402f400b835a002a016c07f000500ae2508a0f025900a60428094804b0fec02f40238222000a010c14300ee073a00ec0010216077411040198252013c26c84e509c202dc059401383ce0132005c2510175000601e80010016004c11281fd01a9004e00080130492004c00c80c709f607e200cc00b007a0072009c019000208fc0094019801600f400c801d803a035200cc013007a000407d822103b600640da8159030a034c01784f904860ce404b4019800203ec11081db0026002c01e8241003205dc15b817c803308840ed82410032075c15b815c803308840ed824300320eac00b80d91d6e19343228d508033000c05081d3003200ac0c98115026a061c0c784f90671006607c80af02fe06e40e680e2802705e40608013007a000400c80d501f6008c11081db0042064c01f81348043008c105802309f20da410d4019818e0eac005401382da01ac01e816302b2002c000801307560452009c02502d20da400980af048e010a009c047013203e400c861d0c2a0192005c04d00260084005811d0182000400180f3047e09041c080e28043047401081ee80170474060803d004200a40008243048e002c12580db03e600b410680eb035600fe75b84f9034900b615b81d6804300f40008021009200b406a40218002008401f803d0442077c103404987b2000413481b3018e153c010821d0cb21aec060803f03b2012401e81bd004a03c408380a901a2073c1b580650c22145402585868043000401e80c1007e031c084802103be0884016c08b013d008601e800101aa008404d802d020e0632016c03d0002000c05880b50146066407b80bf013a093c12581650a7a3adc326861903ea0aec104815102c203bc016813e814700f4000836b0372092c15b81b68043047c00180b10042065407181cb049e090c1258eef02ee028c0df86690a7a0ef40fa82bb057a16ec07081610389008600180b1009203f407b80bf013a093c12581810a7a3adc326864f0c32185c0fa80210412054407740fd8092000c05881a7025e193432780fd0372186430b81ab049e092c0108189036e055c29e815103ea0af40d4411f81e2041c0dc80bf1392038a084c0c1007e) (q (ReplayFast.packedGroup 3 0x3a400d807b0149000e0008003021e0134082805a8007027c02680030002007c03d802c8007000c2518d330031000e000800502b612bc261800301da001c026807900f601d400b802303760702003c01100521a8a001c00102b6009400f805f000600a400380090882104405981d10a460e441074009804a007c02f84c30002056c0018029095e00fc01a807b00ce001c107800b0025001e0008025003e017c03d80030986128c25781e100ce0494019864717e200fc01b85b6800b01340008009000a001c03c806f0012119c251800100560eec1ca8dd707e212bc03d80750226006c090815302ce00a41e3837902bd) (ReplayFast.packedGroup 1 0x2027c2518045003d00060268019002e000c04f84670756000406280bd0046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23362 : (runProg 6 (evenMask 217) (s23362,get4 s23362 0) p23362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h62 h64 h78 h80 h87 h91 h102 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u26 := (R u60 (R u28 (R u27 Z1417 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1420 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1422 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1423 27) 28) 60)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s23362 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4676,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1083 87),(R Z5403 u20 20),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2093,(R Z7534 u30 30),Z2093,Z2093⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z185,Z4875,Z185,Z185⟩,⟨(R Z1253 u120 120),(R Z5760 u32 32),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u109 Z2316 109),Z3668⟩,⟨⟨(R Z379 u16 16),(R Z5036 u12 12),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1600 87),(R Z6908 u30 30),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u113 Z2552 113),(R Z3988 u20 20)⟩,⟨⟨(R Z665 u78 78),(R Z5203 u20 20),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1885,(R (R (R Z7323 u16 16) u30 30) u80 80),Z1885,Z1885⟩,(R u56 Z2859 56),Z4236⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4753 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,(R Z5466 u32 32),Z1127,Z1127⟩,⟨Z2202,Z7639,Z2202,Z2202⟩,Z3393⟩,⟨⟨(R u65 Z226 65),(R (R Z4920 u12 12) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1350,Z6186,Z1350,Z1350⟩,(R u109 Z2356 109),Z3739⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5075 u20 20) u26 26) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1675 u80 80),Z6959,(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R u113 Z2617 113),(R Z4064 u12 12)⟩,⟨⟨(R Z775 u80 80),(R Z5246 u26 26),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u102 Z1979 102),(R (R Z7351 u16 16) u80 80),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R u62 (R u60 Z2958 60) 62),Z4328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4783,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1176 87),(R Z5607 u26 26),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z2232 107),(R Z7772 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3467⟩,⟨⟨(R u102 Z286 102),(R (R Z4947 u12 12) u20 20),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1490 u30 30),(R Z6448 u64 64),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R (R Z2460 u16 16) u64 64),Z3830⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5117 u26 26) u32 32) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1772,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1772,Z1772⟩,(R u113 Z2708 113),(R Z4102 u12 12)⟩,⟨⟨Z926,Z5298,Z926,Z926⟩,⟨Z2008,(R (R Z7383 u16 16) u80 80),Z2008,Z2008⟩,(R u62 (R u45 Z3108 45) 62),(R Z4450 u26 26)⟩⟩,⟨⟨⟨Z141,(R Z4829 u26 26),Z141,Z141⟩,⟨(R u87 Z1195 87),(R Z5710 u32 32),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2270 107),(R Z7792 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3595⟩,⟨⟨(R u87 Z334 87),(R (R Z4990 u12 12) u26 26),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1516,(R (R Z6773 u16 16) u80 80),Z1516,Z1516⟩,(R u113 Z2515 113),Z3876⟩,⟨⟨Z606,(R Z5158 u78 78),Z606,Z606⟩,⟨Z1837,(R Z7218 u30 30),Z1837,Z1837⟩,(R u56 Z2795 56),(R Z4164 u78 78)⟩,⟨⟨Z1031,(R (R Z5351 u20 20) u26 26),Z1031,Z1031⟩,⟨(R u56 Z2057 56),Z7430,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3211,(R Z4556 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4733 u12 12) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,(R (R Z5433 u26 26) u32 32),Z1098,Z1098⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7569 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3321⟩,⟨⟨Z189,Z4893,Z189,Z189⟩,⟨Z1287,(R Z5778 u32 32),Z1287,Z1287⟩,(R u109 Z2324 109),Z3686⟩,⟨⟨Z395,(R Z5046 u12 12),Z395,Z395⟩,⟨(R u87 Z1607 87),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2556 113),(R Z4010 u32 32)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5212 u32 32),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1889,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1889,Z1889⟩,(R (R u56 Z2865 56) u64 64),(R Z4270 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4759 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,Z5476,Z1133,Z1133⟩,⟨Z2206,(R Z7656 u30 30),Z2206,Z2206⟩,Z3417⟩,⟨⟨(R u65 Z237 65),(R Z4926 u12 12),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1354 u92 92),(R (R Z6248 u16 16) u80 80),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 (R u43 Z2393 43) 45),Z3760⟩,⟨⟨Z466,(R (R Z5082 u20 20) u78 78),Z466,Z466⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6978,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u60 (R u56 Z2639 56) 60),(R (R Z4072 u12 12) u26 26)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5262,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1984 102),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u102 Z1984 102),(R u102 Z1984 102)⟩,(R (R Z2993 u124 124) u126 126),Z4350⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4789 u20 20) u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1181 87),(R (R Z5612 u26 26) u32 32),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z2238 107),(R Z7776 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3496⟩,⟨⟨Z300,(R (R Z4956 u12 12) u32 32),Z300,Z300⟩,⟨Z1500,Z6486,Z1500,Z1500⟩,(R Z2484 u80 80),Z3854⟩,⟨⟨Z512,(R (R Z5122 u26 26) u78 78),Z512,Z512⟩,⟨Z1781,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1781,Z1781⟩,(R u113 Z2720 113),(R Z4124 u78 78)⟩,⟨⟨Z932,(R Z5316 u20 20),Z932,Z932⟩,⟨Z2021,(R (R Z7389 u16 16) u80 80),Z2021,Z2021⟩,(R u109 Z3143 109),(R Z4513 u32 32)⟩⟩,⟨⟨⟨Z172,(R Z4849 u32 32),Z172,Z172⟩,⟨Z1201,Z5718,Z1201,Z1201⟩,⟨(R u107 Z2277 107),(R Z7826 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3632⟩,⟨⟨(R u87 Z343 87),(R Z5006 u12 12),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1547,(R Z6809 u30 30),Z1547,Z1547⟩,(R u113 Z2519 113),Z3880⟩,⟨⟨(R Z615 u92 92),(R Z5172 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1850,(R Z7260 u30 30),Z1850,Z1850⟩,Z2830,(R Z4186 u78 78)⟩,⟨⟨Z1038,(R Z5367 u20 20),Z1038,Z1038⟩,⟨Z2067,(R Z7456 u30 30),Z2067,Z2067⟩,(R Z3237 u59 59),(R Z4569 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4738 u12 12) u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R Z5438 u26 26),Z1105,Z1105⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7599 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3351⟩,⟨⟨Z193,(R (R Z4906 u12 12) u78 78),Z193,Z193⟩,⟨Z1305,Z5810,Z1305,Z1305⟩,(R u109 Z2328 109),Z3713⟩,⟨⟨Z402,(R (R Z5060 u26 26) u78 78),Z402,Z402⟩,⟨Z1614,(R (R Z6930 u16 16) u80 80),Z1614,Z1614⟩,(R u49 Z2579 49),Z4028⟩,⟨⟨(R Z746 u16 16),Z5217,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1913 u38 38),(R (R Z7336 u16 16) u80 80),(R Z1913 u38 38),(R Z1913 u38 38)⟩,(R u113 Z2924 113),(R Z4290 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4767 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,Z5494,Z1141,Z1141⟩,⟨(R u43 Z2218 43),Z7663,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3455⟩,⟨⟨Z250,(R Z4931 u12 12),Z250,Z250⟩,⟨(R Z1359 u92 92),(R (R Z6261 u16 16) u80 80),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 (R u107 Z2419 107) 109),Z3764⟩,⟨⟨Z488,(R Z5091 u78 78),Z488,Z488⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7002 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R Z2675 u120 120) u124 124),(R Z4080 u12 12)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5270 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1989 102),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R Z2997 u126 126),(R Z4427 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4800 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1185 87),(R Z5620 u26 26),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2242,(R Z7783 u30 30),Z2242,Z2242⟩,Z3517⟩,⟨⟨Z318,(R Z4961 u12 12),Z318,Z318⟩,⟨Z1505,Z6724,Z1505,Z1505⟩,(R u113 Z2507 113),Z3861⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z5141 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u43 Z1801 43),(R Z7117 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u62 (R u56 Z2736 56) 62),(R Z4132 u78 78)⟩,⟨⟨(R u87 Z969 87),(R Z5322 u20 20),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2043,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2043,Z2043⟩,(R u109 Z3151 109),Z4520⟩⟩,⟨⟨⟨Z176,Z4858,Z176,Z176⟩,⟨(R u87 Z1230 87),Z5732,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u45 Z2306 45),(R Z7851 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3641⟩,⟨⟨Z353,(R (R Z5014 u12 12) u32 32),Z353,Z353⟩,⟨(R (R Z1569 u78 78) u126 126),(R Z6851 u30 30),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,(R u49 Z2525 49),Z3884⟩,⟨⟨(R u45 Z622 45),(R Z5186 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1859,(R (R (R Z7298 u16 16) u30 30) u80 80),Z1859,Z1859⟩,(R u56 Z2841 56),Z4210⟩,⟨⟨Z1042,(R (R Z5375 u20 20) u32 32),Z1042,Z1042⟩,⟨(R u102 Z2077 102),(R (R Z7460 u30 30) u64 64),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z3242,(R Z4588 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4744 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5458,Z1114,Z1114⟩,⟨Z2176,(R Z7603 u30 30),Z2176,Z2176⟩,Z3372⟩,⟨⟨(R u1 Z206 1),(R (R Z4912 u12 12) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1340,(R Z6066 u30 30),Z1340,Z1340⟩,(R u45 Z2333 45),Z3719⟩,⟨⟨(R u1 Z414 1),(R Z5066 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1666,(R Z6937 u30 30),Z1666,Z1666⟩,(R u113 Z2604 113),(R Z4056 u12 12)⟩,⟨⟨Z750,(R Z5238 u26 26),Z750,Z750⟩,⟨(R u109 Z1931 109),(R (R Z7340 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2946,(R Z4295 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4774 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,(R Z5599 u26 26),Z1145,Z1145⟩,⟨(R u107 Z2227 107),(R Z7700 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3462⟩,⟨⟨Z276,(R (R (R Z4939 u12 12) u20 20) u26 26),Z276,Z276⟩,⟨(R u27 Z1372 27),Z6322,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R Z2456 u64 64),Z3826⟩,⟨⟨Z500,(R Z5096 u78 78),Z500,Z500⟩,⟨(R Z1756 u38 38),(R Z7006 u30 30),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u49 Z2687 49),(R Z4088 u12 12)⟩,⟨⟨Z921,Z5279,Z921,Z921⟩,⟨(R u102 Z1993 102),(R (R Z7373 u16 16) u80 80),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R (R Z3047 u91 91) u124 124),(R (R Z4432 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4807,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1190 87),(R Z5638 u26 26),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2247 43),(R Z7788 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3528⟩,⟨⟨Z330,(R (R Z4982 u12 12) u26 26),Z330,Z330⟩,⟨Z1510,(R Z6747 u64 64),Z1510,Z1510⟩,(R u113 Z2511 113),Z3868⟩,⟨⟨(R u107 Z551 107),(R (R Z5148 u32 32) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1815 107),(R Z7141 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u102 Z2779 102),(R (R Z4150 u32 32) u78 78)⟩,⟨⟨Z1019,(R (R Z5343 u20 20) u26 26),Z1019,Z1019⟩,⟨Z2049,Z7411,Z2049,Z2049⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64),Z4534⟩⟩,⟨⟨⟨Z181,(R Z4863 u32 32),Z181,Z181⟩,⟨Z1238,Z5746,Z1238,Z1238⟩,(R u45 Z2310 45),Z3654⟩,⟨⟨Z360,(R Z5022 u12 12),Z360,Z360⟩,⟨(R u27 Z1584 27),(R Z6892 u30 30),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u49 Z2532 49),(R Z3974 u12 12)⟩,⟨⟨(R u109 Z659 109),(R (R Z5198 u20 20) u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1870,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1870,Z1870⟩,(R u56 Z2847 56),Z4220⟩,⟨⟨(R u87 Z1071 87),(R Z5384 u20 20),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2084,(R Z7513 u30 30),Z2084,Z2084⟩,Z3263,Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4692,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1093,(R Z5407 u20 20),Z1093,Z1093⟩,⟨(R Z2100 u120 120),(R Z7535 u30 30),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z186,Z4883,Z186,Z186⟩,⟨Z1254,(R Z5768 u32 32),Z1254,Z1254⟩,(R u109 Z2317 109),Z3680⟩,⟨⟨Z380,(R Z5037 u12 12),Z380,Z380⟩,⟨Z1601,(R (R Z6917 u16 16) u80 80),Z1601,Z1601⟩,(R u113 Z2553 113),(R Z4000 u26 26)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5207 u20 20),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1886,(R (R Z7326 u16 16) u80 80),Z1886,Z1886⟩,(R (R u56 Z2861 56) u64 64),Z4252⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4755 u26 26) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R Z5467 u32 32),Z1128,Z1128⟩,⟨Z2203,(R Z7653 u30 30),Z2203,Z2203⟩,Z3397⟩,⟨⟨(R u65 Z227 65),(R (R Z4921 u12 12) u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1351,(R (R Z6236 u16 16) u80 80),Z1351,Z1351⟩,(R u109 (R u102 Z2357 102) 109),Z3756⟩,⟨⟨(R u65 Z449 65),(R (R Z5077 u20 20) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z6962 u30 30),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,Z2626,(R (R Z4069 u12 12) u26 26)⟩,⟨⟨Z776,(R Z5258 u32 32),Z776,Z776⟩,⟨(R u102 Z1981 102),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R u62 Z2963 62),Z4344⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4784 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1177 87),(R (R Z5608 u26 26) u32 32),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2233 107),(R Z7773 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3488⟩,⟨⟨(R u102 Z289 102),(R (R Z4951 u12 12) u20 20),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1491 u30 30),(R Z6458 u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,Z2478,Z3831⟩,⟨⟨(R Z508 u78 78),(R (R Z5118 u26 26) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u102 Z1774 102),(R (R Z7060 u16 16) u80 80),(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R u113 Z2712 113),(R Z4104 u12 12)⟩,⟨⟨Z927,Z5302,Z927,Z927⟩,⟨Z2017,(R (R Z7386 u16 16) u80 80),Z2017,Z2017⟩,(R u62 (R u45 Z3113 45) 62),(R Z4452 u26 26)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4832 u26 26),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u87 Z1196 87),(R Z5711 u32 32),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2272 107),(R (R Z7793 u30 30) u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3596⟩,⟨⟨Z335,(R (R Z5002 u12 12) u32 32),Z335,Z335⟩,⟨Z1517,(R Z6784 u30 30),Z1517,Z1517⟩,(R u113 Z2516 113),Z3877⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5159 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1838,Z7222,Z1838,Z1838⟩,Z2827,(R Z4166 u78 78)⟩,⟨⟨Z1034,(R (R Z5363 u20 20) u32 32),Z1034,Z1034⟩,⟨Z2058,(R Z7453 u30 30),Z2058,Z2058⟩,(R (R Z3232 u59 59) u64 64),(R Z4564 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4734 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1099,(R Z5434 u26 26),Z1099,Z1099⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7574,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3322⟩,⟨⟨Z190,Z4897,Z190,Z190⟩,⟨(R Z1301 u91 91),(R Z5782 u32 32),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u109 Z2325 109),Z3688⟩,⟨⟨Z398,(R Z5050 u12 12),Z398,Z398⟩,⟨Z1608,(R (R Z6924 u16 16) u80 80),Z1608,Z1608⟩,(R u113 Z2557 113),(R Z4012 u32 32)⟩,⟨⟨(R Z696 u30 30),Z5213,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1890,(R (R Z7332 u16 16) u80 80),Z1890,Z1890⟩,(R (R u56 Z2866 56) u64 64),(R Z4272 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4761 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1134,Z5480,Z1134,Z1134⟩,⟨(R u43 Z2212 43),(R Z7657 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3451⟩,⟨⟨Z244,(R (R Z4927 u12 12) u32 32),Z244,Z244⟩,⟨(R Z1355 u92 92),(R (R (R Z6257 u16 16) u30 30) u80 80),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3761⟩,⟨⟨Z477,(R (R Z5083 u20 20) u78 78),Z477,Z477⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6980,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u60 (R u56 Z2645 56) 60),(R Z4077 u12 12)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1985 102),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R (R Z2994 u124 124) u126 126),Z4352⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4790 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1182 87),(R (R Z5616 u26 26) u32 32),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z2239 107),(R Z7777 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3498⟩,⟨⟨Z305,(R Z4957 u12 12),Z305,Z305⟩,⟨Z1501,(R Z6586 u30 30),Z1501,Z1501⟩,(R Z2485 u80 80),Z3858⟩,⟨⟨(R u43 Z525 43),(R (R Z5126 u26 26) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1784,(R Z7073 u30 30),Z1784,Z1784⟩,(R u113 Z2725 113),(R (R Z4126 u20 20) u78 78)⟩,⟨⟨Z934,(R (R Z5317 u20 20) u32 32),Z934,Z934⟩,⟨Z2028,(R (R Z7390 u16 16) u80 80),Z2028,Z2028⟩,(R u109 Z3145 109),(R Z4514 u32 32)⟩⟩,⟨⟨⟨Z173,Z4850,Z173,Z173⟩,⟨(R u56 Z1217 56),Z5719,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 Z2299 45),(R Z7836 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3633⟩,⟨⟨(R u87 Z345 87),(R Z5007 u12 12),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1550,(R Z6828 u64 64),Z1550,Z1550⟩,(R u113 Z2520 113),Z3881⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5177 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1853,(R Z7286 u64 64),Z1853,Z1853⟩,(R u87 Z2831 87),(R Z4188 u78 78)⟩,⟨⟨(R Z1039 u92 92),(R Z5368 u20 20),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u56 Z2068 56),(R Z7457 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3238,(R Z4570 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4740 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,(R Z5442 u26 26),Z1107,Z1107⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7600 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3352⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4908 u12 12) u26 26) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1306 u91 91),Z5838,(R Z1306 u91 91),(R Z1306 u91 91)⟩,Z2329,Z3715⟩,⟨⟨(R Z403 u80 80),(R Z5062 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u87 Z1618 87),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2588 49),Z4032⟩,⟨⟨(R Z747 u16 16),Z5221,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z7337 u16 16) u80 80),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u113 Z2928 113),(R Z4292 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4768 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,Z5498,Z1142,Z1142⟩,⟨(R u43 Z2223 43),Z7676,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3456⟩,⟨⟨Z258,(R Z4932 u12 12),Z258,Z258⟩,⟨(R u28 (R u27 Z1361 27) 28),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u28 (R u27 Z1361 27) 28),(R u28 (R u27 Z1361 27) 28)⟩,(R u109 (R u107 Z2420 107) 109),Z3769⟩,⟨⟨Z489,(R (R Z5092 u32 32) u78 78),Z489,Z489⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7003 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R Z2676 u120 120) u124 124),(R (R Z4082 u12 12) u32 32)⟩,⟨⟨Z883,(R Z5271 u32 32),Z883,Z883⟩,⟨(R u102 Z1990 102),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R (R Z2998 u124 124) u126 126),(R Z4428 u26 26)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4802,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1186 87),(R Z5624 u26 26),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2243 43),(R Z7784 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3519⟩,⟨⟨(R Z323 u23 23),(R Z4965 u12 12),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1506,(R Z6730 u64 64),Z1506,Z1506⟩,(R u113 Z2508 113),Z3862⟩,⟨⟨(R u107 Z542 107),(R Z5142 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u43 Z1802 43),(R Z7138 u30 30),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u62 (R u56 Z2745 56) 62),(R (R Z4138 u26 26) u78 78)⟩,⟨⟨(R Z986 u91 91),(R Z5326 u20 20),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2044,(R (R Z7395 u16 16) u80 80),Z2044,Z2044⟩,(R Z3153 u126 126),Z4528⟩⟩,⟨⟨⟨Z178,(R Z4859 u32 32),Z178,Z178⟩,⟨(R u87 Z1232 87),Z5733,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 Z2307 45),(R Z7852 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3642⟩,⟨⟨Z354,(R (R Z5015 u12 12) u32 32),Z354,Z354⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z6852 u30 30),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u49 Z2526 49),Z3885⟩,⟨⟨(R u45 Z628 45),(R Z5193 u20 20),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1862,(R (R Z7301 u16 16) u80 80),Z1862,Z1862⟩,(R u56 Z2843 56),Z4212⟩,⟨⟨(R Z1065 u23 23),(R (R Z5376 u20 20) u32 32),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u102 Z2079 102),Z7468,(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z3260,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4745 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1119 u30 30),Z5459,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2178,Z7612,Z2178,Z2178⟩,Z3375⟩,⟨⟨(R u1 Z207 1),(R (R Z4914 u12 12) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1341,(R Z6068 u30 30),Z1341,Z1341⟩,(R u62 (R u45 Z2335 45) 62),Z3722⟩,⟨⟨(R u65 Z434 65),(R Z5067 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1672 u80 80) u92 92),Z6939,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,(R u113 Z2605 113),(R (R Z4060 u12 12) u20 20)⟩,⟨⟨(R Z772 u80 80),(R Z5240 u26 26),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1972 102),(R (R Z7341 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u62 (R u60 Z2947 60) 62),(R Z4296 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R Z5601 u26 26),Z1146,Z1146⟩,⟨(R u107 Z2228 107),(R Z7769 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3463⟩,⟨⟨(R u102 Z277 102),(R (R Z4941 u12 12) u20 20),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1466,Z6342,Z1466,Z1466⟩,(R Z2457 u16 16),Z3827⟩,⟨⟨Z501,(R Z5097 u78 78),Z501,Z501⟩,⟨(R u102 Z1768 102),(R Z7007 u30 30),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u49 Z2688 49),(R Z4096 u12 12)⟩,⟨⟨Z922,Z5280,Z922,Z922⟩,⟨(R u102 Z1994 102),(R (R Z7374 u16 16) u80 80),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u60 (R u28 Z3067 28) 60),(R Z4444 u26 26)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4812,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1192 87),(R Z5642 u26 26),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7789 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3531⟩,⟨⟨Z331,(R (R Z4984 u12 12) u26 26),Z331,Z331⟩,⟨Z1513,(R (R Z6767 u16 16) u80 80),Z1513,Z1513⟩,(R u113 Z2512 113),Z3873⟩,⟨⟨(R u107 Z556 107),(R (R Z5151 u32 32) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1819 107),(R Z7142 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4152 u32 32) u78 78)⟩,⟨⟨Z1022,(R (R Z5345 u20 20) u26 26),Z1022,Z1022⟩,⟨Z2054,(R Z7414 u30 30),Z2054,Z2054⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64),Z4536⟩⟩,⟨⟨⟨Z182,(R Z4867 u32 32),Z182,Z182⟩,⟨Z1239,(R Z5754 u32 32),Z1239,Z1239⟩,(R u45 Z2311 45),Z3656⟩,⟨⟨Z365,(R Z5023 u12 12),Z365,Z365⟩,⟨(R u27 Z1585 27),(R Z6900 u64 64),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u113 Z2549 113),(R Z3976 u12 12)⟩,⟨⟨(R u109 Z660 109),(R Z5199 u20 20),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1875,(R (R (R Z7311 u16 16) u30 30) u80 80),Z1875,Z1875⟩,(R u56 Z2850 56),Z4228⟩,⟨⟨(R u87 Z1072 87),(R Z5385 u20 20),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u102 Z2086 102),(R Z7531 u30 30),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z3300,Z4656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R Z5411 u20 20),Z1095,Z1095⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7536 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z187,Z4888,Z187,Z187⟩,⟨(R u27 Z1267 27),(R Z5769 u32 32),(R u27 Z1267 27),(R u27 Z1267 27)⟩,(R u109 Z2322 109),Z3683⟩,⟨⟨Z386,(R Z5041 u12 12),Z386,Z386⟩,⟨Z1602,(R (R Z6919 u16 16) u80 80),Z1602,Z1602⟩,(R u113 Z2554 113),Z4006⟩,⟨⟨(R Z693 u16 16),(R Z5209 u26 26),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1887,(R (R Z7328 u16 16) u80 80),Z1887,Z1887⟩,(R (R u56 Z2862 56) u64 64),(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4757 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1130,(R Z5468 u32 32),Z1130,Z1130⟩,⟨Z2204,(R Z7654 u30 30),Z2204,Z2204⟩,Z3399⟩,⟨⟨(R u65 Z231 65),(R Z4922 u12 12),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1352,(R (R Z6242 u16 16) u80 80),Z1352,Z1352⟩,(R u109 (R u102 Z2360 102) 109),Z3758⟩,⟨⟨Z455,(R (R (R Z5078 u20 20) u32 32) u78 78),Z455,Z455⟩,⟨(R (R Z1677 u80 80) u92 92),Z6967,(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,Z2628,(R (R Z4070 u12 12) u26 26)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5259,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1982 102),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2982,Z4346⟩⟩,⟨⟨⟨Z87,(R (R Z4786 u20 20) u26 26),Z87,Z87⟩,⟨(R u87 Z1178 87),(R (R Z5610 u26 26) u32 32),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2235 107),(R Z7774 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3489⟩,⟨⟨(R u102 Z292 102),(R (R Z4953 u12 12) u26 26),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1497,(R Z6460 u30 30),Z1497,Z1497⟩,Z2482,Z3832⟩,⟨⟨(R Z510 u78 78),(R (R Z5120 u26 26) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u102 Z1775 102),(R (R Z7062 u16 16) u80 80),(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R u113 Z2713 113),(R Z4118 u12 12)⟩,⟨⟨Z930,Z5306,Z930,Z930⟩,⟨Z2018,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2018,Z2018⟩,(R u62 (R u45 Z3115 45) 62),(R Z4466 u26 26)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4833 u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1198 87),(R Z5712 u32 32),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2273 107),(R (R Z7796 u30 30) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3613⟩,⟨⟨(R u87 Z336 87),(R Z5003 u12 12),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1518,Z6786,Z1518,Z1518⟩,(R u113 Z2517 113),Z3878⟩,⟨⟨(R Z613 u80 80),(R Z5160 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1840,(R Z7229 u30 30),Z1840,Z1840⟩,(R u87 Z2828 87),(R Z4168 u78 78)⟩,⟨⟨(R Z1036 u92 92),(R Z5364 u20 20),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u56 Z2059 56),(R Z7454 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R Z3234 u59 59) u64 64),(R Z4566 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4735 u12 12) u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R Z5436 u26 26),Z1101,Z1101⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7597 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3325⟩,⟨⟨Z191,(R (R Z4904 u12 12) u78 78),Z191,Z191⟩,⟨(R Z1302 u91 91),Z5802,(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u109 Z2326 109),Z3708⟩,⟨⟨(R Z400 u80 80),(R (R Z5057 u20 20) u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u87 Z1612 87),(R (R Z6925 u16 16) u80 80),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2558 113),Z4016⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5215,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u45 Z1904 45),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2916 u59 59),(R (R Z4276 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4762 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1139,Z5488,Z1139,Z1139⟩,⟨(R u43 Z2214 43),(R Z7658 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3452⟩,⟨⟨Z247,(R Z4928 u12 12),Z247,Z247⟩,⟨(R Z1356 u92 92),(R (R (R Z6258 u16 16) u30 30) u80 80),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3762⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z5087 u20 20) u78 78),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6981 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2664,(R Z4078 u12 12)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5267,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1986 102),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R (R Z2995 u124 124) u126 126),(R Z4425 u26 26)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4793 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1183 87),(R Z5618 u26 26),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2240 107),(R Z7779 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3500⟩,⟨⟨Z309,(R Z4959 u12 12),Z309,Z309⟩,⟨Z1503,(R (R Z6715 u16 16) u80 80),Z1503,Z1503⟩,(R u49 Z2505 49),Z3859⟩,⟨⟨(R u43 Z530 43),(R (R Z5138 u32 32) u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u43 Z1789 43),(R Z7086 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2726 113),(R (R Z4128 u20 20) u78 78)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5320 u20 20),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2032,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2032,Z2032⟩,(R u109 Z3147 109),(R Z4515 u32 32)⟩⟩,⟨⟨⟨Z174,Z4853,Z174,Z174⟩,⟨(R u87 Z1228 87),Z5720,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u45 Z2300 45),(R Z7842 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3637⟩,⟨⟨(R u87 Z346 87),(R Z5011 u12 12),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1556,(R Z6849 u30 30),Z1556,Z1556⟩,(R u113 Z2521 113),Z3882⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5178 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1856,(R (R Z7294 u16 16) u80 80),Z1856,Z1856⟩,(R u87 Z2833 87),(R Z4192 u20 20)⟩,⟨⟨(R Z1040 u92 92),(R Z5372 u20 20),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u56 Z2069 56),(R Z7458 u30 30),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3239,(R Z4571 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4741 u12 12) u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z5455,Z1108,Z1108⟩,⟨Z2155,(R Z7601 u30 30),Z2155,Z2155⟩,Z3353⟩,⟨⟨(R u1 Z200 1),(R (R Z4910 u12 12) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1338,Z5842,Z1338,Z1338⟩,(R u45 Z2330 45),Z3716⟩,⟨⟨(R Z404 u80 80),(R (R Z5063 u32 32) u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1655,Z6933,Z1655,Z1655⟩,(R u113 Z2602 113),Z4048⟩,⟨⟨(R Z748 u16 16),(R Z5236 u26 26),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z7338 u16 16) u80 80),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u113 Z2937 113),(R Z4293 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4771 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,Z5502,Z1143,Z1143⟩,⟨(R (R u43 Z2225 43) u59 59),Z7678,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3458⟩,⟨⟨Z261,(R Z4936 u12 12),Z261,Z261⟩,⟨(R u28 (R u27 Z1362 27) 28),(R Z6314 u30 30),(R u28 (R u27 Z1362 27) 28),(R u28 (R u27 Z1362 27) 28)⟩,(R u109 (R u107 Z2421 107) 109),Z3773⟩,⟨⟨Z495,(R Z5093 u78 78),Z495,Z495⟩,⟨Z1731,(R Z7004 u30 30),Z1731,Z1731⟩,(R (R Z2679 u120 120) u124 124),(R (R Z4084 u12 12) u32 32)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5272 u32 32),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u102 Z1991 102),(R (R Z7371 u16 16) u80 80),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R u107 Z3037 107),(R (R Z4429 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4803 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1187 87),(R Z5632 u26 26),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2244 43),(R (R Z7786 u30 30) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3521⟩,⟨⟨Z328,(R (R Z4980 u12 12) u26 26),Z328,Z328⟩,⟨Z1507,(R (R Z6732 u16 16) u80 80),Z1507,Z1507⟩,(R u113 Z2509 113),Z3863⟩,⟨⟨(R u107 Z545 107),(R Z5143 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u43 Z1804 43),(R Z7139 u30 30),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u62 (R u56 Z2749 56) 62),(R (R Z4140 u26 26) u78 78)⟩,⟨⟨Z1016,(R (R Z5341 u20 20) u26 26),Z1016,Z1016⟩,⟨Z2046,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2046,Z2046⟩,(R (R u62 Z3179 62) u64 64),Z4530⟩⟩,⟨⟨⟨Z179,(R Z4861 u32 32),Z179,Z179⟩,⟨(R u87 Z1233 87),Z5738,(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u45 Z2308 45),Z3652⟩,⟨⟨Z356,(R (R Z5016 u12 12) u32 32),Z356,Z356⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z6853 u30 30),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(R u49 Z2529 49),Z3886⟩,⟨⟨(R u45 Z634 45),(R (R Z5195 u20 20) u26 26),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1863,(R (R Z7302 u16 16) u80 80),Z1863,Z1863⟩,(R u56 Z2844 56),(R Z4214 u32 32)⟩,⟨⟨(R Z1068 u23 23),(R (R Z5377 u20 20) u32 32),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2080,Z7469,Z2080,Z2080⟩,Z3261,Z4600⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4746 u12 12),Z35,Z35⟩,⟨(R Z1121 u30 30),Z5463,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2197,Z7613,Z2197,Z2197⟩,Z3385⟩,⟨⟨(R u65 Z221 65),(R (R Z4915 u12 12) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1342,(R Z6100 u64 64),Z1342,Z1342⟩,(R u45 Z2336 45),Z3733⟩,⟨⟨(R u65 Z437 65),(R Z5068 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1673 u92 92),Z6942,(R Z1673 u92 92),(R Z1673 u92 92)⟩,(R u113 Z2613 113),(R Z4061 u12 12)⟩,⟨⟨(R Z773 u80 80),(R Z5241 u26 26),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1973 102),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u62 Z2952 62),(R Z4318 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R Z5602 u26 26),Z1147,Z1147⟩,⟨(R u107 Z2229 107),(R Z7770 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3464⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4942 u12 12) u20 20) u32 32),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1477,(R Z6348 u64 64),Z1477,Z1477⟩,(R (R Z2458 u16 16) u64 64),Z3828⟩,⟨⟨Z505,(R Z5101 u78 78),Z505,Z505⟩,⟨(R u102 Z1770 102),(R (R Z7008 u30 30) u64 64),(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R u49 Z2694 49),(R Z4098 u12 12)⟩,⟨⟨Z923,Z5284,Z923,Z923⟩,⟨(R u102 Z1995 102),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z4446 u26 26)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4827 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1193 87),(R Z5646 u26 26),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7790 u30 30) u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3589⟩,⟨⟨(R u87 Z332 87),(R (R Z4985 u12 12) u26 26),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1514,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1514,Z1514⟩,(R u113 Z2513 113),Z3874⟩,⟨⟨(R Z559 u91 91),(R (R Z5152 u32 32) u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u107 Z1828 107),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2787,(R Z4154 u78 78)⟩,⟨⟨Z1027,(R (R Z5346 u20 20) u26 26),Z1027,Z1027⟩,⟨(R u56 Z2055 56),Z7419,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u62 (R Z3183 u30 30) 62),Z4552⟩⟩,⟨⟨⟨Z183,Z4869,Z183,Z183⟩,⟨Z1241,(R Z5755 u32 32),Z1241,Z1241⟩,(R u45 Z2312 45),Z3658⟩,⟨⟨Z366,(R Z5024 u12 12),Z366,Z366⟩,⟨Z1588,(R (R Z6901 u16 16) u80 80),Z1588,Z1588⟩,(R u113 Z2550 113),(R Z3980 u78 78)⟩,⟨⟨(R u109 Z663 109),(R Z5201 u20 20),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1879,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1879,Z1879⟩,(R u56 Z2852 56),Z4230⟩,⟨⟨Z1076,(R Z5397 u20 20),Z1076,Z1076⟩,⟨(R u102 Z2088 102),(R Z7532 u30 30),(R u102 Z2088 102),(R u102 Z2088 102)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126),Z4672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1096,(R Z5432 u26 26),Z1096,Z1096⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7537 u30 30),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3319⟩,⟨⟨Z188,Z4889,Z188,Z188⟩,⟨Z1286,(R Z5774 u32 32),Z1286,Z1286⟩,(R u109 Z2323 109),Z3684⟩,⟨⟨Z389,(R Z5042 u12 12),Z389,Z389⟩,⟨(R u87 Z1606 87),(R (R Z6920 u16 16) u80 80),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2555 113),Z4008⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5211,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1888,(R (R Z7330 u16 16) u80 80),Z1888,Z1888⟩,(R (R u56 Z2864 56) u64 64),(R Z4256 u20 20)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4758 u32 32) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1131,Z5475,Z1131,Z1131⟩,⟨Z2205,(R Z7655 u30 30),Z2205,Z2205⟩,Z3415⟩,⟨⟨(R u65 Z232 65),(R (R Z4924 u12 12) u26 26),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,(R (R Z6244 u16 16) u80 80),Z1353,Z1353⟩,(R u45 (R u43 Z2383 43) 45),Z3759⟩,⟨⟨Z459,(R (R Z5079 u20 20) u78 78),Z459,Z459⟩,⟨Z1678,(R Z6973 u30 30),Z1678,Z1678⟩,(R u60 (R u56 Z2633 56) 60),(R (R Z4071 u12 12) u26 26)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5261,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1983 102),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u102 Z1983 102),(R u102 Z1983 102)⟩,Z2992,Z4348⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4788 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1180 87),(R (R Z5611 u26 26) u32 32),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z2236 107),(R (R Z7775 u30 30) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3495⟩,⟨⟨(R Z294 u78 78),(R Z4955 u12 12),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1498,Z6466,Z1498,Z1498⟩,(R Z2483 u80 80),Z3837⟩,⟨⟨(R Z511 u78 78),(R (R Z5121 u26 26) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1777,(R (R Z7066 u16 16) u80 80),Z1777,Z1777⟩,(R u113 Z2714 113),(R Z4120 u12 12)⟩,⟨⟨Z931,(R (R Z5314 u20 20) u26 26),Z931,Z931⟩,⟨Z2020,(R (R Z7388 u16 16) u80 80),Z2020,Z2020⟩,(R u45 Z3121 45),(R Z4468 u26 26)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4837 u26 26),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u87 Z1199 87),(R Z5716 u32 32),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2275 107),(R Z7817 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3620⟩,⟨⟨(R u87 Z340 87),(R Z5005 u12 12),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1546,(R Z6797 u30 30),Z1546,Z1546⟩,(R u113 Z2518 113),Z3879⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5164 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1849,(R Z7258 u30 30),Z1849,Z1849⟩,(R u87 Z2829 87),(R Z4172 u78 78)⟩,⟨⟨(R Z1037 u92 92),(R Z5366 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u56 Z2066 56),(R Z7455 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R Z3236 u59 59) u64 64),(R Z4568 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4736 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,(R Z5437 u26 26),Z1102,Z1102⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7598 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3337⟩,⟨⟨Z192,(R (R (R Z4905 u12 12) u20 20) u78 78),Z192,Z192⟩,⟨(R Z1304 u91 91),Z5806,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u109 Z2327 109),Z3710⟩,⟨⟨(R Z401 u80 80),(R Z5058 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u87 Z1613 87),(R (R Z6928 u16 16) u80 80),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2578 49),Z4026⟩,⟨⟨Z724,Z5216,Z724,Z724⟩,⟨(R u45 Z1905 45),(R (R Z7335 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2921 113),(R Z4288 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4763 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,Z5493,Z1140,Z1140⟩,⟨(R u43 Z2216 43),(R (R Z7659 u30 30) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3454⟩,⟨⟨Z249,(R Z4930 u12 12),Z249,Z249⟩,⟨(R Z1357 u92 92),(R (R (R Z6260 u16 16) u30 30) u80 80),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 (R u107 Z2409 107) 109),Z3763⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z5089 u26 26) u78 78),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7001 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2670,(R Z4079 u12 12)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5268 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1988 102),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R Z2996 u124 124),(R Z4426 u26 26)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4798 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1184 87),(R Z5619 u26 26),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2241 107),(R Z7782 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3505⟩,⟨⟨Z315,(R Z4960 u12 12),Z315,Z315⟩,⟨Z1504,(R Z6722 u30 30),Z1504,Z1504⟩,(R u113 Z2506 113),Z3860⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5139 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u43 Z1792 43),(R Z7098 u30 30),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2734,(R Z4130 u78 78)⟩,⟨⟨(R u87 Z968 87),(R Z5321 u20 20),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2041,(R (R Z7392 u16 16) u80 80),Z2041,Z2041⟩,(R u109 Z3150 109),(R Z4516 u32 32)⟩⟩,⟨⟨⟨Z175,Z4854,Z175,Z175⟩,⟨(R u87 Z1229 87),Z5724,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 Z2301 45),(R Z7848 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3639⟩,⟨⟨Z348,(R (R Z5012 u12 12) u32 32),Z348,Z348⟩,⟨(R (R Z1568 u78 78) u126 126),(R Z6850 u30 30),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,Z2522,Z3883⟩,⟨⟨Z618,(R Z5182 u78 78),Z618,Z618⟩,⟨Z1858,(R (R Z7295 u16 16) u80 80),Z1858,Z1858⟩,(R Z2834 u120 120),(R Z4204 u26 26)⟩,⟨⟨(R Z1041 u92 92),(R (R Z5373 u20 20) u32 32),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z2076 102),(R Z7459 u30 30),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z3241,(R Z4572 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4742 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1111,Z5457,Z1111,Z1111⟩,⟨Z2175,(R Z7602 u30 30),Z2175,Z2175⟩,Z3357⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4911 u12 12) u32 32) u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1339,Z5856,Z1339,Z1339⟩,(R u62 (R u45 Z2332 45) 62),Z3718⟩,⟨⟨(R Z405 u80 80),(R Z5064 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1660,Z6934,Z1660,Z1660⟩,(R u113 Z2603 113),(R (R Z4052 u12 12) u78 78)⟩,⟨⟨(R Z749 u16 16),(R (R Z5237 u26 26) u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z7339 u16 16) u80 80),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2942,(R Z4294 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,(R (R Z5598 u26 26) u32 32),Z1144,Z1144⟩,⟨(R u107 Z2226 107),(R Z7698 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3460⟩,⟨⟨(R Z270 u38 38),(R (R Z4937 u12 12) u20 20),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u28 (R u27 Z1365 27) 28),(R Z6316 u30 30),(R u28 (R u27 Z1365 27) 28),(R u28 (R u27 Z1365 27) 28)⟩,Z2435,Z3823⟩,⟨⟨Z499,(R Z5095 u78 78),Z499,Z499⟩,⟨(R Z1754 u38 38),(R Z7005 u30 30),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R (R Z2680 u120 120) u124 124),(R Z4086 u12 12)⟩,⟨⟨Z920,Z5278,Z920,Z920⟩,⟨(R u102 Z1992 102),(R (R Z7372 u16 16) u80 80),(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R u107 Z3042 107),(R (R Z4430 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4806,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1188 87),(R Z5637 u26 26),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7787 u30 30),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3524⟩,⟨⟨(R u87 Z329 87),(R (R (R Z4981 u12 12) u26 26) u32 32),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1509,(R Z6739 u30 30),Z1509,Z1509⟩,(R u113 Z2510 113),Z3866⟩,⟨⟨(R u107 Z547 107),(R Z5147 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1807,(R Z7140 u30 30),Z1807,Z1807⟩,(R u102 Z2770 102),(R Z4148 u78 78)⟩,⟨⟨Z1018,(R (R (R Z5342 u20 20) u26 26) u32 32),Z1018,Z1018⟩,⟨Z2048,(R Z7402 u30 30),Z2048,Z2048⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64),Z4532⟩⟩,⟨⟨⟨Z180,(R Z4862 u32 32),Z180,Z180⟩,⟨(R u87 Z1235 87),Z5742,(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u45 Z2309 45),Z3653⟩,⟨⟨Z359,(R (R Z5020 u12 12) u32 32),Z359,Z359⟩,⟨Z1572,(R (R Z6885 u16 16) u80 80),Z1572,Z1572⟩,(R u49 Z2530 49),(R Z3898 u12 12)⟩,⟨⟨(R u109 Z657 109),(R Z5197 u20 20),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1867,(R (R Z7303 u16 16) u80 80),Z1867,Z1867⟩,(R u56 Z2846 56),(R Z4216 u32 32)⟩,⟨⟨(R u87 Z1070 87),(R (R Z5381 u20 20) u32 32),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2082,(R Z7492 u30 30),Z2082,Z2082⟩,Z3262,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4750 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R Z5464 u32 32),Z1124,Z1124⟩,⟨Z2201,Z7625,Z2201,Z2201⟩,Z3392⟩,⟨⟨(R u65 Z225 65),(R (R Z4916 u12 12) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1343,Z6174,Z1343,Z1343⟩,(R u62 (R u45 Z2339 45) 62),Z3735⟩,⟨⟨(R u65 Z440 65),(R (R Z5073 u20 20) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z6950 u30 30),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,(R u113 Z2614 113),(R Z4062 u12 12)⟩,⟨⟨(R Z774 u80 80),(R Z5242 u26 26),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1975 102),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u62 (R u60 Z2957 60) 62),Z4326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4779,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1175 87),(R Z5603 u26 26),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z2230 107),(R Z7771 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3465⟩,⟨⟨Z285,(R (R Z4946 u12 12) u20 20),Z285,Z285⟩,⟨(R Z1489 u30 30),(R Z6416 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R (R Z2459 u16 16) u64 64),Z3829⟩,⟨⟨(R Z506 u78 78),(R (R Z5116 u26 26) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1771,(R (R Z7056 u16 16) u80 80),Z1771,Z1771⟩,(R u49 Z2700 49),(R Z4100 u12 12)⟩,⟨⟨Z924,Z5292,Z924,Z924⟩,⟨Z2006,(R (R Z7377 u16 16) u80 80),Z2006,Z2006⟩,Z3105,(R Z4448 u26 26)⟩⟩,⟨⟨⟨Z139,(R (R Z4828 u26 26) u32 32),Z139,Z139⟩,⟨(R u87 Z1194 87),(R Z5708 u32 32),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2269 107),(R Z7791 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3591⟩,⟨⟨Z333,(R (R Z4986 u12 12) u26 26),Z333,Z333⟩,⟨Z1515,(R (R Z6771 u16 16) u80 80),Z1515,Z1515⟩,(R u113 Z2514 113),Z3875⟩,⟨⟨Z593,(R (R Z5156 u32 32) u78 78),Z593,Z593⟩,⟨Z1833,(R Z7193 u30 30),Z1833,Z1833⟩,(R u56 Z2793 56),(R Z4156 u78 78)⟩,⟨⟨Z1028,(R (R Z5347 u20 20) u26 26),Z1028,Z1028⟩,⟨Z2056,(R Z7425 u30 30),Z2056,Z2056⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z4554 u32 32)⟩⟩,⟨⟨⟨Z184,Z4870,Z184,Z184⟩,⟨Z1244,(R Z5756 u32 32),Z1244,Z1244⟩,(R u109 Z2315 109),Z3665⟩,⟨⟨(R Z377 u16 16),(R Z5028 u12 12),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1591 27),Z6905,(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2551 113),Z3984⟩,⟨⟨(R u109 Z664 109),(R Z5202 u20 20),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1884,(R (R Z7320 u16 16) u80 80),Z1884,Z1884⟩,(R u56 Z2853 56),Z4232⟩,⟨⟨(R u87 Z1082 87),(R Z5402 u20 20),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z2090 102),(R Z7533 u30 30),(R u102 Z2090 102),(R u102 Z2090 102)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126),Z4674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23362 ok23362)
