import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s19596 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 139653010145376) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130303739125901) (lf 8781695104366632828964) (lf 130303739125901) (lf 130303739125901)) (lf 8120901705) (lf 2089211)) (node (node (lf 11543879818) (lf 8560027915313891016712) (lf 11543879818) (lf 11543879818)) (lf 136902151184537) (lf 1990891) (lf 3440961)) (node (node (lf 101715631349897) (lf 11409653802) (lf 101715631349897) (lf 101715631349897)) (lf 125908377215173) (lf 16040960235) (lf 3506557)) (node (node (lf 57727112241189) (lf 792724804620124198) (lf 57727112241189) (lf 57727112241189)) (lf 1712209) (lf 1085498367919390896) (lf 8855337962174994251806))) (node (node (node (lf 10000375941) (lf 1004393985495842824) (lf 10000375941) (lf 10000375941)) (node (lf 7449485355) (lf 96768432144426) (lf 7449485355) (lf 7449485355)) (lf 614427) (lf 9335178535360133824700)) (node (node (lf 5436219407) (lf 104462731952136) (lf 5436219407) (lf 5436219407)) (lf 1126004373065187498) (lf 15906676901) (lf 3359055)) (node (node (lf 1269899) (lf 1062952875548573756) (lf 1269899) (lf 1269899)) (lf 99135164195684672269221896) (lf 139104127639725) (lf 9371657641756916432920)) (node (node (lf 57728185999369) (lf 828759099197292592) (lf 57728185999369) (lf 57728185999369)) (lf 123709085573321) (lf 139104933028069) (lf 109962437656616))) (node (node (node (lf 13356032135) (lf 14161510460) (lf 13356032135) (lf 13356032135)) (node (lf 7449600015) (lf 103366441533496) (lf 7449600015) (lf 7449600015)) (lf 15101305045) (lf 3514795)) (node (node (lf 83572884127876) (lf 765693309909024788) (lf 83572884127876) (lf 83572884127876)) (lf 8523358271) (lf 9076870068535266164902) (lf 3440993)) (node (node (lf 8191210140627843104918) (lf 936836692953399310) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8560262142083443769480) (lf 8523735143) (lf 136349643374616)) (node (node (lf 101716705222793) (lf 12751994942) (lf 101716705222793) (lf 101716705222793)) (lf 12544308436063486623764) (lf 16712130791) (lf 2031736))) (node (node (node (lf 900803497552822404) (lf 6051171642093026263048) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751766697) (lf 134156391448686) (lf 106114751766697) (lf 106114751766697)) (lf 193520556818512) (lf 3490077)) (node (node (lf 711652314142883974) (lf 129753110642796) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115691421857) (lf 136905372803301) (lf 3457393)) (node (node (lf 94569275629700) (lf 93468420816916) (lf 94569275629700) (lf 94569275629700)) (lf 1695823) (lf 62129722695729) (lf 109961766567966)) (node (node (lf 33538393350187) (lf 6494019616045590200356) (lf 33538393350187) (lf 33538393350187)) (lf 2023641) (lf 136904835801273) (lf 136353669906516)))) (node (node (node (node (lf 1138823) (lf 9150485886046581620800) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 6789194543922755797030) (lf 130304007577741) (lf 130304007577741)) (lf 14564368585) (lf 68727329366077)) (node (node (lf 122887) (lf 6789149491433807593480) (lf 122887) (lf 122887)) (lf 136351858360472) (lf 7047258181) (lf 3547567)) (node (node (lf 6789122479188201341064) (lf 882802293383659568) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 125357748953220) (lf 16846282987) (lf 3408255)) (node (node (lf 31338833174537) (lf 1071947981517602854) (lf 31338833174537) (lf 31338833174537)) (lf 663631) (lf 16443662515) (lf 9298086841542593069086))) (node (node (node (lf 13221666949) (lf 116008409989140) (lf 13221666949) (lf 13221666949)) (node (lf 4228259855) (lf 130853293113386) (lf 4228259855) (lf 4228259855)) (lf 1810643) (lf 14093884496544902398014)) (node (node (lf 1225023082331226120) (lf 8781695088973470040072) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 1126004372394033306) (lf 7449944167) (lf 3539279)) (node (node (lf 19059408922) (lf 1062957273595084868) (lf 19059408922) (lf 19059408922)) (lf 110514274869385) (lf 139104127590573) (lf 1245208)) (node (node (lf 128104447402149) (lf 1044931881311469616) (lf 128104447402149) (lf 128104447402149)) (lf 123159329751240) (lf 1135043461982863588) (lf 9298023796645367906344))) (node (node (node (lf 2751668233) (lf 14161576004) (lf 2751668233) (lf 2751668233)) (node (lf 7583703085) (lf 104466221613116) (lf 7583703085) (lf 7583703085)) (lf 794719) (lf 3440913)) (node (node (lf 116558434312324) (lf 1098959682335047700) (lf 116558434312324) (lf 116558434312324)) (lf 17114341567) (lf 66528037642281) (lf 3539297)) (node (node (lf 123705863954585) (lf 7010501416418004992014) (lf 123705863954585) (lf 123705863954585)) (lf 876619) (lf 140203907735783) (lf 9150485864056349065240)) (node (node (lf 6789194545579406164104) (lf 1098992669026058320) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9003002018649834406036) (lf 2039929) (lf 131954281152576))) (node (node (node (lf 9597722763) (lf 81372987424776) (lf 9597722763) (lf 9597722763)) (lf 105564995944616) (lf 8302034753247350751392) (lf 3440927)) (node (node (lf 10330573011789929414664) (lf 792723703766319140) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106115557171361) (lf 128108474212521) (lf 3195253)) (node (node (lf 125355869642884) (lf 103364025614356) (lf 125355869642884) (lf 125355869642884)) (lf 100949364644900102929432590) (lf 13577312605488242360368) (lf 131951999451166)) (node (node (lf 59927477723179) (lf 93469494558756) (lf 59927477723179) (lf 59927477723179)) (lf 2023647) (lf 9187586568371679461560) (lf 139653010145376)))) (node (node (node (node (lf 1089541) (lf 8855446067257749012544) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 101166210285606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16711950553) (lf 1711436585663037500)) (node (node (lf 43432789794827) (lf 93467615510536) (lf 43432789794827) (lf 43432789794827)) (lf 16845889725) (lf 7315693605) (lf 3342661)) (node (node (lf 7969822190145161576584) (lf 1071953477733564464) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 13893181639) (lf 9224444023324234301610) (lf 3539327)) (node (node (lf 26940786647049) (lf 828755800662409258) (lf 26940786647049) (lf 26940786647049)) (lf 7583965257) (lf 2007157) (lf 9372080983420424912926))) (node (node (node (lf 2617319431) (lf 1826976) (lf 2617319431) (lf 2617319431)) (node (lf 2886000655) (lf 8707709976285125509168) (lf 2886000655) (lf 2886000655)) (lf 1826971) (lf 140204310388927)) (node (node (lf 12013707411) (lf 87970460827662) (lf 12013707411) (lf 12013707411)) (lf 8389107757) (lf 16577798375) (lf 3473749)) (node (node (lf 10551960982613777399830) (lf 1099008060846669932) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 128107668906181) (lf 1135037413930598572) (lf 123155503644696)) (node (node (lf 128105521160359) (lf 11812470832) (lf 128105521160359) (lf 128105521160359)) (lf 696403) (lf 1135043461982748884) (lf 105564659515436))) (node (node (node (lf 79791760605869319544422404) (lf 738667313829806088) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 532529) (lf 129754989428796) (lf 532529) (lf 532529)) (lf 1843423) (lf 3408153)) (node (node (lf 1677910023) (lf 93469226926122) (lf 1677910023) (lf 1677910023)) (lf 1581121) (lf 108807456308923179341512744) (lf 3178857)) (node (node (lf 123156108132504) (lf 101164599672846) (lf 123156108132504) (lf 123156108132504)) (lf 128656686538890) (lf 1080995317913796814) (lf 92369580261406)) (node (node (lf 8560118009301034123400) (lf 15973220462) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 974937) (lf 13872496543863466164280) (lf 131954818023496))) (node (node (node (lf 10403045515) (lf 792721504474628104) (lf 10403045515) (lf 10403045515)) (lf 16308920467) (lf 843877) (lf 3309861)) (node (node (lf 88520954929301) (lf 11007000612) (lf 88520954929301) (lf 88520954929301)) (lf 869299194305118384) (lf 136904835670185) (lf 3506553)) (node (node (lf 15436415143) (lf 747687708834709540) (lf 15436415143) (lf 15436415143)) (lf 131405666967695) (lf 132507192074449) (lf 109961766567966)) (node (node (lf 59927477723173) (lf 8707655926492527198244) (lf 59927477723173) (lf 59927477723173)) (lf 9076798002143725928598) (lf 8523833459) (lf 138555109113976)))) (node (node (node (node (lf 9463472261) (lf 8855446071655795523656) (lf 9463472261) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 127554489745446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16711884953) (lf 1139548161054703836)) (node (node (lf 113260302033034) (lf 8560117987306438590472) (lf 113260302033034) (lf 113260302033034)) (lf 12819194011) (lf 15638241477) (lf 3375437)) (node (node (lf 10671579283) (lf 12349177912) (lf 10671579283) (lf 10671579283)) (lf 13893165191) (lf 8389500973) (lf 7379409281792660979736)) (node (node (lf 57727112224777) (lf 1062942981286101034) (lf 57727112224777) (lf 57727112224777)) (lf 925777) (lf 13724936103172250681444) (lf 113260972589096))) (node (node (node (lf 10134610055) (lf 1004399485067329574) (lf 10134610055) (lf 10134610055)) (node (lf 7449436175) (lf 114361021104176) (lf 7449436175) (lf 7449436175)) (lf 2056395) (lf 1148553160883421374)) (node (node (lf 1677893637) (lf 936826797214531598) (lf 1677893637) (lf 1677893637)) (lf 139101174472877) (lf 16040911047) (lf 3391835)) (node (node (lf 88521357615247) (lf 747685508603494414) (lf 88521357615247) (lf 88521357615247)) (lf 8560262142083443769540) (lf 7584211023) (lf 139648178307096)) (node (node (lf 128104984289445) (lf 1062952876890751036) (lf 128104984289445) (lf 128104984289445)) (lf 1744981) (lf 8523800691) (lf 1687630))) (node (node (node (lf 110511187370117) (lf 828739306377379848) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477613) (lf 130855037943876) (lf 4362477613) (lf 4362477613)) (lf 1843297) (lf 3375389)) (node (node (lf 10671562903) (lf 104464343203902) (lf 10671562903) (lf 10671562903)) (lf 1441187619047669808) (lf 136905372803303) (lf 3178861)) (node (node (lf 1315106069726691365) (lf 765699907515662356) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 182524299526212) (lf 1974385) (lf 9150341752166807830558)) (node (node (lf 15772000427) (lf 7010510435711887654948) (lf 15772000427) (lf 15772000427)) (lf 581655) (lf 136905775554745) (lf 136353267253326))) (node (node (node (lf 13624500363) (lf 1098966279136378888) (lf 13624500363) (lf 13624500363)) (lf 66524816023577) (lf 1925349) (lf 3457327)) (node (node (lf 101715094462601) (lf 828755799320231978) (lf 101715094462601) (lf 101715094462601)) (lf 1613893) (lf 9150634525732254580904) (lf 3391869)) (node (node (lf 1384489) (lf 936838893184614436) (lf 1384489) (lf 1384489)) (lf 8191291231262545068174) (lf 132507057856689) (lf 136350046027806)) (node (node (lf 130304007577771) (lf 8707709969688055742500) (lf 130304007577771) (lf 130304007577771)) (lf 5973385241) (lf 16980599019) (lf 123158724870216))))) (node (node (node (node (node (lf 1106053) (lf 138555109113976) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 127554355527716) (lf 103915728511141) (lf 103915728511141)) (lf 5973286937) (lf 2056435)) (node (node (lf 94567463469188) (lf 8781388844198808289288) (lf 94567463469188) (lf 94567463469188)) (lf 136901614182553) (lf 133056612319460) (lf 3473729)) (node (node (lf 119307817394313) (lf 828759097855115312) (lf 119307817394313) (lf 119307817394313)) (lf 125908377182341) (lf 16846266603) (lf 3539325)) (node (node (lf 31339370061863) (lf 828753601639153702) (lf 31339370061863) (lf 31339370061863)) (lf 5436465225) (lf 1085498367650955440) (lf 9150485867354883948574))) (node (node (node (lf 11074117765) (lf 1004399483054063624) (lf 11074117765) (lf 11074117765)) (node (lf 4228259879) (lf 8707709972986590625834) (lf 4228259879) (lf 4228259879)) (lf 1007643) (lf 1139544861982818492)) (node (node (lf 5436219401) (lf 7674728314962298044424) (lf 5436219401) (lf 5436219401)) (lf 1126004373065187482) (lf 16443547845) (lf 3440975)) (node (node (lf 4093861909) (lf 1098981672567603260) (lf 4093861909) (lf 4093861909)) (lf 99135754527527676485877768) (lf 139104396091621) (lf 92369177608216)) (node (node (lf 97318121824421) (lf 846773497706807344) (lf 97318121824421) (lf 97318121824421)) (lf 132505178595529) (lf 139104933028053) (lf 123156577386536))) (node (node (node (lf 1122313) (lf 14966816828) (lf 1122313) (lf 1122313)) (node (lf 11142328850567661961230) (lf 104465953177656) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 16980386013) (lf 3293449)) (node (node (lf 954846693886673028) (lf 792714907673296916) (lf 954846693886673028) (lf 954846693886673028)) (lf 69823350956063) (lf 1908841) (lf 3473761)) (node (node (lf 8191210140627843104910) (lf 1071944681774759950) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8560262142083443753096) (lf 8523735119) (lf 138548666662936)) (node (node (lf 128105521225897) (lf 1044942876427747396) (lf 128105521225897) (lf 128105521225897)) (lf 134704470204565) (lf 17114783987) (lf 2064508))) (node (node (node (lf 900812293645844612) (lf 6493893499862860808200) (lf 900812293645844612) (lf 900812293645844612)) (lf 132503030833321) (lf 123709890896033) (lf 3522845)) (node (node (lf 1253401) (lf 130852622270574) (lf 1253401) (lf 1253401)) (lf 106115691389105) (lf 132506789388489) (lf 3482023)) (node (node (lf 125355869667493) (lf 96766955749396) (lf 125355869667493) (lf 125355869667493)) (lf 100949364644900102929465414) (lf 13577312605488510992464) (lf 113260301500446)) (node (node (lf 59926672416811) (lf 6936741473815424745508) (lf 59926672416811) (lf 59926672416811)) (lf 1777815) (lf 1121531563521933528) (lf 138552693194836)))) (node (node (node (node (lf 1204359) (lf 9298059838636526469184) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 8560081975002093977638) (lf 103915460010125) (lf 103915460010125)) (lf 16711885013) (lf 1711436586065756268)) (node (node (lf 253967) (lf 8560036922513145774088) (lf 253967) (lf 253967)) (lf 12819341491) (lf 7047258149) (lf 3178821)) (node (node (lf 7969714099905612644488) (lf 936845488912203824) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1026937276696404100) (lf 16040943819) (lf 3441023)) (node (node (lf 57728185999399) (lf 1098969579281874982) (lf 57728185999399) (lf 57728185999399)) (lf 5436465225) (lf 16577880243) (lf 9298113863140357341214))) (node (node (node (lf 13221798021) (lf 1728652) (lf 13221798021) (lf 13221798021)) (node (lf 7449600049) (lf 134151828045866) (lf 7449600049) (lf 7449600049)) (lf 1810635) (lf 14093884496544365527102)) (node (node (lf 149538950479880) (lf 127552476479496) (lf 149538950479880) (lf 149538950479880)) (lf 1548349) (lf 7986815079) (lf 3375445)) (node (node (lf 19059408916) (lf 13154484292) (lf 19059408916) (lf 19059408916)) (lf 114912455614601) (lf 1135039063399416036) (lf 105563317338136)) (node (node (lf 101716705222823) (lf 1062946279820984368) (lf 101716705222823) (lf 101716705222823)) (lf 131955422773448) (lf 1135043461982863572) (lf 8855446054063609479208))) (node (node (node (lf 4899151881) (lf 16376291444) (lf 4899151881) (lf 4899151881)) (node (lf 4362477609) (lf 107764756545596) (lf 4362477609) (lf 4362477609)) (lf 778319) (lf 3457297)) (node (node (lf 1237015) (lf 9933258772) (lf 1237015) (lf 1237015)) (lf 140200686117023) (lf 62129453998121) (lf 3162467)) (node (node (lf 123708011454623) (lf 90169483231246) (lf 123708011454623) (lf 123708011454623)) (lf 614411) (lf 132507192058063) (lf 9150593950447406153752)) (node (node (lf 8560118009301034123428) (lf 1099005863165591656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9002984002601856041108) (lf 66528440295481) (lf 136352327729216))) (node (node (node (lf 10403029131) (lf 738678308946083848) (lf 10403029131) (lf 10403029131)) (lf 131953275011240) (lf 1013431976714764448) (lf 3473695)) (node (node (lf 10330573028832560988180) (lf 828752500785348644) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 106115557105825) (lf 136905372803273) (lf 3408249)) (node (node (lf 1368103) (lf 114359142055956) (lf 1368103) (lf 1368103)) (lf 131405666967755) (lf 132507192107241) (lf 136350046027806)) (node (node (lf 33538393350181) (lf 6789194542823244169252) (lf 33538393350181) (lf 33538393350181)) (lf 2023623) (lf 1121531562716496056) (lf 136355548954736)))) (node (node (node (node (lf 1409359877) (lf 8265069196502723313736) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 103365233573926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101272217) (lf 139105067245805)) (node (node (lf 5301854223) (lf 6789194527430081380360) (lf 5301854223) (lf 5301854223)) (lf 12684976283) (lf 7852564549) (lf 3408201)) (node (node (lf 7969822190145161560200) (lf 1098975075497836592) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 15503794375) (lf 1941613) (lf 6198817661073102192664)) (node (node (lf 57727649128485) (lf 846770199171924010) (lf 57727649128485) (lf 57727649128485)) (lf 663625) (lf 68727597867123) (lf 94569274638376))) (node (node (node (lf 9597689991) (lf 1004393987374891044) (lf 9597689991) (lf 9597689991)) (node (lf 7449436199) (lf 103365904662576) (lf 7449436199) (lf 7449436199)) (lf 1728715) (lf 1148555360443678942)) (node (node (lf 12013723795) (lf 738668413609869326) (lf 12013723795) (lf 12013723795)) (lf 12953559213) (lf 15638257863) (lf 3490133)) (node (node (lf 10551960982613777399822) (lf 15838838892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 128106595131529) (lf 1135039063399366828) (lf 131951596797976)) (node (node (lf 128104447402121) (lf 1044936279357980728) (lf 128104447402121) (lf 128104447402121)) (lf 1745107) (lf 2023543) (lf 138550008840236))) (node (node (node (lf 92919001325703) (lf 747674513084563464) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583834161) (lf 130854501072956) (lf 7583834161) (lf 7583834161)) (lf 1827023) (lf 3424537)) (node (node (lf 2080563219) (lf 96767761809456) (lf 2080563219) (lf 2080563219)) (lf 11806208975238779568176) (lf 108807751456828358694338600) (lf 3211625)) (node (node (lf 123158188531870) (lf 103363622961166) (lf 123158188531870) (lf 123158188531870)) (lf 7315480645) (lf 1144046262788374734) (lf 92369580261406)) (node (node (lf 8560118009301034107016) (lf 16375873652) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 729111) (lf 13872496543863466033208) (lf 136352864600136))) (node (node (node (lf 11476787339) (lf 828750301493657608) (lf 11476787339) (lf 11476787339)) (lf 16241811602) (lf 942183) (lf 3326245)) (node (node (lf 101715094462613) (lf 792724803277946918) (lf 101715094462613) (lf 101715094462613)) (lf 869299194305118368) (lf 9150666052579048063176) (lf 3187075)) (node (node (lf 126455112851590) (lf 765702107344224292) (lf 126455112851590) (lf 126455112851590)) (lf 131405532717199) (lf 132507192074417) (lf 113260301500446)) (node (node (lf 97318390292645) (lf 96768029491236) (lf 97318390292645) (lf 97318390292645)) (lf 6510288981) (lf 8523833451) (lf 139654620758136)))) (node (node (node (node (lf 10000343173) (lf 8855446074954330406990) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488437388) (lf 134151559610406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 680011) (lf 1139548161054703804)) (node (node (lf 113260302033030) (lf 101164197019656) (lf 113260302033030) (lf 113260302033030)) (lf 16845889707) (lf 15638241445) (lf 3391821)) (node (node (lf 10671579275) (lf 855787292689154108) (lf 10671579275) (lf 10671579275)) (lf 1035941177416278150) (lf 110016824881924623630630956) (lf 8855148807692109463576)) (node (node (lf 31339370061833) (lf 1071950180540858410) (lf 31339370061833) (lf 31339370061833)) (lf 6510223433) (lf 139104933028083) (lf 131952670539816))) (node (node (node (lf 11208351879) (lf 1044957720908464176) (lf 11208351879) (lf 11208351879)) (node (lf 4228177935) (lf 127555160834096) (lf 4228177935) (lf 4228177935)) (lf 1663131) (lf 3293443)) (node (node (lf 5704458261) (lf 1062927586781134862) (lf 5704458261) (lf 5704458261)) (lf 138551351550124) (lf 16040911015) (lf 3318163)) (node (node (lf 88521357582479) (lf 765699907113009166) (lf 88521357582479) (lf 88521357582479)) (lf 7969930299079227113608) (lf 69826438324303) (lf 109961363914776)) (node (node (lf 101716168319113) (lf 1098981673909780540) (lf 101716168319113) (lf 101716168319113)) (lf 64327135043605) (lf 8523800679) (lf 1736788))) (node (node (node (lf 110512261111941) (lf 846753704886894600) (lf 110512261111941) (lf 110512261111941)) (node (lf 62126769446957) (lf 127557308317776) (lf 62126769446957) (lf 62126769446957)) (lf 1585320401457315920) (lf 3391773)) (node (node (lf 10268893319) (lf 107762878087236) (lf 10268893319) (lf 10268893319)) (lf 1441187618913452080) (lf 132506789404841) (lf 3375473)) (node (node (lf 10773348923201055662084) (lf 792721505279934484) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 182526178623562) (lf 62129856946281) (lf 94568603549726)) (node (node (lf 128654404575370) (lf 8560036937906308562980) (lf 128654404575370) (lf 128654404575370)) (lf 974871) (lf 136905775456441) (lf 138552290541646))) (node (node (node (lf 94567463469188) (lf 10738532360) (lf 94567463469188) (lf 94567463469188)) (lf 66524279021593) (lf 1990885) (lf 3350935)) (node (node (lf 88520954912905) (lf 846770197829746730) (lf 88520954912905) (lf 88520954912905)) (lf 5704851525) (lf 9150666052579047833768) (lf 3416479)) (node (node (lf 26940786663461) (lf 1062939682751217700) (lf 26940786663461) (lf 26940786663461)) (lf 8781650092566125297806) (lf 132507057660081) (lf 138549069316126)) (node (node (lf 95119232770189) (lf 103365099356196) (lf 95119232770189) (lf 95119232770189)) (lf 6510288969) (lf 2072827) (lf 123159127523406))))) (node (node (node (node (node (lf 1138821) (lf 139654620758136) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 129753378816036) (lf 97318390243469) (lf 97318390243469)) (lf 8120901657) (lf 2056427)) (node (node (lf 11543879812) (lf 90169080578056) (lf 11543879812) (lf 11543879812)) (lf 105565532782744) (lf 7315726437) (lf 3506497)) (node (node (lf 119309428072601) (lf 846773496364630064) (lf 119309428072601) (lf 119309428072601)) (lf 125358554284229) (lf 15906726091) (lf 3359103)) (node (node (lf 26940786663433) (lf 846768000148668454) (lf 26940786663433) (lf 26940786663433)) (lf 6510223439) (lf 1085497268139327664) (lf 9298059819944828796958))) (node (node (node (lf 13221601413) (lf 1044957718224109576) (lf 13221601413) (lf 13221601413)) (node (lf 3288653839) (lf 103365502009386) (lf 3288653839) (lf 3288653839)) (lf 12765696389844098957338) (lf 2089087)) (node (node (lf 149538950201352) (lf 107761266884616) (lf 149538950201352) (lf 149538950201352)) (lf 1126004373065121946) (lf 16443547813) (lf 3457359)) (node (node (lf 19059130388) (lf 12617613372) (lf 19059130388) (lf 19059130388)) (lf 99135754527527676485861384) (lf 132507057823917) (lf 92369177608216)) (node (node (lf 101716168335525) (lf 855780696961564720) (lf 101716168335525) (lf 101716168335525)) (lf 132506252353743) (lf 136905641205973) (lf 139649252048936))) (node (node (node (lf 1677795335) (lf 14161526846) (lf 1677795335) (lf 1677795335)) (node (lf 1450033) (lf 127555697705016) (lf 1450033) (lf 1450033)) (lf 16980353237) (lf 3326217)) (node (node (lf 116558434312338) (lf 846758103201841172) (lf 116558434312338) (lf 116558434312338)) (lf 8523341855) (lf 66528037642343) (lf 3490145)) (node (node (lf 8191210140077751713934) (lf 1098966279539032078) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1663051) (lf 140203907735787) (lf 139648178307096)) (node (node (lf 128104984289417) (lf 13154648132) (lf 128104984289417) (lf 128104984289417)) (lf 9003002018649834406084) (lf 17114783975) (lf 2080894))) (node (node (node (lf 900812294652502150) (lf 720657313366704136) (lf 900812294652502150) (lf 900812294652502150)) (lf 132504104607917) (lf 123709622460577) (lf 3359007)) (node (node (lf 31337759285257) (lf 1310860) (lf 31337759285257) (lf 31337759285257)) (lf 106115691389089) (lf 132506789388457) (lf 3506545)) (node (node (lf 1026915284316102788) (lf 101165002326036) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 100948774286038799349235726) (lf 13577312605488510992432) (lf 116558836432926)) (node (node (lf 33538124898341) (lf 7010528450110397169700) (lf 33538124898341) (lf 33538124898341)) (lf 2023635) (lf 1121531563521933496) (lf 139652204838996)))) (node (node (node (node (lf 1204363) (lf 9371846814931498893376) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 96768163708966) (lf 130304812884133) (lf 130304812884133)) (lf 14564368537) (lf 1711436586065756220)) (node (node (lf 5301854223) (lf 8781397851398063046664) (lf 5301854223) (lf 5301854223)) (lf 12819341483) (lf 7852630117) (lf 3195205)) (node (node (lf 7969822190145161576596) (lf 1044931879969292336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 125358554259588) (lf 16040943787) (lf 3473791)) (node (node (lf 57727112241161) (lf 11141382182) (lf 57727112241161) (lf 57727112241161)) (lf 6510223439) (lf 16846315699) (lf 9150666011339979096094))) (node (node (node (lf 7231862348606289805445) (lf 14161182740) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485327) (lf 8560118009296671146032) (lf 7449485327) (lf 7449485327)) (lf 2056413) (lf 14093884494345342271550)) (node (node (lf 10134659219) (lf 129751499767816) (lf 10134659219) (lf 10134659219)) (lf 4362575917) (lf 7047274535) (lf 3391829)) (node (node (lf 1302559) (lf 13959790672) (lf 1302559) (lf 1302559)) (lf 128107132035269) (lf 1080994218402152620) (lf 109961363914776)) (node (node (lf 97318121824393) (lf 1071953479075741744) (lf 97318121824393) (lf 97318121824393)) (lf 131956429430990) (lf 1117027414004498644) (lf 9150593959243499175976))) (node (node (node (lf 4899282953) (lf 639588122027474952) (lf 4899282953) (lf 4899282953)) (node (lf 401449) (lf 114361826410556) (lf 401449) (lf 401449)) (lf 1040479) (lf 3522833)) (node (node (lf 1677910035) (lf 90170692042788) (lf 1677910035) (lf 1677910035)) (lf 17114325151) (lf 66527500509225) (lf 3309923)) (node (node (lf 123708011454617) (lf 91268994875406) (lf 123708011454617) (lf 123708011454617)) (lf 15772278987) (lf 140203907735759) (lf 9298239960631389061144)) (node (node (lf 8560081976655523119240) (lf 15570567272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9003002017000365523092) (lf 66528306077753) (lf 138551351017536))) (node (node (node (lf 11476770955) (lf 747685508200841224) (lf 11476770955) (lf 11476770955)) (lf 131954281685164) (lf 1013431976714698912) (lf 3490079)) (node (node (lf 10330573028832560988168) (lf 846766899294863396) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 106115288670369) (lf 136905372803241) (lf 3424633)) (node (node (lf 1324114368224616454) (lf 130851816718356) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 114912858300559) (lf 132507192107217) (lf 138549069316126)) (node (node (lf 59926672416805) (lf 6936768495413189017636) (lf 59926672416805) (lf 59926672416805)) (lf 1630359) (lf 1121530463204868280) (lf 138554572243056)))) (node (node (node (node (lf 2483101701) (lf 8855365006862502707272) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 104464745218086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16711885001) (lf 139104664527069)) (node (node (lf 86871016292486) (lf 8560081958509419560968) (lf 86871016292486) (lf 86871016292486)) (lf 12819259563) (lf 15906709733) (lf 3424585)) (node (node (lf 253979) (lf 11812306992) (lf 253979) (lf 253979)) (lf 13490512007) (lf 8389533805) (lf 86871619387416)) (node (node (lf 31338833158153) (lf 882798996190953514) (lf 31338833158153) (lf 31338833158153)) (lf 7584096337) (lf 68727597867109) (lf 1376296))) (node (node (node (lf 11208302727) (lf 1004399484933111844) (lf 11208302727) (lf 11208302727)) (node (lf 4228210703) (lf 104465416306736) (lf 4228210703) (lf 4228210703)) (lf 2056403) (lf 1148555360443547838)) (node (node (lf 1220629) (lf 792711609138413582) (lf 1220629) (lf 1220629)) (lf 16980123837) (lf 15638257831) (lf 3539285)) (node (node (lf 10551960982613777367054) (lf 15973056622) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 128107668971721) (lf 1957999) (lf 136349643374616)) (node (node (lf 101716705222821) (lf 12349341752) (lf 101716705222821) (lf 101716705222821)) (lf 1990867) (lf 8121147507) (lf 1572928))) (node (node (node (lf 110511187370119) (lf 765688911594078216) (lf 110511187370119) (lf 110511187370119)) (node (lf 925745) (lf 130854635290686) (lf 925745) (lf 925745)) (lf 2089183) (lf 3473689)) (node (node (lf 2080563207) (lf 101165808320568) (lf 2080563207) (lf 2080563207)) (lf 1441187619047702584) (lf 108807751488355205487591464) (lf 3309929)) (node (node (lf 123158188531864) (lf 104463134605326) (lf 123158188531864) (lf 123158188531864)) (lf 7315529797) (lf 1144046262788341966) (lf 7379454321087469649950)) (node (node (lf 1400875) (lf 6494001601647080685604) (lf 1400875) (lf 1400875)) (lf 778263) (lf 13872496543862660726840) (lf 138551887888456))) (node (node (node (lf 13624270987) (lf 846764700003172360) (lf 13624270987) (lf 13624270987)) (lf 1515577) (lf 1594336947366314084) (lf 3162407)) (node (node (lf 88520954929289) (lf 11141218342) (lf 88520954929289) (lf 88520954929289)) (lf 869299194305052832) (lf 9150666052579048063144) (lf 3219847)) (node (node (lf 126455112851590) (lf 792723705108496420) (lf 126455112851590) (lf 126455112851590)) (lf 131405532684431) (lf 132507191877809) (lf 116558836432926)) (node (node (lf 103915728511147) (lf 8560118002699601379364) (lf 103915728511147) (lf 103915728511147)) (lf 5973385289) (lf 17114833147) (lf 139654889193596)))) (node (node (node (node (lf 11074084997) (lf 9372081009808703979598) (lf 11074084997) (lf 11074084997)) (node (lf 3288686631) (lf 6936768498711723900970) (lf 3288686631) (lf 3288686631)) (lf 679963) (lf 1139548161054572732)) (node (node (lf 3288457225) (lf 9002857859474782650376) (lf 3288457225) (lf 3288457225)) (lf 16845791403) (lf 16443613413) (lf 3457357)) (node (node (lf 1302683) (lf 882808890453426236) (lf 1302683) (lf 1302683)) (lf 1646665) (lf 139104396091627) (lf 9150296712871999160344)) (node (node (lf 57728186064937) (lf 1098971778305130538) (lf 57728186064937) (lf 57728186064937)) (lf 7583965257) (lf 136905641320661) (lf 136350717116456))) (node (node (node (lf 13355835527) (lf 14161412144) (lf 13355835527) (lf 13355835527)) (node (lf 7449600039) (lf 129754184122416) (lf 7449600039) (lf 7449600039)) (lf 2056347) (lf 3326211)) (node (node (lf 5704425477) (lf 9530605582) (lf 5704425477) (lf 5704425477)) (lf 1564735) (lf 16577781927) (lf 3375457)) (node (node (lf 105014166282383) (lf 792721504877281294) (lf 105014166282383) (lf 105014166282383)) (lf 8560226109437932765320) (lf 8523735147) (lf 113259898847256)) (node (node (lf 128105521160357) (lf 12617777212) (lf 128105521160357) (lf 128105521160357)) (lf 12544308436063486623812) (lf 16712130803) (lf 1835104))) (node (node (node (lf 110512261243017) (lf 9396355080) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703085) (lf 129757942218856) (lf 7583703085) (lf 7583703085)) (lf 1585320401457315920) (lf 3440925)) (node (node (lf 10671546515) (lf 114359947853904) (lf 10671546515) (lf 10671546515)) (lf 106115691421881) (lf 136904835915945) (lf 3408241)) (node (node (lf 95119098552453) (lf 1044923084413141012) (lf 95119098552453) (lf 95119098552453)) (lf 182526178574404) (lf 62129856913457) (lf 1294366)) (node (node (lf 1417261) (lf 8781397866791225835556) (lf 1417261) (lf 1417261)) (lf 103367511432038938879508502) (lf 136905641238713) (lf 139651802185806))) (node (node (node (lf 9463480452) (lf 6125057697579801018376) (lf 9463480452) (lf 9463480452)) (lf 106115288604825) (lf 1925351) (lf 3375425)) (node (node (lf 101715631349909) (lf 855777397084504106) (lf 101715631349909) (lf 101715631349909)) (lf 6778691653) (lf 9150666052578913616040) (lf 3441021)) (node (node (lf 31338833174565) (lf 11007164452) (lf 31338833174565) (lf 31338833174565)) (lf 8781650092566125265038) (lf 132506789224625) (lf 139648580960286)) (node (node (lf 130303739125925) (lf 8781505953182282924068) (lf 130303739125925) (lf 130303739125925)) (lf 8120967257) (lf 17114816755) (lf 136354475212896))))) (node (node (node (node (node (lf 1204357) (lf 139654889193596) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 93469628776486) (lf 130304007577765) (lf 130304007577765)) (lf 15101272277) (lf 2072701)) (node (node (lf 1171471) (lf 6494001586253917896712) (lf 1171471) (lf 1171471)) (lf 136352328261784) (lf 7852597349) (lf 3522881)) (node (node (lf 119309428007049) (lf 855780695619387440) (lf 119309428007049) (lf 119309428007049)) (lf 116561655931012) (lf 15906726059) (lf 3383707)) (node (node (lf 57727649128487) (lf 936839992696242214) (lf 57727649128487) (lf 57727649128487)) (lf 7583965263) (lf 16846332147) (lf 9150512888952648220702))) (node (node (node (lf 11074183301) (lf 14161084424) (lf 11074183301) (lf 11074183301)) (node (lf 7449485351) (lf 129753781469226) (lf 7449485351) (lf 7449485351)) (lf 1827037) (lf 14093884496544902529118)) (node (node (lf 149538950479886) (lf 114358336749576) (lf 149538950479886) (lf 149538950479886)) (lf 1126003272882405530) (lf 15369543845) (lf 3490127)) (node (node (lf 156134677889044) (lf 12751831102) (lf 156134677889044) (lf 156134677889044)) (lf 128106595147973) (lf 139104396091565) (lf 94568200896536)) (node (node (lf 92919941079177) (lf 936845490254381104) (lf 92919941079177) (lf 92919941079177)) (lf 132506252353737) (lf 139104664461525) (lf 8855301938875533361192))) (node (node (node (lf 1677795333) (lf 14966833214) (lf 1677795333) (lf 1677795333)) (node (lf 401453) (lf 130854232637496) (lf 401453) (lf 401453)) (lf 138553499295956) (lf 3375377)) (node (node (lf 116558232961156) (lf 1062930885316018196) (lf 116558232961156) (lf 116558232961156)) (lf 12953575583) (lf 66528037642313) (lf 3514795)) (node (node (lf 106113677910169) (lf 10738581518) (lf 106113677910169) (lf 106113677910169)) (lf 647243) (lf 132507192090831) (lf 7822320290746845429784)) (node (node (lf 128105521160329) (lf 1044949473497514064) (lf 128105521160329) (lf 128105521160329)) (lf 8117540287063797563540) (lf 1144050661371822310) (lf 116561118134336))) (node (node (node (lf 900812294652502148) (lf 6936642379230459625480) (lf 900812294652502148) (lf 900812294652502148)) (lf 132504104607913) (lf 1013431976714764496) (lf 3408159)) (node (node (lf 10330428896601853558792) (lf 765702106002047012) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115691323553) (lf 136904835899561) (lf 3178869)) (node (node (lf 125355601207428) (lf 9002857866071852417044) (lf 125355601207428) (lf 125355601207428)) (lf 100949364644900102929465358) (lf 13577312605488510795824) (lf 123155906297886)) (node (node (lf 59926403964965) (lf 8707628904894762926116) (lf 59926403964965) (lf 59926403964965)) (lf 1728663) (lf 1121531563521802424) (lf 138553498501216)))) (node (node (node (node (lf 80273610948740) (lf 9298113881832055013440) (lf 80273610948740) (lf 80273610948740)) (node (lf 130303739076749) (lf 8560118003799113007142) (lf 130303739076749) (lf 130303739076749)) (lf 15101272265) (lf 1711436586065690684)) (node (node (lf 647183) (lf 91268592222216) (lf 647183) (lf 647183)) (lf 12819341467) (lf 7315693637) (lf 3293509)) (node (node (lf 7969822186296669536392) (lf 1062946278478807088) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 5302198343) (lf 15772246187) (lf 3506559)) (node (node (lf 31339370061861) (lf 792727003643379754) (lf 31339370061861) (lf 31339370061861)) (lf 6510223433) (lf 9224480056519836713138) (lf 9372062969021915398174))) (node (node (node (lf 1006706695) (lf 1728672) (lf 1006706695) (lf 1006706695)) (node (lf 4228210727) (lf 101166881374256) (lf 4228210727) (lf 4228210727)) (lf 1810587) (lf 140204578889919)) (node (node (lf 10403094675) (lf 134149546344456) (lf 10403094675) (lf 10403094675)) (lf 8389140541) (lf 16040927463) (lf 3424597)) (node (node (lf 10551960965571011592206) (lf 15570403432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 114912455598217) (lf 1135039063399415980) (lf 113259898847256)) (node (node (lf 128104984289447) (lf 1098975076840013872) (lf 128104984289447) (lf 128104984289447)) (lf 131956429430984) (lf 1135041812513980628) (lf 1409068))) (node (node (node (lf 40134926082057) (lf 87970326577160) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 127555966140476) (lf 7583703081) (lf 7583703081)) (lf 778271) (lf 3375385)) (node (node (lf 2080579607) (lf 91270203670566) (lf 2080579607) (lf 2080579607)) (lf 139650863194270) (lf 108807751488355205487820840) (lf 3342691)) (node (node (lf 105563922088088) (lf 96766553096206) (lf 105563922088088) (lf 105563922088088)) (lf 13893197963) (lf 1144046262788374758) (lf 9372080980121890029592)) (node (node (lf 8560118005452542083208) (lf 15839002732) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 729159) (lf 13872496543863466164312) (lf 139650862661696))) (node (node (node (lf 13624254603) (lf 765699906710355976) (lf 13624254603) (lf 13624254603)) (lf 131954281685160) (lf 1013431976446263456) (lf 3522847)) (node (node (lf 10330573028832560971784) (lf 1062939681409040420) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 7121298999747529801888) (lf 132506789159081) (lf 3449251)) (node (node (lf 11275657350) (lf 134150351650836) (lf 11275657350) (lf 11275657350)) (lf 114912858267791) (lf 132507192107185) (lf 139648580960286)) (node (node (lf 59927477755949) (lf 8560081973902582349860) (lf 59927477755949) (lf 59927477755949)) (lf 2023575) (lf 8523849851) (lf 139654083887216)))) (node (node (node (node (lf 4630585349) (lf 9371873840927309676616) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 8781695105466144456742) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14564270233) (lf 139104664527037)) (node (node (lf 113259295359110) (lf 96766150443016) (lf 113259295359110) (lf 113259295359110)) (lf 12819259547) (lf 16443580645) (lf 3457353)) (node (node (lf 221195) (lf 1062950676525318200) (lf 221195) (lf 221195)) (lf 15503843527) (lf 7584194605) (lf 86871619387416)) (node (node (lf 57728185999397) (lf 1044928582776586282) (lf 57728185999397) (lf 57728185999397)) (lf 794705) (lf 68727597867093) (lf 109962437656616))) (node (node (node (lf 13355786375) (lf 1044957720103157796) (lf 13355786375) (lf 13355786375)) (node (lf 7449600043) (lf 107763951239216) (lf 7449600043) (lf 7449600043)) (lf 1728667) (lf 1148555359906676926)) (node (node (lf 1677893651) (lf 846754804666957838) (lf 1677893651) (lf 1677893651)) (lf 16980091053) (lf 16577847527) (lf 3424599)) (node (node (lf 86441664369572064459407374) (lf 16375709812) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 128107132035209) (lf 8523751535) (lf 138548666662936)) (node (node (lf 97318121808009) (lf 1044938478381236284) (lf 97318121808009) (lf 97318121808009)) (lf 1728659) (lf 8523817079) (lf 1638472))) (node (node (node (lf 110512261111943) (lf 792710509358350344) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288703017) (lf 114362363281476) (lf 3288703017) (lf 3288703017)) (lf 1826975) (lf 3490073)) (node (node (lf 10268893331) (lf 103364831576124) (lf 10268893331) (lf 10268893331)) (lf 1441187619047702576) (lf 108807751488355205353373736) (lf 3342697)) (node (node (lf 1351717) (lf 127552879132686) (lf 1351717) (lf 1351717)) (lf 1495254455284219972) (lf 1144045712696983758) (lf 8855193846986918133790)) (node (node (lf 11611234443) (lf 6789149506826970382372) (lf 11611234443) (lf 11611234443)) (lf 974919) (lf 13872496542763149099064) (lf 139651399532616))) (node (node (node (lf 11476885643) (lf 1071944681372106760) (lf 11476885643) (lf 11476885643)) (lf 35737953443865) (lf 1892581) (lf 3326247)) (node (node (lf 101715631349911) (lf 792727002301202474) (lf 101715631349911) (lf 101715631349911)) (lf 869298094524989600) (lf 8855486620552901755048) (lf 3375485)) (node (node (lf 15436406918) (lf 846766900637040676) (lf 15436406918) (lf 15436406918)) (lf 8781650092566125297862) (lf 132507057856721) (lf 123155906297886)) (node (node (lf 97318390292621) (lf 101166076067876) (lf 97318390292621) (lf 97318390292621)) (lf 8120901717) (lf 16980599027) (lf 123158187999296)))) (node (node (node (node (lf 13221568645) (lf 1004392885984198664) (lf 13221568645) (lf 13221568645)) (node (lf 3288686607) (lf 8707655929791062081578) (lf 3288686607) (lf 3288686607)) (lf 1007691) (lf 1139548160517701820)) (node (node (lf 5435940873) (lf 103363220307976) (lf 5435940873) (lf 5435940873)) (lf 855787295240175770) (lf 15906676933) (lf 3490125)) (node (node (lf 1269907) (lf 936852085981970492) (lf 1269907) (lf 1269907)) (lf 57729259970569) (lf 132507057873069) (lf 9297870665461944008728)) (node (node (lf 57727649128457) (lf 11409817642) (lf 57727649128457) (lf 57727649128457)) (lf 7584096337) (lf 139104664576213) (lf 138549740404776))) (node (node (node (lf 11208417415) (lf 14966718512) (lf 11208417415) (lf 11208417415)) (node (lf 7449403407) (lf 134152230699056) (lf 7449403407) (lf 7449403407)) (lf 9224371956932425629850) (lf 3350935)) (node (node (lf 117108257235077) (lf 87970863480852) (lf 117108257235077) (lf 117108257235077)) (lf 4362592287) (lf 15503777959) (lf 3408225)) (node (node (lf 8191075032088930599054) (lf 855771899660582926) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8560262138234951729288) (lf 69826438291535) (lf 123155503644696)) (node (node (lf 128104447385737) (lf 1071961175657136190) (lf 128104447385737) (lf 128104447385737)) (lf 12544182333624451366932) (lf 17114800375) (lf 1966192))) (node (node (node (lf 756688309476966532) (lf 720654014831771656) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7583834161) (lf 134155988795496) (lf 7583834161) (lf 7583834161)) (lf 193520556818520) (lf 3473693)) (node (node (lf 10671546503) (lf 127554087387240) (lf 10671546503) (lf 10671546503)) (lf 106115691421873) (lf 128108608430249) (lf 3441009)) (node (node (lf 125905692598437) (lf 10738630676) (lf 125905692598437) (lf 125905692598437)) (lf 182526178623556) (lf 62129722695761) (lf 105563719991326)) (node (node (lf 26941055131685) (lf 91270471270436) (lf 26941055131685) (lf 26941055131685)) (lf 1777863) (lf 136905641107641) (lf 131955623329876))) (node (node (node (lf 94567463469188) (lf 6493992579054663139336) (lf 94567463469188) (lf 94567463469188)) (lf 136902151184553) (lf 1990887) (lf 3408193)) (node (node (lf 101715094446217) (lf 1062942979943923754) (lf 101715094446217) (lf 101715094446217)) (lf 11953940565910847266820) (lf 7315742795) (lf 3473789)) (node (node (lf 22542605918217) (lf 765703206855852070) (lf 22542605918217) (lf 22542605918217)) (lf 8781650092016033906830) (lf 1085498367919587504) (lf 7379562407478526738462)) (node (node (lf 130304812884139) (lf 104464611000356) (lf 130304812884139) (lf 130304812884139)) (lf 6510288921) (lf 17114816747) (lf 138553498501216))))))
set_option maxRecDepth 524288 in
private def p19596 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5e3ab86548d671b1c359464d8d121932383c8a91106060444646a18e0e1a82077c44d0b6e2e4a073c0ef07a6039a5cac44316e711440a48b72972714dc2b4862d17232c7436d4b3f8bc62cfc57b4b8f8846049a5c6c0eb0ca61a02362c3b30d892e2e1c480a68dc31b8c3704b898b8213642f14b8786020f12362c5a30d892d661fc8b588aab282c0d08554970b092c16d4b83874629fa33cc6e30cf11be62db85ef05822c4a375c5d30dd61be259dc44f04a2022c59d82d6854311341504b8196de174a589c44d16252dfe2cf848296a711242f78b528dd71bec3754b7d8cc21b1c38046ad8bde16dc1d883f70b2e1ab25bdc0bb019e2c22150c2a102612d7e22a8b5e96f310b421782a295f710142cb8afa96ef11445b94b7586e202625b9c41308d52dc638282d68d5b0f0435686b30df61b1c37587090e02173c313855b0c152dbe26a86ea96db0ec417d83bc96d71bac2e94b698b86171424143c9881a0f225b3c5910ba52d9622883a7081e119a343c6890d0d2d8e12882d88d4b1b8c3524b618176165c5844b5f8bea18d25aec04b01d92d6e2218b4296b302ec0754b57810223925aac3fd08bd2d4e3148b1f08bd29ce22b82cd14e52c4622682c516212d461da843e96870ad45a14b4f87c62cb25a6c51d0bf21862581c49b02c52ba60938ae916052cb622b8b2c96970fec1cd845c87d30fa41f78b2d858e29ca362c4450791199633e86850e0e1b1c33286c5165a04c25a4c5370ad12b261d98ac894d329a406786c9026219be344866e968f1b04329c6ef0ca52d162e085bd09052d0e2fd861c95df1a1436386c508bd1c165778704968311541658141087a18d2593cb270cc917fe2ff85fd09052cfe1da85fd0b1d2cf61d983c896771a1433681329673094c16d4b3787660f1259ac6c70d89193e32d865080cf193c075406580ca000c0334b3384a20b5a57bc4e115ed2cc6227808b02692cbe0408924965b0f4c22f4b2b8b7e11542cd85a10bea2caa57dc0bb07622bea595c633165315142a48482964b11345924b278e0e1af2581c44d16052c9622f86bd0e0e2c0e332870516052c562288b1496130fe41d88b08964729bc16a86c50d8e1a12590c41509d617aa58fc6bd163b1c1c3824b1b89d6161258cc2af15d52c5e35e8a6e960b0b0c5824b15881611042354b138c521c14383867d05a92c4629b862a95fb114457e4b0f86220d02586c6fb0df11a4e37d86928d5f1bbc3574b0b87620fcc1e084d714dd2c261e080eb160f1ab437d8650960b11342f78aeb0df21bec3338709160704c41ed8628960318042df8aff88aa0b2431a4afd88222bca57dc3c10d5e1bbc32e812695f312bc3194af78b7e115426c84830bfe15143194af58b361684241466d8d8e19b232dc6fb0cb52bce221846a95e31b1436386f095df1c1c33e4aed88aa16fc31a4aeb8bde1832574c7070cb12b9e06c8a728a6711442994ae58816179a571c06d153d2b8625f84bd07e12b7e286854e95bb16242414a8d897e2a32041c02101052b6e37886578d8e195a56cc06d00f52b5e24a84f495ab125c27a4ad3896a2ae2042c617093a14c2040c081000a0212551c4bb0a1a2a8c0bb4ad1894616a2567c4b5035e2ad2566c09500720fc2232c3df07c21192565c4af0a9d2b2622083c8958f01cc0ed4ac580060252561c58904e51a3e35d868e95830b8c1374abf87760bfa55ec40907e10f0e01483c3018d0c9e19384f6951b01040ba45ed80522a322f2c5e507c217b255dc121023e003a55cc03b02ed1ba6240854e8db300ec0ed847d02ed188e37486f50da5146e28d84750db21bcc365461b8c3610b43114ab7895e13d2105c0230416058255ac03b02e519d637986748d9f00ac25381668c7f11d431f86ce956700f41ba84b906352ac62958aaf8a06141421f4aad83462ab40b28aa588ee11e45524aad800600140b98aab88fa076a554c50703b52a9e01584a706110c2e01584a706152a960b98aa38012076a550c02b094e059254fc50d03b514ce220840708d114be29784790a652a763238a9b8e0e199204dc49f0c31026604c800901352a661c983990712205254bc73500961f4a3c6c1d10392126c279478389e606e424a82188f0301e421f47598a02155a232c45108ca18cc21c837689fb13f43aa878309921e023abc6e30d2d13f627e8759098e1d5a27ec4cb099a1e3227dc4fd08ee13ea54ac4510766101c1f84881830e05ec4404a9388a210442354a7f88a629fa198c06d03ee01ea193c331064e0fc2548c50d0aa12a3e15383438c0a180c241433d86860f7c19e4a8d8786128c18645098a16142421f4a8b882e043a544c4170221135e35f84d58df61ab2238c4d708e21352543c6af0dde1972542c12508ba2a0e32d86fb0d7d1a9e1a383588c5f11541f8862f087d190632086a69503103c22883a114fa10ac23343d587b60f543144a7f86220df253ec31108a20e841bc4a7b8c0218da2aac8871126062c44a45538aaa11f42a94a7981da193e33287070c9d0a8631481138cda1b1c387410982260f8c084429f854210f414f411981ba04640a24a77892e13ca53ac5210a52120a539c11d028129c61f583e100ba0cfa537c44907e6117a536c39706b129ae2248a69872e116e1ff845a80df01ac037843e94cf009c0b44a65816209ca531c02100f9) (ReplayFast.packedGroup 6 0x79c5184c9f804e327625281689937131c0774067819e019c5d24c998bee187a58fc62d163e117264bc4b309620fc231fc4970c7d32560f281eb1441324e250820f02d1324617d83be991f1a4c5754c8d8b6e2e02645c4050d6e194c2ea83db01d532262c58a64990f00140ed494581162512642c0cf0ef1320e1d2846c990308045544c5180da314263fc261043531f60ec848298f7103c2354c798f82165c3e14c7786220e8c1a04c75873e1182639cc5f0671032613d8c68818b032400380c498e30b1c1784c6f872e1b32636c4b502ed31362fa82b5059231345a1463d8b2218f2635cb0d0c190006348800098d301240734b4984aa2d2236cc0730db118fe24a861a808b03b431f804500011a2e23a868a97db2fb41b44c678856119a446c27b1119319603681da98c715e42f24c618ade0bc262fc01f0619317613382f098b70af41784c59858a2cc2054c255011602a262bc3ef02893156287807903b5314e011816898a311e40ed4c4f89be13a42414c4d8c3e12745af8b990c6d312e24e85ac989314042414c478c020a8a622c4f10bd5310e046812e988306445174a37946e0eec4b14c3f967a2cdc30c80bf187b127c18446a98c6618d429a82bd0d520da261dc31b07e11ac61de86b106bd30e635386b107792dbe5b785ce8d531aa43378132986f196454d86a11827304c0974c35811604ca619c49714ee30c623f85a8985f128c1824c2d8116253a2c3c5870b5130ae06d8062985301a403d4c2786220dda5dec65b161a2ef2612c41f06b5308e0128306984310641418c1f07de04321b1c30f06c5307e20c84ed050617aa372c6e5078130762fa8c1b8b7e18ca60cc5130c31305e1ef83ed021d271e2738482930f129c1864979938e261c0c08978982b0fbc0884c1387b20d92608c36906ce0f64210812e981f0c441d64c0d8a0214b237ac4070de9302e01a81ca9813103c1d3846e980f196c0924bf9819e04545fc4c0589da1792601c4af0aa12e065c083c09803194c3514bff87b6116a34ac3ef02810c8e187808d0d461a541914bfd85f202d41e34bfb803e01825fcc08b025d0f5e0678405068e023409786690cd61adc32986a501d60d9405a83d716ce2cf25fbc35b0d3a197a5fac2cd17dd2fce0308bf1801603025f7c6010c692fb6352866a97d717bc3134be987b6174a5f3c44308cd2f9632d869b024a0d66210835897c72c1c0734629884618a25f0c5ef17bf16dc3134bdd81160b1409a81130c512f6e00d806097b3003406046e380e62a7a351c6690d461b8a5ebc5b70c5114262a1862c86e714241b9835097ab16dc5a94bd3861e0d925e8c01f060d2f3e12a80a8979b10442334bcb858a2e4a5e4c0cf022a04ba5e3c11d02892f162f7860a89af135c1de46e589aa1afc22f46b18d3a1ac2320c6410dc92f0e06e800e978316dc5dfc5ef0c512ef65c7860c977714542b345e9882a13c42f4833e9773128c18445b1888611b22d5c5b108f616aa5b5c3f90b2e0f0458484d507b62daa5dbc41108dd2ed61a38364976310841b24b55897605da31ec5130c3518ee31d863c969714dc3164b0589320c22577c441080e119a542c02b094e05a21b1c34706c517a61f585e89103102c2f28b37167a139c3c1c02906111bee24c83048deb110423546f38036007c1e346ef806e0fc2376c78309f51b8e2258bb0878b0ecc1e246d788922bba332c4490cc91b362248a848d970abc58246c788922d2a35dc44916a91ae60c288808267113c099436588960d921e0c3b107810ef61d883bc88c311242304629889a18a209bc44f026d04be227812e826b113c09a462b889a18aa313c44d0c4d0da6225836886c7112c1b1436788960d9a330c6c70cc11a3637a868c8d3b1b8c34e464b8dc6192a1eec6ef07b91ade37786ec884b1bec212469b8df61a6a33dc67b0dad1a4633d86908c871aec32144758de61b2c23a463d8d9a11d2212c6b908490f7635b83dc800318f40004bb3895a05b2098c44f02611176224845c8167162405982728c5b11343164b87888a2e1a57cc45515f12bce22a8af294f7115453d458f876a163a236c45108d911ae228846a88d31144234446788a2119a1e6c3b307990f1e1d983c687970ecc1e5437988a60de2237c45108dd0dee229837a86ef114c1bb437d88a60df21bfc45306fd18ce22a86328c6f115431b413f88ae04fa0a0c4570281050e22b81428c6b115431a463988aa18e2576c5f515d92ab60f98aac8233115c08c414588ae05125d8c12f08420d9222dc3ff089203b45a3845a975f105427585e2975b006402f4bab88fe13d25c3c3b30b4e2e1a57cc5c515f12ea6229831107e12e9e2288415074e11ba359c7010d3f1b1c34f46938d661c02190c30f0d4e0c84349869a8d2f1b8c1eb8697064529ce06c8a7288bf112422f4adb81da2b6c2ea4ae788a205245734ba5889e033c0984ba3865601922fcc5f90bee120a34ac6ef0d291a262418af50b7a178a28ec5230a39198e34486628a3b14742414ba188862d92592c45115e52bc657885d485432c941e983d105410efe1d883be878b0f14180852c973f11440a7846a973b02ec5844b9b8cb619fa5ccc50116d1191e35086468d8b102c3624b978b7e179a31dc0010d7618ea5c9c11514d3113c53443c9876611141e4488d809203b2441c3ed0215)) (q (ReplayFast.packedGroup 6 0xfd4358487d8a0e12840fe852c8f3707f406846c183f2335231fc6e10d850f5e3cd84c70f2d0c861908193030e067c43e4321864206640c08886813717d415a8af108f22bb431b8b5f0b8617141eb82f1013618f431f86c117ca187430d8a75173121fe5ff891486430c8443f4bff924a07ac4784be58bea0ad423c82f10c7a0bd45af85c507d60fbc1f0863715da1274251861f19620a24215842f0282040419f83a90aa20ebc1bc8b990426086c0368ac5958a01f25ccc2b516be170c2fa8cbe8c7f18fc59484aa8d83170c5cc861b0a021b025ccc4a50b592ae6003807c8137111404d43a98a9a0ea42c243d7856a2bc431f8ab917320f5c130892f15da16d21ebc3d7056a335404d43d795e217d45af82b508f20f5a5ccc5f516be0ad423c85c30c6e15bc1328b9895732bc45f2808103ee0ad42fa8ab897cb14a40404bc392021b3649281e511e10f5e2e186cd07ad2e6665f861e95e30ad45af85f50c6e2bc45b44b6b924223ec0f388ec96cf23fc0f288ee95e314042868ab999aa187a061c005001a030a09cc13900e202523abcb790c3d1b062508b688ca312840b2462784c20bc22e9c64d0d9105060a381408b6b1f043ca84c90f7d169e0a68b2489ff12940b144ab8c7e13d2244c8d103ca233222dc02302c10d2e31e828881370ad45af83e10bea18dc5768bc30c3e026c5cc434980020a2204dc4450b4e026c59b4321831a275213ec3fd09922bc422f4117836e0582076c00d018d03ae0378ccb00f503462508162819b008406340b989762ae205bc4b10b8d000613e80010e51029622285230b4e1862023c025008b01a403e400186421ef453586bf0d36196c02383490c7a09fc13a87c10eba0e5c00082f914da108409482ab008900061dc8a6b0d7e1b0400080b50d92193435b80b7085e02e43db804b014a116c04380cb027d02e653586c10ca61adc1ff8409079616442eb85d309860f6c0768b2d00860fb2000c65b00022f92023c34906421ef431e827f04ea0ba417287c10eba0e5c02340b787fe0f1c1e684090b221edc2e9804b17fd011e53586c90c9a1b0435b86bf0cb60ffc1dc804505f2000405a80b70b22174c2d985b717de1f12000c65301d6049464580e7019a034408b8489008e012c00040b7879a0f2c21783e3081205143db808700960292022ca6b0d82194c35b86bf0d36196c1ff8be514da0d7c05b80b9084213fc1a58513025201142c8861b0c121f0a022c5d70ba612141ed84ab0b6a01122cac06d00f9000600082fe8b27009c1e6453b804e00ac1e344c588f215421a4cb6b06421ef431e827d02f21ca43ab87b7081204b462583fd077209d45b387c308be1af435f86c1163a1adc32980eb01da010c32884c50f8a16dc2f785d30baa189c2ca8593098612a41a487bf09a231dc368853b0f71131605a83fd08be1b0435b86bf0f6e10241dc860114f618d42d985c30ba617542c885950b260f2c1808b290f7e13141a44b6784ea11145b38c4d0f892d9e1fe85b708be1b045a186b716cd1d5e19087bd04fa1ca40968c4b16d60ff413a8a6b0d82194c5ae4651857a2e4a227c5150a2e1eca20dc2b102510f5e14f82a30242076a190c27f0f8233840a5875d022a18f422084070ca202d41e382f919c2052c13e827506410c9633586a50cd2113c20d432195de0e042208729080a312c19287bf16ca0e943db87b900960c82192caef0702101c22083250f6e0e841eb87b8864b1014263804b01da1d5c192465199c2052c13e82750e521d7462580eb022a301c328441b811a0c3c1ee841b06c903ae20280ea99c31bd431e4cd9880e1104058858914ca336266fc49d0b513376203844119af2cdc66b8b3c99b704740a84cd98b52128c1e340b1967a2cdc0588cd78052030266ac42d085e0a922c3c5f90b0d334e5708176814b0e4c0524cd1869e003a667c3991215333611289889997008401283c6994b12540e64c938046324a31ec63d16d709fc3e0463d96d618f43e14b6b8f76329413a868b81762daa1a4c0130d3614541ca835b06be0d2434582fe8a7714ec23a4aff8c022bfa664c4d1198f19ec3394ca584fa1ca231ec27d0c7a1ca23a3c4ef0b0518f63a3863d0f79050e08e814287db0f8c1f6833e8c7b1eec65280bb12be0ba431e4cc5858e0bd2661c4810b593306163814281bb03745964cbf885e2de415286cd84e600340ed463d87e60e5c22e86cd0d7e108434d84d506b618f41e04cbd86e20eb265dc06d1973006403e4cb7868e0d9a65ac273054532ce293861e96b717ec151474784fa1ca43a3814b18962d6c3dd4cb188862f0a655c08b04aa029a646c11f04e5312e067875c96b702ec13a827f0e8e1f04202814b01d62c2432885910b2e196c6258b5b0ed9312e08a812497872d7c2fa85c30c3a312c30f4b418b1a09ca3f0c0df17851d1e13f8c8d0fc209f413f8ca5191a32ac3a0440187ee10043a346958d2a11ac1f083e316811a56217842d05961a54657c2cb0c6932363dd8ca504fe09f464685ab19561cdc2cb89d2991b110c3dd827d04ea3232656c7ef098e1f5a655c0bb12bd32361fb8b430b22313439487c5017632325d2c115174932a6293861a994f12042964bed86a210fa09bc09317da04da358c2fb0d61329613e80c4994716ac4e94ca18a32183a511c1df03da07ac5114a3183ca) (q (ReplayFast.packedGroup 6 0xf5462c4d978b8217aa6cac9c703a52e5e1db83b504e511d623a8598850b16fc5cb85e309da0a126c9c2c50f892ec627085e487b31a8454d808d026a04cc1ec8bb09b2309e439c44b7896e171a6b4c08b1ad1341e68387c29b1f09946074d8d800231726c5c68d0da530460468c1084fb09ec13e47478116280233cc2670e8d152e229854b16a1090e09982430cf219aa5a8c48306862d42609c347011a304a6c4ca9b0d7a11725b7cb6f078103be12780ee982b0f8460a4b3d81760f021e6cb3d079a102455345ff8bfe18d26c3c1e71325357e4be817b13192e3e5c782d494ef2be46af8a770c31361633282d69b070f7c1bc4bb9878e2ee459e4d81804e05826bfc87b12fa05fc4c64c198b2230625c7c67f0cb62e3a31fc63f0ad135f62c88ac89af710b431a4b9b858a04ca53cc49f093a2cda4e5c2b10a321c2e0948b7d0c1d173e38586b70b9d270e0678a79025d257616b8b9b02511b9e27d89cb12ba0eec46f8c23138511d623a86e6943f287c0994d79807602526bbcccb00f935d6641854d074a10ac216837707d618ca1b1c38306c52fa61e98be895a30f1c5688b3c967704541578b3a9ae726c443d819112f930de0468347186e04a26b8c11516752fde5fb81289adf09e439443bd85f60fdc1de431581b60c5256cc1fb15b10c1624f83049adb0e945774d6b881e0e84233450f8a1e0d426b4c251014d358e2cb8d1c86bb358c1ae4ac9880e2b223efc7df0fd92a3e24181d9151d359e2038ccb142d31ce1d08311081e31cc5874a1f953a029a34bca1f0d2e1952641c54d074a320c23284669acb012c42e4d6385f216444544d6183be27ea6afc49509e535761628bc09ab7131c1c885689ab3008c6894c3188ee30c26abc177062e12ec1bf4d5587e234642e38d2988ee34a26a9cc9709e535460e48ad303a5353e2cb87e497030fdc5c04d4d80d235226a5c1f90a5d352601980949a8f18f46a2c26105ed261e0158986803f0c1c1828aa7003e12640e94d438ada18ca6a0caf9095534fe01381669a7b012450f4d3b866e13ea69cc0690129015e605805703a534de18c83f09a6b327c699caa711512f760678bdc95c305bc0b8803f15c1285e2038ac9177233b218ac315142d329e23d8ca6989f074c62781d3039212d453b43b185920ec42354d318ab213241eb4b05865a2c12697c4a102cd34b6283852a9a5712542798d2988fa14aa693c26505ed349623c84810b51348e68c8cde9a4300cc02f4d1d8bde347267fc1cb19fe074a68fc4a3004a0c3268ec9dd1781346e2c48d029a3311ec240852a9a2f12840b44d1583ae0a92689c4a502cd34465128a2103d627a2687c2e51379343621d83789a170b2453d4c0b9816074a684c26505e1341e2cb87ba8a3f147c2414c0b981601821d4c3a90afd341616482f2978b165c28c8bc4981f0b2417844d7867e303c19e43b187c22fba1a9cb0d09aa0fdc2cb83bd06a60ec21c7c38f05f6135c22e4d03894a16a2680c37b06fe0c441d7478188aa18043c082a48fbf165c3ef435386a6182a67fc03502ed330e23c8cc2878b10241e24cb7884604ca382c2530b6e14dc16087048c830e6429c8cb70c822eea65bc539196d33f6001800501292c3e20783a1161d2b6e28a8610943f101456d47cd93e228c450f47c78f9a165c3e3491392260eec461488387be220a2ebc3410676126418644258066006403143b1876210922e8c5d107a2175a02ac0db00aa042a67dc5c304e505660c98158911b1014446432988560ca259dc2bf167533e613f8cf8902b0e5440a4a3183be28c2365c1150d95050606c8140822f007408b4401880a1002678c411172d1ab622686ac957b036455e4ced880e33b22d3c4130b4d1a560a5869499a3110c5e64b8788122e1a603c5ef05860a825e7c37d06f60c646684b29829a1bd255ec147165917fe2e285c30bfe2ca431b4a1787662af21b9c43f065301d41b94037806e0ca418d435f872e0d7c6798c069403012c5e749dd8e122c3430548a9880e110459b470791521c1c0c6819913b910f621e861e915322a450b817f14011ae60b38321864233c435c89db0322222a544c3ed151104c61ed813099f3099c27681d099ef099c17b415782ae2dac0f88b6685330a6421f4cf58bf6187a679c69d0d8533c6190889513de05fc5054cef88160f1a070c0e107e12eee1cc8bba99db11041e34ceb800603024e3c4dd138d33a608a82a099cf045465f4b2788c22c9c09945098cde1c442844c81808602aa411c06d1901207e40f88228e0b0b64382862c8ca3008c3284ce5893620ee0118164906f12d40b84835893606fc00e8164836706cc664482588fa14b240fc81f104a064441b481f8326207a411c8351046066441d4adb819e2b6a40fc19f103d20e625d8170906700ec0b74821904220e4411817f10692086410817b030a207a410c821032220ca671c03502e5338601a816e999300d425a81728f4b1e941628752997f17bc1504cb1835a00d425d817282db00c40b644a988a611542a94159891615742548cc902b131de25484d0989b114c22a856b0aa5301e1f9845c97ff12ec55a4be5883217aa5ccc01502b52b1e28381f9158d0c265538309003e074a5afc5430c55011600c8044902b0e141c7881495e314042954887881611142d18b368a97152c18b83768d63) (ReplayFast.packedGroup 6 0x12342e6802709a62344322c6d3002f1a3400b44a7805625cc0ee845b11a112364ac886f13220424072872c85ff00ac4b9851303ba386c011816103ba00ac4b985131c36008c4c78c9d133a123445f886f02f21914533849b094e265c4ca831f0ac2005c34786d51c62388c2384017802e0c7c17f83b9018e00340414645805625cc45f886f12b2004c55389948027004c0bc81dd005625cc2898e1b0046263c64e899d091a2afc34786910daa1914718899101ca38b418f89971c67126c6294e3182f206940de897f132e12b418f856109a12afe00981dd005625cc2898e1b004632744ce848d157e0c7c4cb849b02d122fe01589730a26077400e8e31131e386c71981a712fe089445f4e3383ba00740b04e31805625cc08bc1dd022d38be004807a9c5b014401788bf985224ea015c1e7133d00460ee84ff193e129464e8c53002200ac00e88be91b719d40b648bf82f2077445f8e1b11c2236c4278b03034606d424788df119e235418f84ad0062039402886450cf638ae28b84d09c53235c46881e911c1361e4b9897b03d225da4dcc3bb138926664cc81f11b0d26664cc81e51371389e2de82729c4b12042d74e238b9a2642710c4810a61387e0ee80809c3b07740408e1b91a623840f188d08d2f033c2028279098e0e74025869716b930d608a8c349b0b04541578d849c33052437a4d9985863662588ce0502262c4270bc03b012d164e015859299670ae46594e1582aa054c06c8bc69c271f841f84b3f8b7e2cfa650c2b11941384605d83be9c1f111436285a3110e18640148c3c9c1b165c37246b38b7e2fba308c6b30c1d0d7632f86630d3a1c0c3078611083e0d72705c01900c23826004807c97f32a6c5fc412581760492603c115180d37ce5be8b18960b104c22184670b46221c36280bf1be62c142f24e07822a0b0c15781290cb22a6c58e8b3107b62efa702c08b1735380e14f82a5023e2b0a6b4cc35153a35a261bc115071230da61ac2bf1869142e28583509c0311dc25785af0bc537fe20a83409bfb0dc42a94dfb894a34fc14f8cd50b121b3c4fa4df9894a34fa6bdc5bf1af62a4a323c1c309ed0d961a3864706c937de2db862c9beb294c5128233142537ce37a80fd159134f61628b1102262cc2027c2770176013c5f14a31888a2d0a035c06b00f928763b082fb0ec91f2e50e876c8ddf036c37747c78f8e1f2a50ec5970ec91f7e3ef87ea93f30cac03149ed899209ec69e49e393c6288c5188a1c93c727b44fc81e313c537c652089fb02fa284a2fec5730bf935062fa8d40960706e4581409b8592026a007c00f1a2b2aec68a4def8a8e309a09bc30f071604da559c4190b7e036422b814916ee10a4216842f07e2306c559813e9bdb05246e84deb88320a0c6224de98ae217f26c5c13d0131121e0098487063e0eec17f8d8b09a5041608280f707e1379e10181169983052c66046d788861b5a6f2c15105e5378e15c8d08908b21145708a1497ab0ff45ea46d78dae3342539c14914e5326e1298c9a9bc309e43824ddf8b7e2fd236bc5f50b7e350c59586188ccb16fc6c445fd95ee17f460d46298cfa1b5c3328b1d07a218a26eec5371b31376e52889fb03ce28926ecc4430a4f149c6ebc5fb056e187a6eac4410de6285a6e9c4950bc93746209846e999b13ec24b80b30b1213d464b84090b5905d60ee852c807f2a340ba803f07e113e619984f8935b37444d68ccd128537466e8822d047e26026e8c93d044e24e26e7c009000a018a6e6c8cd11a605ec4674b6b8012001402f4b6796d62d9c0f488e6866b178419a84fa938326f44e082df136113e624c84f896bb100c5ae4dcb8596026a615c14d16ed2f8e5f18c9098271a8454d8115182504360868c2b021137260bf81911419135e6e284d7075d371e44f831f1495371620a8411075d370e005800d012d37060028dc080ab000c00580c700a937060398d2e8ee71ddc1c287729b7f1b3c0b3849b067d2c9e08a8b269b7b0acc17b4dbb9716174c0534db9859a04745f78a7b07de1b8c0a24db38b6e1f12698c0ff1afd2dfe00e84cd8936059a1dbc3b70766031a1ebcd3107ae13343e840a5888a02945bf861898af001404b48ed9b6623b21b9c37318ad35f605a8d7c976317042de848315ea2ec2281c5070a060a926dbc37706f60c6404a4db58832179a4fac5af19de16a24f5c9eb13ea061c4eb4db39b6636d40f589209b6b243c6d9c1f103da2412476c8ef11d207bc4764b8b872e11821b3c3470712023c1b386478c8e2e2a6d8c4450bea18626d7c0af018136b61d983b50b5d36ae1608b4a94030e745004da980ba2c3a6d3c349050d36962df8a93176e10b42ba86329b470e341ec8369026b1af409a4d898c0218ca67bc1fd1a2d307e13f8cf6982311142d18b4288bb16fc60f40678176019a1eac2c3163a2a6c1ea4135826a0f4e1e9845c879f1a8454d8c1086d319ac6c486a5079e0da21a5c34b050d0ca621d832899230fd46484055882e0152075c3b301d530fe2228c3e864b0e2c192439b87f60e6c6c44da18b1216ba65bc6bd18b30b1454d8cb718b135e60398d78996f022c65b43d9871a0f621eac133026a108c1ea4d9f871a11841ec86bc9b3b2b0c1514c6b884631ac33f4d9b89da17aa6ccca9b163a18ac3168423026134be10b8d2f0421316658e8a9b058a)))) (q (q (ReplayFast.packedGroup 6 0x325c489846708a60db41d0829900fa1bb221ac43507ca10a4173813d029e054c209863314bb2dd42334a3f82a6053c2298a3f08c611041bb8db7182e03b600280ec947f10fc2fd8ab0946f12545ba846708862bc2489c5bf059d0a6614d82989213244c48443bd823a311a12ec5970779029e12e80a6945b01a41b88e16941f15d465e4629858618a2505c0691b81190612a86408dcb0fcc3724135871604d2504c3f91c2127be2038dd493d702346d143dd82960f724cac5bf132919461fc8b3c88670d346f7432988660ca20ddc01d0375143e107865080f301e428749db9b2a313a4ebc3f716dd015e00180568c83023c32049d5881a30fa3c0c1210f01236e2208d668a5b11dc23f85c109ba14b42d7470b872e36ea37fc6ff0842107c38546ff86b62fdc34e84230dfe183a456c3991ad1226608a841a912b0064614489381761ce2445ca5d140a0664456488987321faa2aaca37147d067644988890aaa06740cd888a9113224c4448a09033e283a449c895112606140c3889891272254449818d145922560c1818b031222521e9c3d311b627ac0c1818b13dd0f4e4ea83d3031e065c50549d593ae27540ce89da91b705ec0c088da9757226c0bf89f6810b141c0424b9f88f238925cdc49117312dfe23d8baa96cf09645acc2ad05ad272e2f789ca969f110c2368be7157f104c0a74a5994c22afc52c4b258af611ba58bc8ed0f251b9605d86e4957f0eec4b641439c2a050a4e8c2b50c351bae2db86eb163124ee2cb89308ccf09cc5bc43cf87f2199c33484d50ca62cf44e88b5882670454099438d857a2cc2049c09317350da608e8cc0825f04541c6808d06d20f3c0974939927224ec11989429517289451981e314a12a266768c9f11512a0e20a827f18890e3e1f9838e82af055c5b34a77833606245064a7188222e7a4e8c59104ea33c24e2c3fd1c1926860df8b7e933326646c34917858a339a213c4270852325a475c8eb11f2079c48b443d885e10f23abc5fb0ead26762228b368647033c1914997856a0acc297451f8a4a147a4cac4110bc5264e2528da093230bc417b813d1a9106ee0dd8d12931f031c0018c56931700cc6e780969307240c47581df11f125fe22f83d1177d25ce0c78a0c8393072463681d28f1b05dc3c6497193a220e44c6470d80020bda347c2530d1d0d8e38686a506c5256e2fd8e0e92b30e641ec48df8bea29da46dc17d145923660898e0489272cf47088475892611d2468c2c1193522fe0a586f487370e6c5c5486f97162a0c095486d84a202aa435cd99162d1b562088d9a8da704546b446ad85a2053a34cc42302511a4634c835a8d1f2dc4315468b84f21a2a346c0bb0d59193e05d8645818a257a20ec3a508dd0f765a78b24864b0c941ee841d1885164e2088b65074e13ac59084410bca0fac2c945ed811a0e2c18780cf18022d72201c53b19390c8e201804b0645164e19c8dff0946317a1ecc1150116164a1cdca83025104d6046839b07b204d226cc5c109b217aa02ec3ef14e201742f68a8a8c47006c5f945998c9e2d622c9c255143d14b620585ea87a7283c0c98a08825f04bc35e83d289a7178419044a7975213da033c11507f2019a243c171107212f431c43a38746309a239c0d109fe186a238c4ff0b26058209bc115026d0d960a786f485ff0e9c57742df84a2023c18783648417320c2a681bd885a306a015c5010ade14b200bcdb701310046015897d002212344e24011805625f400881dd002e020446f40178a26077400b8b031c35005e0ee8e328027103459b4011805625f4008831f002e144c0ee8e1d1bce02044274011802e00440f1802b002606f44ba820b11a506f6009801700221a340ee820b037a236416f8268837b08bc11b8235119e238c5ff88b0802700440f1802b03ba06f423984ad002625d44698981004606940d38c9d13420bfc4384013837a12b4239802b03ba166434681b50346260c4678023193a004c4c542ff802626ba0dec179091e00440f1802b03ba188c0de82ff12ea234c2538981004611c40d28c9d134226bc2e6848709a619144ad42ff8c4606f40ee868d0346233c17f89388d1b00ac4be4623802200ac0ee82310d1a188c0d180811199188e04088ce8b33166443681a310d516660d681b712e1129e0ee897511a624f400e8c28837b05e400881e3005608c40de8471136206dc4be447183ba21ac427885f05ff008c61441bd837a236c36841bd891e38aa00bc01103d226f2009c5cd091e068428c85170b32188c23840118056144c0ee8973002226440098e291326008c0f7898f036a0582009c0111322129c4ca848f005625cc28981dd05fe06ec0da81bd10de263c4cb80131c36005c71842ff84162342008c4a705fe00ac4b981dd04ea00440b08163004e007424d895910de2a244cb81a101ca1c8a2f4c1dd08b638a2008c02b12e6144c008802b12e61a3c4c981ef131e06e44cb84a7036e0bfc13a8513133a17a430485cd0c361fc2347c179094e265424782ff063a00ac4b9851303ba1a340088b031bce068c4ce899710de25fc2e684ad09a6121c46880178da6256401180168d1b144c70e44a7805625cc246c1dd15090bfe015897303ba0bfc542899485ff144c0158973117e0bfc2538179036a06e44cb8485034625fc256886f063e26440ee8011133a) (ReplayFast.packedGroup 6 0xafc4ac4341858a0d020a1c2cd028531160a78c7a93b708440ec89da8a230d342884c4385663422077c4c901dd16562ca821298830ae46934c3f982e072261ec3390626155a271c52509c616125fcc11502522fe432c4c27822a272a60bc0031c11304e17a8b35966a3352600c2c512b11a461a38c130d21279e1cc808b13ce32aa5fbc63d18b92fce12a870a875b34041d646ff8a2a0e6437f4bf197aa08ac5f04bed887210ec1514beb885610e430e4bb18bca16f42d746a9811a0c3c1c586a891b30454089ce05022635721a0c8d916950cee19d8340975f28cc1738a4896f709644ae47e3855e1f8a13ec88d07b609f25acc24d12c52b2e15f82531b090f9e1f38bc684b7096c5ac4a9d856636e253ccb4507e1288e1628ddc93ef18041b949f184aa26c21b9c11d08ae0b345fa837314f51d1e2c884c313290e761ce808b0e8e279e54e8bc8903b086c1088a791a590a6603c82988a7711042038c3309322cf229cc5370a7220721e6c29300f210fa1b6c53b06da344c1e649e3880e348c53c8b3c93c3104c0a480d90215267601184cc8333227c4fd8199149d0f4e57a861a8307060c1e949738bf6066c5a140eb881a03aa4b0c0c111cd148e0c187928053148c4438b4500522ebc61e490d800638ba481c22112c1230e461885701ca240a21ac5fb054d063e0c78914833710bc153418f886a24020c1c183031e06cc0cd8a2f02f628420cdc17d12e5060e4fb89f30336060c44281b313bd063e486889b031e225a486c195188123fe68888ff1ac228ca47fcc9503c227ca3e6c9e30f9a23fc0f081ef13cd23fe4f881e913c11f364f18a2303e21f321bbc3770dc631541bc438d819e2dec32882750d560bc454d838c8b3f11142fb859f0c3923ee15a8cf48b330454067859902491b4e42b88f3031a243221ac1e11249078e21a81e30da623fc0f1c1ef03c623ea47bcd5f13610fd620c84d915ea2ec46da40c78016000c06340c187ea030241ac01d106a32742f24403888a2a14201899c91d3077c480469f8a0215ac56540c18d3e23a40f388f680f70034003807a803703ec00d80c097b336bc21f4bd18002074a5a0c0a3013a22e24cdca3f1b5e2fb24c4c9cf05d628f227acb01059213d455b85c50c71250e1cf8b268eab012c3aa4141858e0bca08dc0330132025c08d814116d524e64a1823f1271250e4cd89890462250a55cc55300e231ca380c2610f2910f62fd820903ee186c21e82a71586003455c46e988fe1ba2330c29f16820a9224bc7010cc204aa19fc497067d2e4623d8166966b07dc47245ff8c0217fa4c7cdc3131d243e37a80c68c170eec305456397d62e442b1469f87ea243a1acc6610d3e0d64094497f85ae19f43428b1d166a25fa5b8c25105822dc45e04b6f83b63154090843e86e70f941b94b6d84fe271c2f24b3d91521e0c5644a87874a2eda4d3ca8719210ef616683bc928300cc1b8893d80e6025a42fc85f114e250404e89a690bf24f405080a310bd24f6438809f1279056e245819902b5209623b88249623166c2c74af19b5a178a530c49b037213d2308c421084618441ad4a5d808a227a52bc40719ad0cee19d84fa936f28cc4a98225142526160018bf090eb261443a89b6947f00145ec4a379a0634ca515c40b093216942f144998932125c59b4a1b873e1efa4bbc40715a124862068ad090eb130c0c681810bc621d40dd89769227128465248ef8d9e0f1a098c131177d0cbe1978bd091cf072c1e987929147122c0c084ad09a1222625788888677126419d4889876a125462445518ade14042a846d383c2248221ac90f11ee07a448243f587ea23bc0ef88fe87eb078c0f688e686db2a9c6fc8b368523098c69a81ce80eb04542f78b1080e311dc23c854e80d704f46c5845305ce0a445ba836d059e18046c483e500d604e421f846302a501ae09e82e702a600cc01d813d05ce0b3c1488b751b12170c2e283e50c020fd42e48d8b06da01c467e8453074a118c1d0807504da09bc14c806b051e10d40a78219039e29d407e8a170b56341c31846339436297c0c688ae8c6329845158233143510d6103815f0a222da21fac13d05ce01c40a78d8b0522054c1d2826f0826203c15e846486eb0fd45b64291852201c409e8cfd1b16114c173814f02a610d46ba8aef082609b413784671b5210ac21683070c6218cc1ba83f1017203d408281cf040a081c369463187d618c41bb480f8506244c2f546ed9ae21dba369c6d31255090e08a82428da724cc1aa892c8baf01cc04a43d98726228a148c13d05ce0b3a038c2e71b1604f403881531aea0b3a078c80b05f6203a038c13d069e33f417382bd04de07140e1807105220a3c0a78153082603c42318441018e305c2eb83070dda0f643b486d30f910f661ec8a1d14ad1bb61cc862f87261f42232c8890fd60f643b5434f8016003404a40f185ce04f416782e7027a054c0a784131b16114c21a8a5d087e01d41a7809480eb00e401e84650c5e0db4233407185ce09bc0dc81c3038a09b46c5813d029e054c2098071021e0f9c01c8139012a01a403980750432125451b8a3e80e30b9c09e814f02a6104c13781b9038607141368cfd1b1603c4034807300e201d410c8495146e0edc51f40f185ce04f40a780f102a6104c6c58095007a002c1368cfd08a6031c1db8a950882)) (q (ReplayFast.packedGroup 6 0x4d640382af0255039e167835104be039c05d8135180a09d43db804b17c504d605d812b0cba194c3578c910f4209dc63440e7817610442c983a709d609d42f183eb1bfe0ce402182f9026a039a167c6450e510a3e05d8968850b09444bf425f8f7e0a14147804f076a0efc1e785370bf60b042218cd105a20b3c12f8a550556154c6fe861d0c3e0d844aa85910a26022c1b343cf988e1dba1dfc6ad15f90ed6142828f19a2013c12983b50a6e2e541dc80c5088611442fd811d077e0f0605d8728877f20b44b6843f06d6154a1dacb9511260ee4062844305a2258c1368dd70412232a147c7bf009e0a3c1da85370f7a21ac3ae43b58fd229bc35e8a9b186a1dba147c28f08320a143038253067a0b0429b87bd14de1af43648b1d0d0e36ac31582d90b7616e42f9827514de1b2432680d9063602d40878043073e02aa1d4c2bf0ef90a3e394804f0f8a0a1430383f90f7a29bc35e86bf163a135416085371b5618ac2dd85b9051d0d9e1c087630d620e843b0425f972a097c1b382b7146610f449243678eba0454161820d16f61eba19ec04f0f890c6e53786bf09aa0fcc5858475077d0a1602787c3055e0a12169cc8f078109a615785ef04d21efa166c2af0fe90a3e2f98492851b1f143de8c070f850a163df87c30f8a14dc16085ef0d1d09a629b82c10d1d090e15b8ca8809f013c3e04215861e0e0c3508bb4841b0ab43d7420b88ee139467f4203920e244411e88f283ab16443724135960e2822086c4af098a2ada066c2cd023a0aa2027c565009e04341dc8a1f0c02306c2a48545041611742df86d7019a26545f28839026a144c24e85511a8614c456e8bb7179a04042178203041a0752101c513054e1e6c0eac32103031d443cc815387121a4209ac565009e1174168810d0772287c3008c1b019a16fc5f2899504161b5c2a48535026a09146d2857504d204045e68429085e054c4c9820303e60a9a0a9c5bf17ca09d435982bd02a60aac169867f0cb606040ddc115025106061b3876282a71acc15e83b903020cf468f81530431060635982bd0c0210642df8455079e2b0c153815383aa054c3a3808b048504d61dc804f021a287c16885650c0216fc066899508ba306c41c8be504161b5c2a486b308aa16141d38181051a0aec09a82151a2612940dd80031b5a0c6c082824b130226a40c68870842b085419081bd8032373c03e41358c0204d20c0c10d0aca013c0668585074e11741dc8a1f0c02306c41c85bf17ca265410581811ab206ec30085bf026a092c3694181821a159402780cd0b0a0e9c4ca845d05a20ee450f8601183620e42df820b0dae15242a2841908aa0a145bb8429085e0f3c56182a70302086c0eb807d003206f20c0c08103b606046e78320850b013c2df83b90aca043422e8a1f0c02306c41c8be5041604040dec321026903361058de908aa16fc20c82d10772287c3008c1b0a9213ac57b83b5079e17f40de84e10dae026429a86b3057a11741478839050a33c406682ab02a71d7409bcc370f7104d63a887990f2e045435440cd826a075c0668df91342043c0658137149a227c04f8952819b086c03e80cd0032043c0658153026f0abc3a387db026e1f520a9cdf10f2904360278565021a09d43008c1b0a9a14d435982bd08ba10642df828f0bc62cac0a983a9055e1a0c4f587da87532c8c3de4351855e1f0a0c0c2bb162d054e2b282d1009e180460d854d083216fc22e810d051e178c5958bf510721d1c3a881810aea0d4427f820302a621d21a8c75105a2054c3b9897883031594027845d0b7e2fd4168860118361064086828f0bc62cac3a8874710720fd40c08351041a054c1d443518aca0b4402784190b7e1174086828f0bc6060425281bb1a7e1b3c5fa835107da054c08541818aca013c22e85bf17ea180460d8419021a0a3c3a888390642040412589a912ea06044c043f58ea21d1c16882bb09fe0c8408083a98496268a1a8c565009e106422e810d07520a3e3008c1b0d6620e427085dd0ad615cc59f828b052a186c09a81630f9a1ecc3c982af13f628cc0bd8a12826b084c4ce8216821b180460d85490a8a1534359845d0b7e11541dc828f025a0ee459082bd07ea043415786830fb604d43ea428f8c02306c2df854d0a921514359845d08aa2fd41fa8747021b2f942708b2108320b441fa8153137a0a3c2238b5106a20014076810c879f002c06b8c3a850b0aec0b182850a462b8c476428584261f34291404f8aca3124394804f04ea0b4420885bf17ea0a142c88c4b1739013e35982bd079e16fc2c986d50b7e2fd43a9804f0ee10f3e06783cf174906f62bb856b037a2f322b2c7bf0aca203c55986b3057a2562559c3b90eba287e20c85bf08aa036455981491bda2dcc1d08429085e0fc409f832b131e2782407c7bf0f7a0fcc2b2841905a2117c36186e11bbe054c12f839f143e2bb460e89b10a6a09bc2b484c3101d287e3ae8acb0f8515961688c4915b615941288ddf029e1c6c5db811501160afc1c08a1e8acb2b6c20882d11bbe053c5798d7b15260af42168c1b0a6a094462782af0aca0b5a627c9590e3d2b6e1688ddf029e2b6a624c6451bbe1cfc1f9845f0d7a2a6c61a87168c8b02ec16881550772191256dc3b90c9d1d1e157876c8d070abc3f345658a2a19fc3418b0d0dc22b6c3a38564988f) (q (ReplayFast.packedGroup 6 0x35bc22089f7057d094e02182fd05aa09e4382825305fa010c16a80b1080e0b440a78af30ede1a5c3eb425385fa0b5403c804304f21c1422089f7008609e43eb8cad05861a0432486df04a60b646ad824114010bf603c82d50fa20b7e14382a11ac90b5602180790e661cb4263839101621104014828705aa234439c42d591be24ba15fc07900861ccc382873880f3010c6b780b105a200a403c42a18c4627ba143c4070882332c03e8a3f11b501e6203844108ce35b41b283b308a204742fd8dd9087e0a1c04087af080601e415042b78f961daa066c6010199056e00a815a83ff16f4588408583fe0212157c68b00850aa635d804280531724014428b87721b9a13bc8471089097e03989908497177466641f5994e186a09bc38b064502c605886f4825722c4469809d109d039e22084070436084c0368d7681a71bfc38d40b18f86032409b82cd01a602c40a48d710f21034e15780b1029204dc376406f80de35da064c2af16e2010a058c7c3008604dc15780b1051603242c88ac9016a0bf415f86f90edd032609b804301620a2c16f80c9080a1bac1d440c9808604dc058828b05be0abc15f86f90e4102c602182af026e0b5405a80b101ce3642058c44101a6295c09b82d5016a010c12582bd023222a406483010256101c05882af0e520e9c08e844108a20b4415b84330a9610e45f6832905520aec0ff81f50afe130c27782c30f2a1a045c2424b80860abc0dd825e8193101c22082d501a622a43c1849908ee2a9c3118043130a02d415781370b920b44143831b02ee073c3ca824b05b61a0432980c905821ce2069c2d5016a010c15781370b22034c13b8d9081a7164416a80b501a60abc33f825105b5097e384867f04bd0b5608e844100861724095845119da2b244bb85911862349425186030b122d446b782d5057a0aa46b6807885ab0abc16a82af0cfe196c58686990c190a2e02182791b220a2c38a431b808635bc15782d50cfa2c745e087c485fb0abc02182d50cfa19fc58e865b1782049c08a876e85bf0abc02182d50cfa1a0454d8b1d0d6e2f045f48b310edd0ade51f828519d6025a12fc2d51782364209bc25f02562bbc1c082ff1aea0adc0a482df057e022c099866b0faa1f6c352813685bf1e2416f8784856f010c0958d750b920b4415b836484bf2cec12f81490eb90b3e4a982251465097e300844105a20dcc1b2412b8f8604ac157814904bd0b0e35b8c8b1afa1742095c2c30f7e0b3c09542f98e0a010a095c737008609e46f08441080e0b3409542cf855e010c5b8813e85870b440a7844113ed0ade1d9845108820474300843f00f2336406642ad950a2a22150c9830af623aa146c08b011e1e1a095c399167219fc342865b02550a2e157811505861b2c2f78591159202d4574412b86b22ff409540e78256196c07342698a8e07642884137868e04da05ec21f144902965c9877880871f04014c029008602f4052875d16762c143e140a58052010c05e82d1088229c2021c029017a010c0528765022a334412dc3811ad1029605e80430fc635c43ba402984d2096c14585a308162e242228b4d0d8a00a42fd80a48517010c3dd425b817a09a402187bb0f7a1d7408a888705f2168c222828b058618a4150841f0f7e096c2fd87af056e18841ca851308c233cc1ab428b8f8a168c222840b0b7e2bb460e85f51b6228ac2f1861d0a022be41458b11090509a605e835104bf35c43ae413787062f4a06ac29f191a0a92069c2af177902f602180bd0086035406940e78cfe0b3a06ac7bb08822dcc3e187bb04be09a42f78441179a0e945b280e705821cec06a873c81cf0abc2208411026e2c642c88ac914ae2cf405a828509320af42f2827501cd0a166e1811884d309a412fcddf0f8906ee32d812a827f1bfc3f740d38086034c05ec0bd0f75034e3e180d30f7a0abc1608284826f1c0c34382ce81a7010c06980bd026e0abc6ef87f4826f010c069813f1bbe04da09fcddf100104de2058b8b10de1afc05a865b0d362c340948421084629b417c83cb0b2218343fa410f84a21c2a073cb8f16260b541ed83d1171903562a1836316bd034e6ef87e4817b1b142d184450766115c08e85fb12b6187430c82b7155e00a41e2409184622892027c3010795010e3e0825f00860cf4027875d012233441d28dd9041a04da048c75d1c0e1f0a027c04f00861d7405e87bd067a0b0c53786bd15362cc406980d507aa021c08a82a10be217cc435853504be181c07382ad0f5e090c04885910f720e3c5c187b681cf29bc35f865b037502f6146875c812329bc35f869b070a14fc048831b017a18ec17e86a681b317042de851e8087013c073813f008609d419c87c514de1b2434382c116c5010e027825f01ce010c09f405d89da0172021c41901b21f1419c8a6f0d921a1c32682c116ce1ebc1218591161602d402140ab872e02aa021c10f00860e5c4364339972a1ef209fc0e704be0ee419c80d902922dcc217813f1bda0e94604898f13c230844c54339809e1f143de87c314de1b2434382af059f0b0459940e78e52097c16780e719a20e0422b83b91bb204740628081041a17ec05d8443025620a432e865f087e1abc34e83450ca230641ad40e781ce1ca213bcdf3025504d64d3812a81cf02ec02780e70b22194435a86af0cc61bf409a8b190f85) (ReplayFast.packedGroup 6 0x5163f08144867b072c25d8cfe816b02d40e9432d930e0cb4577433990b6027445b40918122254a19ac1f304d509761918a2504ba0c8c512806b937a01ac194c22f14910c8e2868300863708fc4a98ac71be90c060fb8c6485fb07ec57142f98066018a16dc94102fd0b5e1138a530dc605fa10ec21d14490b060518a4c857f0b5c512423582020552104c209010105fe1128952805f020410289fb03ee28940ee824508b2227c1cb8015149a05fc5cd86710c860afc4a9802f046a08e45298575075e0c7402880e3137a2ebc0aa42bf8102077410289fb173619cc33d849103ee28940238a0f1496294c15f8233075e284c18e8acf0582293a16cc21f17fe034e0698a3285af087450942d18442208c512407f9466006456c8a25043e28cc011806900fe07ec512821d142628b4069417f93f6227c420884302f206640bf81950afa284c520833515c10b062ad8c76857f15642be8575149e294c18f8c76857708b452942af9342086a154c0d3144909e61378ac11be21c02022ca25036e06b410c8a13008a0976118895284b70dc4548425983ba01fa10ac0191a41070e11f8a5283830e1c1c88812835705e40e181c1036a06ac527889f13f6284c2458b99198e228a106c20d0e320134389420d80921d520c2c18702f60614527825913f506ee0358952824f08e44a940eb8f0a0bec3c540d38442294a025c04b057e03aa05ac0191815012e0258083856a094a025c0eb0106034c3de81dd05761eec05d83f901c603140dd80b51896257c175804b12c6045409386590cba2a6c3298bc9013a03a20ddc7bb0176038c06285ab18f225ba05ac14b12bd020e07580d30f7a077415d86f505d61bd40a581dd055a038c10a87c5041a02d451f8083122a23c43e185ef037508365648591041a1f0a10ac2d70ed906ee0f684970c1d050e0c289de825311ec71040d381a604a407581dd028505265d789bc827f10343dd40d381a61f9c0758149027e309c09480d30551052606987308253034c12d4093858a142404940d3827e03ac0ee812901a6050e15a8b2e81a7034c0a1814d05b5050e08a89cb0e6d034e06985a70e2a0ad40dd40d381a62af43ae40d383ba050c0a482150a5e034c4e785170a321d3210ac7370e2a17bc0a583691942302454380870dee1cb410a872e82931eec0ee85ab0292097429787370e6a1ccc2278597010224c212ec7bb18121cdc39a872d178a1a4c12e414982961c52069c14b01a61c7a0a1c6f515de052c1c0871f0a320b640a14129827e04a40a4420d841a22620a4c0eb00520abc13c82c102922bf2160c1dd05760afe0ee8b2e855f03ac13c82af0582077401482bb0f8e16ac15f89ba829305243af42c18dea0afe0a482c0827f0b443f482bf027e1ce216fc51912650b6e0ee8b56827f05342d38413027e1fd216cc51906b90b4601487390f9e2af43b74129822a04a2075c0eb17f20b4216ac255049a1eaa169c2d314810b4616887bc85a7343c524406f876601ba168c2530e5205341688b56827f04fc61b841d0fb90b460a682b3137904a60948c590cb108365be8aea826b01d43df40eb841a03ac12981350f79087e10f8952826b114422187af057204d420388410bf601bc492413581c604d2075c20d04a603ac3de42c386860b0a166ca41051f0bb44de40eb81d60b34025c76d05aa038c0258ba716ca164c22082e9026b1eec062828e8097038c3b0804b05a61eec05d8134859b038c0a58b15059903ae168876b0eda1dbc16b87bb017603aa16bc44105ae2d9416a42d781c60b7c3b042d58dfe1da2169c2a1050e2172168c14b01c622fc166c64f0f750b06014875e857f00a43e742af80522e543af427980521caa106c20d00521ec43938abd0eb5083613c820d0e7e0aa655e877684f3083412dc0290fed09664d0889e841b0834129c0290f69083615981bb0e2e05344de41bb829626f20a1c611083503260af820a805306ec15486bd153630d4014875c808710345704029805206ec15486c90d0e1afc34d86bd163a010c2db82c1019236ac5ea8df717ae14f42a0841f0be20e5c536835b091e146a087cae1141900a60dd87c505a200a40a18087021d06ee01487bc81930b045b34079874a2d3a014c029022a04b406482d104b62d3a014c0290eba03245ca80431ade0be43df825301922e8403c87bb0e5a37643d7820d04b206ea129c0c900f21eec17d8ba1088617ec6ec8081125630bc182861884a329d46eb40b196fe02da014c02904a21f12014c0b100f2010c01480c51ade369c1e0896481d70fdc2cb82d281931f0c06480ea84a329cc3ae40eb8f862cec05880eb04a61dec539804300f2341c0218743017609e4128425381620abc3ae80430b2e01e40148252855f0abc39440eb859a03aa128cb0907b62e02075c80701d6094405842538292328a128c0430b2e1dbc57382bd04a2257463582d681d702c4075874f04a206ee021827901760b6c0dd867e81d70abc39c40b18f7601e60588115115a01e2058c2530eb901e6058807917421efa03cc07901d604543178d6881d701e4129876880f302c42fd8079080e11041d984511ada37644ea87af041a100c07585fb124a23c430b893303ce0f3448042539c3201e6168844104a6311415f80790086378422089f70f890b0e63e82a480f301e43df42bf8086))))) (q (q (q (ReplayFast.packedGroup 6 0xac509809d03a209d415780150a0237f45b486010c6a0af4169409d94660054157850106e2300a015ca1312a626dc130802b013a08ec1188a49144a0b241ad409d8386254a015c9531426070c50989b704c2034c00a8261005614bc04e84a10c7a073a069c953002a070c24a802a817b11dc05e403f896a2b5c24a84f7082a14044448c4d168a00fa05ec47d0a6102e640a88190706206a04ecc0d170e0eba044c3950381014602888b6808f141c0234051920a028448f40478bf62dba022c4ed09d6018a01dc8c5123a0eec491402f89822bd200cc49d1ba5005600a802f00320bf44924019805e00640448015155a28cc0d28a5300760bdc178822d008e254a01dc02f003202240d48a4f14a20054556857f146615841134035845a28ca017c015003200bc01a804504362a8a01ac035011200bc519801914a6014463f822b045a29244a9803b0e1901460178019002a28cc529822d0db2254a01ac02f1466006404e8b55017200d40284045946602e44a98cbb00890276017802913f6294451981ed0f62086c00c8a53045608b45248953007626f2044c02f146600640448a53045a20cc4a9408989762ffc4a98ce3008901464a98045813a227a017c01506ca249200aca51003200bc00a80451466158452781a9106d011600a802f0ab2294400c81a3008a294c25d8cb1113e20dc0b98a4f00a205540a481a1059901460d1826e808b068c2ad8837149d00560178a51003200545198561149e02f45698952802b04f402289fb003204f40d6889f144a29440f381af149e056c3388643005e156c529855f149a00540bc855900521ec410c8a2d12a6022402889bc805f034c0178a2500320114519822114a602f405c895281a7034c512801905b228ca069c0d30032049c25d817300060584102892482ab07744868924824f006401780d3024e05241478a41106e293c0d08ce1113d049e5298a2503ba24940118c29024d034e5288a25003227ec0f380d31466084c3c981910326227c0d98a4e81a728944fd802f14a2079c00c80d302931c043c940d3859a06540cb8148805f2894014801902aa00bc0d181a714662a2c44f87b1017a085c4a980d3145a0b02017c15514a22894014801913f6079c3d88219042606b4131802f102105565128019027a28cc0aa8bff043d055609e82a9146505265278cc9113d04f600c8839144a294c4de8237047206ec524407f896a12aa01dc03b027a34e2023c13d1af1006603f8019008e05244928a33142605541128953038a28cc50982db039905fe0ee81da82ab28cc112895302aa227c0e3825e8293011c15f8a328123284c122806b845e0522023c01900fe01161308b2e8033249400c8a3314260114023821d03f622540bf4047808a01ac00c807f046a072a022c06b003228cc509807f039a08740fd82d680332494035802914a201fc02381b700320cc44fd8a2503ce01143d840479426011c102802318520612023ca4f142627ec0e780470ab6157c5298a4d0646283c0484047830e07dc0f382310356011c4a940bd817a28ca113c0290f9107160fd86e3055d01ae492806b14260ea40e2421d843a28ca0e2ca51142628cc1128953005227ec0f687b1042629740aac22714a6028c526857102a901ae49281c50ab201ac0fbca2503ee09b2035ca1300d606160c28952838b01fc0e28a51030e00bc194418784c602020c2c25d038505b619c890482ab12bc12d405182aa038c028831d075d01fe13c8a1302da0ccc4928a33149e061c3c9807f005229442b087a7030a0e3c17c433384f2284c03f816d149e06145198187005229442b087a705f200740ee8a8b02ca314449242f99466061c52889fb03da1e4c10d82db844608945248953058e35320c2ca33030e12b40c282db124a061c17c42db83ba2a2c4928c51107506165288a330ac20e120b6c279142605b444f89a102da227c5288a33070e06143c9821b05b6293419b81bc85b70b6c1998355149505b603f8a3314a205b44928387030a0be61c7879282db29445198387030a05b43c942af844e294a0b6ca330426089c04e8a530146254c257825b149901fe5198a510ab201fc2e482af149e16142bf84ad090a061c11284cf12a61b4433a816d128208720b6ca33030e12b40b6889e855f28cc52884eb070e06143c98391113e0abc51982db884a05fa03fc2f9149e16142bf83b505b601fc49242db9466061c52889fb03da1e4c16d8212876b156417c8a4f095a28cc0c38385124a0ea60118a33044a254c1c78c28870b227c5288485146627ec0f6815b0f2619cc10d809d0cf6254c2688047808e371a17cca33070a0e4444f82f90ae2293425784f914960d5452842f994a228cc1c387930b020cdc112895305f2109400e821a8723089c529857105810e3e0fd821c870f07740f6892519ca27ea1c2c18514650de600e8d1286e70134405427984f224921b3c0b307e10d6e62a855315be1b8c1ad436182c6058423c8c8684f30d8413c81f704d50ca6014881084f30d845098a2504d6081413c8328846b08d44de436186c20d960fb808086c70b8c65a43619bea15d45288a13144a29341aa82311496011c4a9435d8646342a1adc4b906f10d161a28acc86b305bc0b88009155503d608180f507e10d5e2ce8ae486a311fc70043478a5a17921a2c4571c25) (ReplayFast.packedGroup 6 0x1af454d81c31bc60af43ae8133811604ca0e1c1c102460ad40928281083213640a2809b0102070c0b884730f5e21fc472891911ea23c4173817d0f4a249a0e0c1e70246026c3dd83f30263070422f412f8c7e117a091c7c3039e079c09182c90c0218dc29a854d025e1ee2091c7bb07e6117c35f865b03ce226408a81cf024a04c43e081230f8904c61f9845f0d7a2c7454d82810f5e310c15e81310f89073e3dd83f308be05140e7876d0fda0e7c364864d1955073e0f387bf0f7604540e741e7828a1d720edc14503ab1dec22f86bd18b2201a0e7c39f07e6117c35f869b0a2a30941f9845f0d7e2c3428a835f0c1631ba0dbc77d0a6e2f843bc4125836e1eec53787290d7e196c08a8124836f11640a287bb0e2a02ec0db412394de1afc09187c2839b245c3f941c78c4a16dc3e18d93177d070635e81c10f8907165e587428383288c3df41b7818a05444af4123961a165c2f7812315d504266fc8379021106ae28f81ab0381017602e8dea836714dc58f41458052021c3da413d8a2a158a09bcc970641038e2ca821a819b324c6ac861a810f2af412980870c02038c1658caf0c6e15341428cfb0199038e0438dcb0f861efc07185350e5229ac36186e1036d038e04382cb14f5029e1f085c315a1021e16381b3056a04742fd82a3172e0a943948457010e038c04080a7088a011c30f40a78f76031405d88ca810f0b1c08e81b3056a17ec15280a703ae1ca453586c30dc21b2432687c50f7e0e7c29b82551692159c289813d1b4e16d45f98261026e021c0ae8144827b0ad4608813c814f1ca453586c90c9a0b1c0d982b5023a17ec15187bf0f5e0e7c0538087023209cc56181f4827b04f430d40e38486149c2c8844501c5070e60284ed04ce33fc2528169106a000c0bb8cf88383057c24141b38f8606cc3e241bb83ae19820d9c1bb0e5229ac35e8b1d0f8206cc5ea8bf104821c2a0ddc2c70e5229ac35f8b0d037607043ca8049049a02aa0e0c27f04ce3014178859105562baa0ddc72914d61b0c37087bf0a6e06de12a8bba819b033454e83bc83672f843e041b1925e24642e68936835f093451740ab94d6174c05541238d761afc22489c502460d4a05cc4dd068d022604480b8835b0cb455341ab8c0a09a20d3c01b1a09069600d8d26834316f41ab41938bee07fa0c8c3b71335061e14881d080bb0a0c02e4185856a25ca0bcc52d186104de1cf8136827b07543dd413784aa15a42618c8103a503ae419816f01be2f1a071c6e50f750306521827702fa27fa057c1710305020e48a88e911e1013e204804e8037094c09e8b0104a60ad400d82b304a5006e129801b029a2d5a00dc13d04a6020c22880c107662bbc37a840708820ba417582e10c0201bc31a863707d6170c4bb898500360e841b8836b1aae278c29d8a37087e0acc1498960803728fc1d983ab0a1610fc0578cd700360f0c19f85a8818304f4129869505561eec3ae872901d61f02041c13d055635d4129869501c6020c3b58c370fb1020e0608253029a3744594813d01c6020c0bc86951aea0aac0c280990b561eec09b85971289061612980c116521eec09e8d750d2a05346048dd107020fdc04181790f961d8c50e8c38818303043e080e384a604f420885bf0d66061433240c1827a094c04181790556172406086951aea1eec0c3875c81831bd4203844105fe0a8417482eb05c217fc23b847b093228dc0e981710566239a041c13d04a62c04129813d0556020c07187c11a161a540ee80c1165205343dd85ab1ba202042b681370a3224ea09bc1370f7503066ba80c10f76061e0758c370e5d03ae08a80ea8183342c2a28aff07ca18040ee8451018103ae57d87c281c704f4129869501061de409e82530d2a07746ba8aff1a160f940718187165205343dd85ab056e30246e8808107ee0e042b680eb0a3224c20c3c6950e29038e2a2860103ba1144071818701c61a540ee83b9017616ac15b80c5010223220c3c7bb01832bbc22082ad05fe0a1c2ba856d16de03020c2c2e105ba2edc2b885ea82f30ae43d7417396aa07420adc3eb07c20cea0acc38115de1eea0aacc2f0df617920a4c95f1372274a09bc38107ee30241d280eb186e1f6a075c2b701d630e43c4408d8faa1f6c187838b08961014067808d0bda04dc35185cb064904f622c81278556012a074c3f9017603a201bc03701e9034e014877e813b164456487de812327244d780a310f101ae050884c80d309ec2cc4035806a0df201fc393101100d61bd83df085611a2015c049009a1d2200ac02b002a0824492402b946600540158a5305a22492015c02b146601ac44f402b946600ac44f8015006a293c034803f17fe294c0518925149a143c04083af13f6077418e815880d300fc01a892500d201f40118bd0807f28cc4a982bb1466254c01580150a0212ec11480d30a9d00d601584b5007e00d455a802b035206c46a8403594a600d44a9403f802a00fc0d882f105921a7a015c015142600ac048856f013902465098a33055e227c0158a3300d700542b682c08057284c015806b0121027618d8a5280d7091400a809d158e01ac512409d802a254c1188a2503f209aa048ca1314660abc50982cf113e28cc160822301a637f2015c02b013a005456380911449027644f8a33013a0b02069c2c91491027600a89131466)) (q (ReplayFast.packedGroup 6 0x22614485a701360224120407180e21ae2044c3b3081a08741f880b10641010e02785fb013600041598043023a0b1c0758119054a0a8c1398ac30dd2186c100824d0405010e00080d905ca010c0b88ce102de11dc00181671ae5010e0218281009e03641728afd0136000415989ad0aa61ba4038807f01121b3c0668167042e001c00e869f14ea09cc26b84b91a1a10d2044c2110426305c34f8bad064101fe03884a90bf6075c0ec8adf168a12bc25c807f03fa059c30d861f0006001c2ef842901c101fe1908cb91b99010e02780d905ca026c0008289008612a441c86e900e212dc55b807f0b5a0ecc20684451bae29d425c83f101f203cc477832080ff0004027809b00e22adc37484b7107212a414482b30c3629d425c80d701ba0612021c04f00020a2406c82e5056626b42d3807f02e233840b78a8d08ee11fc0018167103e02241d980428113000c3dd8055018e16b418683af0112027206ec1fd11ed0366027809b0bf6000415980d918220a0417a815108a2110c66884111686375c2d085dd0b361764290868901aa07f406f832101ba2ae403240df838a09ac57040dd86422e8c26040d7972e09cc00380d702ce0fc4083832081b30004144804f0bf60acc06c8b79054610dc21880dd081a087457082f50b3e03dc080813704a1037602780010512169c12040d9809e000414485a705662e5c0e282f5020203f4120821d07922084125832080b31c0417a404f80b2013c0a58b2d01be0f8c1b480dd07d20b1c000811d157a0acc06c826508d611bc2168b7919aa02cc49e83a101da0a22015c02b10f503b62f1836308f611fc32340d980b2013c0a5822a80cf10144e14059809e000413a805905ca0bb40a680ff160203b43d2872500ce052406c810b0ea1052620882b302f5042e0678ba50cd2194c5ae87a080cf1eec033875081db0004027845100b203fc208810b029a0bb417281490332036403280ed0f76031405d804910d103b600082b301d906660a48001009e016407f841105660b940a682ed02f61eec06280bb16b105ee0dd844104461b3c10f8b3681db1104577836d01da039a0a4c04f00b2053439440d988222c041598b65074e13ac2208cd51636138c2c181d901b231cc1a88556821705c441b8ae108ee170457840ff809e01640a6834881db15dc190409d915e22941dd8868812b018c442817b111d018e44b8dc913e50166027800104ea016458a8a9305021eec0628095057a0b8c04e8c0900ca018c394409d93e21efa04ac2b31825018e05d8067041a219202cc04f00c61bd417182c908a200041598289082630ac6e8842900b2025404e8001009e114403182c90512104c6e88c2b0852016404a842f085a0b8c159810b01b6035c137812b03f6008c11a82a6812b0a2407c801d02ce11dc23d85c70dde27e41f840598002013c144841308a2018c615842915c21bd43dd82e305920acc02c8c09083a02540de821b0a2637340c0405985121bd402c80ff013b03b40638a6304de04aa02cc289082611445708dd10dea16ac02c80959afe1e5202cc28901f207fc02c832b1aaa038a031c04f08a2000415982890826018c0dd823104ca1c045948c2b0f7610a42158b7919aa2b846a581f31a6216ac6e884130292220c08580db01ae02541398b7f0dd21c1c1bf8199111618cc304853901390526197814883ff07fc14541498b5605220ddc121037509be505809484db1f743fa86410fdd09ae21b82a2837700340dd426988f609ca11acb9104e5018e2098001056618041d88bef05ea18dc6e8842b16f233541f785c519f632241328b750216002c0038a9114fa018a0e2c17102de11fc0058272809f1ef40a287bd046a013c12f87f5038a1dea12fc7c5122e1d7211ac7bd009e0a043ae87c5122e029c40141c78ece044e3f3811502261fa2053c6bb0d7a2c740e387c4809f00045808235009e0b245f785c30b8a0acc580800104be099417a851f014e054212fc2b300020b24580860117de170c06a81d9009e0f8412f82ed0602239212fc289043a1804110802484b7048c3fe404f809e2c0412d425d828a1eb212dc1c10ff90876206821f0439088600480051a29009611182210049013e027824183821ef211acabd0511013e11a82b305922c04000804f04ca17fc17a8bef0a4a029e07e80a716f233ec003824101c5013e1598001046a103402787bf0f2a132412789cd05da28ea027cb0105922dfc02784f514ca2de424c42419a26087211acb01069108c615982f484570acc6624229844a28d2113c2c70eed088e6bb881c84432de466a8ac303ae001c03e80e3093a07d210fc6cf1bf2344c1e3800715862de2012c40d16f200941e580bf14ca34640714025843e0c0c01281f4843f01f4071849f03e9087620686cf00260f2c5bc80bf17222992098c2b302620994607821d05663424098421d857a07b2104c40b0d9e33bc1e5842f0b4a344c0038ac3151d04c609882b3059211640a28de483ff0f5c3ce87eb09961f4a098c13107fe1ca2027c4fb09ea11dc027419f822a32fc40281c30d7502261be808914b6067c51c404f89ea2b5402741f7895e18e20fac2110436076429541ed822a29a40e7c9170e8907060e087c50f760fcc22f8cb703cd070e35e8a9b0265070604d8122824b07040918125050205143dd83f308be) (q (ReplayFast.packedGroup 6 0xb9c1328245029605340448d0b0a6a02fc3df80b710061de40458bc901be19aa05bc7bf090e09ec5218a11099208ec05b40bf890e2bfc2e28d0b0e2e1d043df808b099202dc05f80c10312065450c8a6113bd030644788ab02fa298444240bf80ca3524540810d12ad02de6858aff12a229146a48b7509f6056c27a40af8296053460780af049a01240a5814d145e225c13d8b6b1a9230b43bc404f9006013c3bd40b3990a34f43bc40af8e861c5c3a088d90e89029e3a18717026a1d12019c0ab015e029c021815108322c0401987ff04ca2c0407040338ffe00b407084d902e200cc3bb40af8086029c0a881c11602106401680af05ce08740608d930eb902be0e08419008600b405981a109b205c4057820901f602fc266819c816707041d98b01083200b40d787bf01660e7c63a80cd0d86062c3708b490f89029e05380ab810e1ef2053c0ab01b2031c13280ab016e1aec1fe86bd163a1efc0ed80a7036d031e05580c701b3071c3fe40cd907e043a063c04302a209340e0840d076600b441f8a2f15c228340c18a770316225c4d08a3a816f1de40e688028167093c3df40ab812a02ac1228d0b0a6a1f043de87bf0b6a00f2055c04302a202dc04a82c90112103410e8024808b05f44424033849a022c5178a0d129e29dc0c58cfd112e28ec0198044814b280c5228195115502560168d8e80eb1ccc03a8714808700b4021801b016602940168043034a02543df824f0156012406680c706d22cb41f180cb01b2037413d88030a6e039c07487bb0a6611046fe88770de63482073c65501bf1b845dd40dd90e6085446a40d980921efc403880504f613245b0887313661eec69d8532819b11445db8411136a20bc43d8ae100ca263419b818b1399031e03389b504f6200c03a877880cf01243be8805022a022c13d80668157006c3a287bf0e8601d40a08716814b00b40d3804380861c040384043805a010c1598d268087025402180a50ffe049c3df8801005a01d40a08776814b00b41598d270f7e093c0528049015502960a28717039e1d0a021cb01005a0acc0a080c7005a0acc04a804304ca0bbc15e80cd014a1d02066c1c707fa07540f680cc808700b417989b5057a1efc021827b014b02943fe40438e861cfc016813118ea1de40218716812b0acc04a80b18e02037204ac09501be00b4549842908a2106457080d90161025e045809681bf0acc06f80950ffe00b4693808716021dec4038a1b01160b1459340df8566037c04a8b01005a349c55e80e18f7e200403a877681bf0254580808704bd037601682f681b3106408485e50bce268460a403d87fa00f206bc01b05ed03365ea877c812b00b4159809501671c0417b4095805a0acc05982f7081a0ecc4188ae1012a081447240c7805a0acc68240b3957a031c3bc80c7157a00b403882650e020334059877c819b069c0918776818f03340638d9300fd033601682b3034a0994607825b0246044a063c02d034e02de09187bc816716dc3df877b099214dc1cc813c816300b404a409792a225340be894a812b26344be817d1369022615982c90c02088203fc9590f7d01c60168dbc80c716dc2cb85cf1781013e02787be80ab15dc073404f8b6e27b2021cb4704f900f61cf812e80732d2c3df402f812a018c6e48142805b013c01682e3005e0acc2fd8e0303f20bb42fd82b3166a187a017c2b316861b0430d402d809e17ec0168cb3088a3764120402d809e17ec00082b3005a00bc50580710072047416383dd054a0764021803d012e0dbc18b805504020f4a021c02f0072013c03882b3058e0bd409d85fb023a0a8c5cb8457005a000403f85df0bb2010a03fc2b3058e17ec08e82a503b20f7422b861b0a52080402a8dc514f100e6038804f18220004016803880e30acc000802f141600b4027809b05122af467e87a500fa249c17288e4805f00b402785fb01360004159802f023a0b1c1b48bc702320a9415180b304e62fac30d86e9075a080402ac1450f560b54667402f809e00b400082b3005e304401cc03905ca2bf409287a2807300b40008281009e30443dd85fb056609d417a815108a2110c66884111686375c2c885a10bba176429086890072010c151843707e2032c5ce872480872e5c1b3403986260c5c1d5402f8bf6026c01782e51362251c116822512e100be14487a5005e05c441c8a8d038a12f415184370862041449f89a5045a26fa017c7a512aa08a450a402d809e17ec00082b3008620cc0178457157a04741638289054a0a8c6088b9705ea031409d803900aa001c1398ac308f611fc2c5861b03fa08041908327005901560008043005e2af41638289009e17ec159811d05460bd409d8039172e0a94505883300fa0154038852903fa0c842ee85e10bb62d0c21384a680e3186c689821a80ab2e5c22b8833050a24f4139803d08f6162c0b384d3068900e65cb80651a42046c20a8ba9000e389a017c2b30002010c5058833009e026c67e826f0132352401e803900fa34bc0ec8055050201c40a882f500fe0a540c9802f05662d0c5f5861b1b6e07f453a8dc5084e0c82038c44319a22d0c5ba802f8bba1764017405599fa20cc6a4803d00720264229809b0512169c04482e500aa13ec03880b080ab105c02a83151b7e167c05b83208163352467e84fb075e0c8400b8d1317d5) (ReplayFast.packedGroup 6 0x14e15c85b1070203bc058404f857a0162021c09b001501061cb839907262062019c39f0365007e508888f032a277a005c00b0f85003e26e8d968017003c005802d0066098406b814d082202e400f804109da0324184802519da0a844c28177030d010600f800f001600cc01680b904c2035c0a684110036114402083b308822bbc0d082a1050e22041d589db0b4a0d0c241815d069a2f645dc4041806600b4130800f0036002c05c841101ae053400f8c0f0082010c0af80250352055406287bb009e085c34f8d190b5e24ac49a85550c620eec481404f805a00cc130800f0036303c00580d7029a052c178801f0f76104402080b90086057c01281a902aa013c1a181d9138e2d142c7892b0b2228741c68728809f1044012801b02aa03142288b9713260a5414b85e7042e16f45a2869f15621414139863108c60d3c49583bb06f62a644b5404399fe139c0fa40418172018c60b815f02ba07ec55d834300fa0a9c006899304e616f42f34025976217aa00fc00f001600cc01680b904c2006c17882bd0822303c228859309e22a0c67f85e50b6616f40af85910b5e120c1a1844103b201bc6b582170a2609b42f789dd177d002e012802d001e006c0198261181e114402080c9003e0154029815d0086101c220800b15de30c46928587074a06445dc404380a600b40198261001e006c60780410192007c02a8043057a013c0a5802508a21eec2d580c50616016c02b8463074a0a6402e820f12560bec3db405d8afe085c7058c1702e5015e130830b0b06161429a820f0f761f14495844d0bde287431581150e120d4c3e04053805a00cc130800f0036303c02080c9003e0154021804f004a11440e58cff067a074c02b8053097a12fc0bc858317b62fec02e8463074a1eec14c805b909621241dd882c80ab2d9420783a7088219e42c28c73067a14044c38c3c803f003c00d804100860af4012802d006609846078451098613bc00f81bf00aa0ecc2208aef074a15dc1438299042d01563dd85ab0616031402d80670139007e0078041003600cc130801f00aa2bba00fc0410066136c27784c3001e006c0218261009e052c012802d181e1eec2d580630436084414d82950a3e163c2d9801f00b624ac2f782fb143a2f7439640639c1630fa029c0b504210106020800f009e052c012802d003600cc1308c0f00a602a415e806302ba01c40058c31012a261450b40718f7616ac062830b00e215542cb87bf0f8a297c2b08d1c80c7013c05482bd00a60104007814b004a00b400d803304c2303c0e58cff016a12f425f81790436017428987bb00ea01c46b18cac80a70104007804f02960094016801b0066098460784c3186602a415e806302be13cc25884b300ba014a031c041001e009400d806280eb0af4029c7bb00b6014c038c7350fd61f4c1ce876a80c700cc130802d1a56018c63f80031c16072202dc7f31126353c6d989d68083003c027814b004a00b400d803304c2303c020844101520af46b5826d08ca2f04387866d00ea2e943ae40418082003c027814b004a00b400d803304c2303c3dd85ab018a016c05482bd1572261c23285970f7e297c2aa855d14b1016e019802d04c20104007801b19fe074c02d80708083003c00d803304c2103c22884df09d201041d984410686029c0548d6b035a0a640378089115102a6019800f005a006c31340a7888200cc274801b04c2103c228806f03e901060078033009e1eec053802d0036130c1308c0f0296119402087c4814f00b400d826118b50256030878c8017101c1d9845119ba2b2400580ad0c46334c0e840899a46085a038cd2901c5019e0298a9680c734ac071405d99ba2b240568a9480a71004031404f806600b4007801b1a8901061fb8062804b00b4007801b006609840a682f6801f1ef40a2800f056600cc0128c1f02a200b40e0840b09da17ac2d98c0500ba310c15e8145008217bc5a98ce907f61d82020c02d0382102c2768c0500ba098426c8cff18860af40d0814516021dbc6cf813315361af436381ab102d009600780251602051402085ef19d21d72020c1450efa1efc0458942804b0acc0198261005a316a007c2b3001e00cc130802d00ce0bc43de82bd033e1d72007c7bd0066098401681c1028a0acc038804f059202240a8840d0766180422a802502be057404a80a70152047c007805301b6074402080af07e1025620683b30166025426f80a88167115408f800f062a02be2e18b6903b20352054c2a503b211545b48639015212ec25c80f503a102a615282a305862a44138800f01b634da053c4551aa613cc1f781f6812b0a940ec82a308aa120c5b48271062a003a012c40d0049019e01682b318e100ce0198794809f0acc04a4033856600ca021c02d1a1100ce021803302960534016804f08222c040338265014e09943df804905ce052c0a68451005a02a43be8537015e02cc41388a1016e2b8444740b782fa08bc44281f3112102ce0328b6b1a922a0465c8553126902be0a5814d1136291c0328b6b1a922a042a940a9819e022c5e486690cd6194c32580e902b202a2033c411049a1144517883d15c2060c53b889716d6007403e8914809f010c019814b029a00b40578265016e029c02487bf00ce013c2f780b304f61324346889b148a1eec69d8aee816f010c0168033015e)))) (q (q (ReplayFast.packedGroup 6 0x3bc123810d0046032c05b847708f213940bf800900da05dc0e8810f01f60412087c00b007604fc04e402384a6002c084824700462452086c0e30217001467b410984a6002c70f82530016041e07f887e81a70704129403381460544129800b0066208c036817f08f2033c129800b01fe034a019c2530016091c07f810501c6001403980c90066099c2b780eb119e22c411f88e2820b002c02980ef04ce234a051c1450f790136129800b1c3e03fc2d587bb018a013413380a3121100ae129800b04ae215c024802a81e315f42bb807880b30164649818e8097012c3f3409188fa0242070c8ff019e063a069c9bd139e07c44be40cd80da05fa048c4810121023639b876d011a1fc2061c16b127102ee0c58bb2815f039c00540a781fe3632052c17f0015028e1828987184601e2050c18f0149024628e80898bf2187a03cc8ed014d01a6216819a80cb028c431404d80ca01a4158807901761cd4391872d0b2e013444e407990ce01e44b340698eda1e7c39b80690fe101e62cb8a96807f030c0148089029e2a1c1d2853300f2034c6ba8091007e042c237842b1b0500fe0a7853300e633f45628d49161e0c1c078803f11b9024605780a100e635242d587c70121028642f8cbb11ba22c405088d281870e94044814f019a03841ef846e8113034c1d2801b0016033470f8aef01c21eec1ef8319062210745f384670bae05341bd850d018e00140618307020a0b9c2b78b79020e264c04441079c3e01f2082ce1f0b0a02a407cc4a110fd034e1d2801b04a6002c0668e1f15de03841ef8319062210745f385d70df60534082837b018e15cc00280c301f2032c04e403f807e0e4c06988d9101903c640580f10f520dcc1ec4105874a35d434f810481f3041c084406b813e229c03580f88217119c55f846c81f303e443140a383d6218204fc09f0145042600d8e1f11d9041e2838495015104161be837b07be319a035c06b1682229a035cb4100d503e60508856813f027c07c40a39172028c45a40ff80361ef40f382ab022a0e6a07ec485095a063426840f99682242a07bc49b01ae033c02e40bd817a1d6207ac1dd025103ce0ee84708017002c3d740bd83ba02f2077c1dd06c103b60ee8aa4808f077402340eb83ba0d62074c1dd14cd039e0ee845a81cb077415640e383ba2aa2070c1dd06ed037e0ee882481bb07745b7407b83ba01ea06dc1dd1b0103660ee8c0c81af077458140d183ba13fa067c1dd18a503360ee8c548197077464e40c983ba345a063c1dd153d03060ee844e817f077406840b983ba2a8205bc1dd02d102d60ee8162816707740b240b183ba0582057c2630f5d02ae0ee852e8153077429840a784361eba052c2110f5d027600587af0796021a04ac08110fd024e049885703c22152049c8c303c223e407288c0811324ac46583bb126d021e3dd803b807624240f7892912620eec463408180160ad42394067801600041b0806680970ac4025407f90a205f4429406380161ebc1588062808b002c43f87ae803f007c5d58189008900f6005803d0f5d01f6478892503e224ca01ec03d12fa07944cf407580161ebc029c05311ad01c600587af0f7e265c124800b056a113c4c4406f87320e241cb881a80cf03440b0802300b9018e0e0804a80bb078c10b87ae80b301645458a2103d228f202dc21902ae1eba02cca8b03c207bc51340579bb6015c50281e913d1015e0f281f1144d015645981f11175014e46681f111c1013e0058080807b25f44e081df133d00e601c81eb03e226aa01cc97503de25ea019c8d311ae07ac466402d8912235a015c04d0e59002e00585fb0066304401582b90f7600e42d384430296376406288fb1686166c01682bd05ce01fc38a80bb12c609543b440398066002c6088240806700ac01e803302961de4015814b0016110c04d8dd91bae1df43df851304aa14dc1cc85670db61b7458e869b184a2f7a019c0ab006600e2021c74b010e1c7201ec0330016026c01e8dd90f7e279c6008744807b04b401cc151005500ce01980390056051c0274039822a00cc00585a700861ff440085b718b20b14702809306821aac33787fb0f7e1c44293862d048610ac22285350b220e8c3dd83750ff100ce0158147001600cc02181c1088a149c3bc82b90b3e17ec6eb8b8b005a1af43be82bd163a16dc01c403380160ae40e0859f088a17ec6eb802d057a070c5c5402d805a0bc40fc80d4805700b400582b900562bf4179803300aa089a019c00b005630440e0402b807a00cc3fe8059007a002c15c802a807b00f400582b9005a016c029800b057200cc02b805900b602c42db84c90e7e101413d85d50de2195c59680cb1119016e02c800b0572015c6e58033005a310440084430dea31ec0588d4700ca13ec26488ab00921d1202ccabd00ad00ae22186f518f602c46a380650055015e02b8055005a002c62082b90bf6016422186f518f6187c17b80b11a8e019427d84fd040e029202cc03300aa1dda02bc03300aa013e00585a70eed00f6016800b18821efa019c08700aa00b40058c410ed2015c02a876b00160ae429b82550b6e0ff401e80330992013a02bc02d001631043df80550016015c04d878e80af0154016800b18820ae43be82f7016209842648d411399014e02982bd05e50156005802d05720bcc15e8c4100fd) (ReplayFast.packedGroup 6 0x2de4235401f800611e4005801b003e033402b401f8016006c03e40198032245200ecac9130e021c0054019926607bc07f8924802f330c2d681751931004600888e0801b19dc33d831f0a2e03f2004caff0b86002c00d86010592342c004850d02fe005c00686668013006c164860115fe170c06a40078822006c005827f05da01e400480b90045000e003804f0016007401080030ade140405482b5031d000e07f800b009e001c0c7800b009e001c00c8021003e0bac17682e704ce007404080a90166000c002802d0a0a15e42bd829f1a3606c4281811d027236dc01a402d9bf6318a010c00b00e2001c00f804f00420b9c0c740218016007406c8007009e240449a8237124d0066003801f009e002c00c804f000e020c005401d8942001c027800b0106002c2508007003e013c00cc2eb1785001e00f804f0016141c00c812d0296051c003801d015602a4250849501fe0084176826718c606c412e80e301da010c0248b6b00fe2162010c0f90015007615a8019058e0074178804f0016008431e80948043001c518401d803e0ad40038beb013600640a5804f0016000456380df0039001e00c82c708ae141c005849d015218540038ac707ce011a003c507001612740548613010a0064163801f028e052c0168021000e336c6ce402d810a00ca00cc019005a110c0058451009e20ac023402d805a002a00cc507003e013c0058019056a0bac05484a1020d006600c810b0055006600c801f009e00cc176856f04ce15e41738a7b125e249c4788919032e1e9201ac28d117900ce02780448033013c43e8045001602ac04d80df009e2b1c00c801d95be0eb400e892c805b00040554021816e002a00fc04f11c900761c0806f14fe010200cc0ab0a0a2fac24e8174802f29ec31a80c707ca1e02009c01b088633d2004c00b01a2039431e400181fe094c00580090002004c05f80b1016a039c0028479014a38a2009c0ff04ce1c32000c2530016387c1298009001603fc01680ff04a6002c0048013181200040298253002e004c0048c09001603fc592857b0ade2b1c2088413058e16c446b803505620232000c0ff05ee028403c8001005601cc6e7812a8013005c0098253001603fc0a6814b05ce0b9470f801900f20284289803f001200741d380f117a20082004c02b000a0024283800b00be01841058ba101510076129801705ce03fc009800b1c3e0064050814d029600fc6c58051013e007c03240198026094c0058017029603fc00c80c919fa094c00b80ff0026006400580c9000a00ac00e8513029a03940628e1f05ca0b9c0a5806b02da0e94049872f02a61c52015c507014900660a6800b01ca03143dd848d1c3e0b9c0a5805d007600fc25280cb1b16001400e806b014a118c240809113e9005e1298013001603fc00b801905ea0bc40a680010512387c2088079091a0344011c0db0139006600b82530026002c07f8267003205340a58023007a03bc14f40238026094c0058e1f01fe016c01f8099003e015445b401f8116023c3b1401984a6002c07f8e1f002e00640298253002630ac00580ff04ce007a00cc253002603fc179800b04ce0a245498019003f00f45bc401984a603fc0058e1f00a6005e1298013001603fc0118e1f005600cc133856f003e02fc0e280170d9a281c00c823d145100ce07f82530016387c01782f110fe00043cd402b8026094c07f8023029a029c30086b30c6e0a2463040238dea0bd41798b250822104c1a540218056060200fc2530026052c0058e1f003e053401f80ff01c6091c5bc800500ee28fc5b28a1716b62fdc05e80eb009a080c2bd8bcc803f03fc14f40198016099c2b780bf0046246c0f288fc802f2e5c2288507053a038c06e800d088603d41394013806600840518253001603fc1338039053e071401e80190b1a0a9421d8121002626642bd856f002e030c4c64013804203fc01c829f0032163415281210862028c129858b15fe1624138847f0016099c01e81c5172e33541768cdb0c3a1e5402b804b003e15ec2b7801301a6040c3798d49179e00da00cc01904a6002c13380ff004200e414f803d01aa17ec30280590152016a02cc25301fe008401c829f04e6001c006825900150066129800b01fe008401c829f08f609cc006800704b2094c23d805905da008401c80ff01aa17ec300829f0016099c01e8cd50146016c00c8cdf093e0544009804a80b303fc0108039053e09cc129800b04ce00f403d802c807b02c405a800704d100e612982670042002c07f82e7007202fc2f4403984a60b9c15e8021007900ce07f802104a600bc00540138026034a017c05911fd008e4f289fd047208cc4a4883313b1008601c802f0066094c0118281001603fc033809706020cc41ae8481000e00841398b790eae2484036409784a6008c03382ed11c9019e017825300460004019800b01fe019c24680d101ce036c0874067805e03fc07d80788073094c005809704ae00bc01180ff05ca0b8c51980670071025e129802300021e52017c253004600043ca82530016008c00080eb04a6002c0118001017e00cc04b810105da00ba04bc82311c9008e05182530016008c13380eb01de04245638795012e1d72084c02304a603ec005826701de041607f807c81f7013c129406d81a6012a011c25300160424246803301fe)) (q (ReplayFast.packedGroup 4 0x68c0da80031232002c499892b125e217447a8031001a02ea003c0ff0029000600d800f0002002c70f800300e90006007800700062bf420886f50002002c00d80e9016a004c31e80f70049001e0048003000e2742004c00f0dea002403187c2800f003c37a80010b5616b423f8006801f002c00780e50021003e0a680010016006c062801d016a033c009801f0f7e003c001802c801f0004005801d016a053406280130036038406b80cf003e18f400785ab08220092009c001001602d405b8005019e12343dd801b0042099c00180170026008a010c001001602d4010800f0047000400580b7000a2e7c05240218f7e000400580b7000a006c071802c802f002c015803a801f110c31e80010016006c001861b000e005c208800e803f006c133800300b9007600580119c3e002c00d800300f9001e00d844301110006005801f01ca0004003814d0189001e005801f01ca000406d863d004e006c48782f7015a045c06284130221000600080070036007c25284a10936002c07280231c3e0074010863d066a0042016c61b0016387c06089328047002c70f800b003e03943dd800700361294250849b091a00ec17680218c3606c416f87f0800f006c00f84a50942126c005848d01ca11ec23c841116da179405787bb007a036c01d800705c6) (q (ReplayFast.packedGroup 2 0x1ed400180010016387c08240018002013c002800d007a002a002c007000a002c08b848d0012002c07980ef001d0036002800b022e12340044007800a002c08b848d000e002404040078016001408b800703820032007c0ff00d1003615887e6800b03fc005800d01920014015802e801b006400540098372) (ReplayFast.packedGroup 0 0x52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19596 : (runProg 6 (evenMask 217) (s19596,get4 s19596 0) p19596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h26 h27 h64 h72 h78 h87 h90 h91 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4421 u26 26) u27 27) u90 90) u91 91)
  have u81 := (R (R (R (R Z4422 u26 26) u27 27) u90 90) u91 91)
  have u33 := (R (R (R (R Z4423 u26 26) u27 27) u90 90) u91 91)
  have u97 := (R (R (R (R Z4424 u26 26) u27 27) u90 90) u91 91)
  have u14 := (R (R (R (R (R Z5115 u26 26) u27 27) u78 78) u90 90) u91 91)
  have u38 := (R (R (R (R (R Z5590 u26 26) u27 27) u90 90) u91 91) u102 102)
  have u6 := (R u38 (R u14 (R u8 Z262 8) 14) 38)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s19596 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5701 u27 27) u91 91),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1131,Z7480,Z1131,Z1131⟩,(R u43 Z2250 43),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z6788,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,Z1458,(R u113 Z2515 113),Z3616⟩,⟨⟨Z608,(R (R (R Z6970 u6 6) u64 64) u128 128),Z608,Z608⟩,Z1771,(R u113 Z2708 113),Z3878⟩,⟨⟨Z993,(R Z7308 u16 16),Z993,Z993⟩,Z2049,(R Z2890 u128 128),Z5281⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5976,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1152 23),(R (R Z7577 u64 64) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u45 Z2310 45),Z3209⟩,⟨⟨(R u8 Z363 8),(R (R Z6862 u64 64) u128 128),(R u8 Z363 8),(R u8 Z363 8)⟩,(R u93 Z1514 93),(R u113 Z2555 113),Z3680⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z7005 u6 6),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1859,Z2769,Z4936⟩,⟨⟨Z1009,(R Z7333 u16 16),Z1009,Z1009⟩,Z2080,Z2983,(R (R Z5354 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6598 u64 64) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1168 23),(R (R Z7740 u64 64) u128 128),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u109 Z2356 109),Z3337⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z6904 u6 6),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R u23 Z1581 23),Z2626,Z3760⟩,⟨⟨Z773,(R Z7062 u16 16),Z773,Z773⟩,Z1888,(R u23 Z2805 23),(R (R Z4999 u27 27) u91 91)⟩,⟨⟨Z1032,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1032,Z1032⟩,(R Z2178 u46 46),(R u107 Z3033 107),(R (R (R (R Z5595 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6733,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1238,(R (R Z7852 u64 64) u128 128),Z1238,Z1238⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3456⟩,⟨⟨(R Z559 u91 91),(R (R Z6928 u6 6) u16 16),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1654,Z2665,Z3829⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z7226 u64 64) u128 128),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,Z1996,Z2853,(R (R Z5238 u26 26) u90 90)⟩,⟨⟨Z1097,Z7411,Z1097,Z1097⟩,(R u107 Z2229 107),Z3098,(R (R Z5640 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,Z7502,Z1137,Z1137⟩,(R u107 Z2270 107),Z3176⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z6796,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,(R (R Z1463 u90 90) u91 91),(R u49 Z2525 49),Z3620⟩,⟨⟨Z612,(R Z6975 u6 6),Z612,Z612⟩,(R (R Z1780 u97 97) u102 102),(R u113 Z2718 113),Z3882⟩,⟨⟨Z997,(R Z7317 u16 16),Z997,Z997⟩,(R u38 (R u8 Z2053 8) 38),(R u113 Z2928 113),Z5296⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6034 u6 6),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1156 23),(R (R Z7631 u64 64) u128 128),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u109 Z2314 109),(R Z3234 u64 64)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z6875,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,(R u93 Z1518 93),(R u49 Z2576 49),Z3688⟩,⟨⟨(R (R (R u14 (R Z695 u6 6) 14) u16 16) u46 46),(R Z7018 u6 6),(R (R (R u14 (R Z695 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u6 6) 14) u16 16) u46 46)⟩,Z1867,Z2778,(R (R (R (R Z4979 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨Z1019,(R Z7338 u16 16),Z1019,Z1019⟩,(R (R Z2097 u72 72) u102 102),(R Z2994 u90 90),Z5380⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z6650 u64 64) u128 128),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u23 Z1205 23),(R (R Z7775 u64 64) u128 128),(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3394⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z6915 u6 6),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,(R u93 Z1602 93),Z2646,Z3764⟩,⟨⟨Z810,Z7074,Z810,Z810⟩,(R u45 (R u38 Z1898 38) 45),Z2818,Z5026⟩,⟨⟨Z1036,(R Z7386 u16 16),Z1036,Z1036⟩,Z2204,Z3052,(R (R Z5613 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6763 u64 64) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1248 u72 72) u87 87),Z2483,Z3463⟩,⟨⟨(R Z587 u16 16),(R Z6934 u6 6),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1663,Z2670,Z3843⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z7264 u64 64) u128 128),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,Z2021,(R Z2865 u64 64),(R (R Z5243 u26 26) u90 90)⟩,⟨⟨Z1104,(R (R Z7422 u64 64) u128 128),Z1104,Z1104⟩,(R u107 Z2236 107),Z3102,(R (R Z5646 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5779,Z35,Z35⟩,⟨Z1142,(R (R Z7530 u64 64) u128 128),Z1142,Z1142⟩,(R u107 Z2274 107),(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z315,(R (R Z6817 u64 64) u128 128),Z315,Z315⟩,(R u93 Z1496 93),(R u49 Z2529 49),Z3641⟩,⟨⟨Z616,(R Z6979 u6 6),Z616,Z616⟩,(R u107 Z1815 107),Z2731,Z3886⟩,⟨⟨Z1001,(R Z7322 u16 16),Z1001,Z1001⟩,(R u38 Z2061 38),Z2946,Z5312⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1160 23),Z7656,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 Z2321 109),Z3255⟩,⟨⟨(R u65 Z440 65),(R (R Z6885 u6 6) u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u14 Z1539 14),(R u113 Z2603 113),Z3712⟩,⟨⟨(R Z747 u16 16),(R Z7032 u6 6),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1877,(R Z2785 u102 102),(R (R Z4986 u26 26) u90 90)⟩,⟨⟨Z1024,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1024,Z1024⟩,(R u45 (R u43 Z2103 43) 45),(R Z2998 u90 90),(R (R Z5433 u26 26) u90 90)⟩⟩,⟨⟨⟨Z165,(R Z6716 u6 6),Z165,Z165⟩,⟨(R u23 (R u8 Z1209 8) 23),(R (R Z7793 u64 64) u128 128),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3433⟩,⟨⟨(R u43 Z521 43),(R (R Z6919 u6 6) u16 16),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1625,Z2651,Z3793⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z7136 u64 64) u128 128),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,(R (R Z1939 u97 97) u102 102),(R Z2836 u87 87),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z1040,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1040,Z1040⟩,(R u43 Z2213 43),(R Z3074 u64 64),(R (R Z5621 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6767 u16 16),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u93 Z1299 93),(R u49 Z2490 49),Z3495⟩,⟨⟨Z592,(R (R (R Z6945 u6 6) u64 64) u128 128),Z592,Z592⟩,(R Z1673 u128 128),Z2674,Z3863⟩,⟨⟨(R (R (R Z984 u81 81) u87 87) u91 91),(R Z7293 u16 16),(R (R (R Z984 u81 81) u87 87) u91 91),(R (R (R Z984 u81 81) u87 87) u91 91)⟩,Z2032,Z2872,(R (R Z5249 u27 27) u91 91)⟩,⟨⟨Z1113,Z7430,Z1113,Z1113⟩,(R u107 Z2241 107),(R u45 Z3117 45),(R (R Z5650 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5807,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1146,(R (R Z7560 u64 64) u128 128),Z1146,Z1146⟩,(R u107 Z2278 107),(R Z3205 u128 128)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z6843,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,(R u93 Z1506 93),(R u113 Z2551 113),Z3671⟩,⟨⟨(R u109 Z657 109),(R (R (R Z7000 u6 6) u64 64) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u107 Z1828 107),(R u38 Z2754 38),Z4928⟩,⟨⟨Z1005,(R Z7328 u16 16),Z1005,Z1005⟩,(R u38 (R u8 Z2065 8) 38),(R Z2968 u26 26),(R (R Z5345 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6356,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1164 23),(R (R Z7677 u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 Z2325 109),(R Z3262 u128 128)⟩,⟨⟨(R u14 Z470 14),(R Z6895 u6 6),(R u14 Z470 14),(R u14 Z470 14)⟩,Z1560,(R u113 Z2613 113),Z3735⟩,⟨⟨Z752,(R Z7054 u16 16),Z752,Z752⟩,Z1884,(R u23 Z2797 23),(R (R Z4990 u26 26) u90 90)⟩,⟨⟨Z1028,(R Z7366 u16 16),Z1028,Z1028⟩,Z2155,(R u43 Z3011 43),(R (R (R (R Z5591 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨Z182,(R Z6721 u6 6),Z182,Z182⟩,⟨(R u8 Z1215 8),(R (R Z7831 u64 64) u128 128),(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2435,Z3451⟩,⟨⟨(R u107 Z545 107),(R (R Z6924 u6 6) u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,(R (R Z1650 u16 16) u64 64),Z2659,Z3810⟩,⟨⟨(R (R Z905 u17 17) u26 26),(R Z7175 u16 16),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,(R (R u38 (R Z1965 u6 6) 38) u46 46),Z2840,Z5205⟩,⟨⟨(R u93 Z1077 93),Z7403,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u43 Z2223 43),Z3082,(R (R Z5635 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6777 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1432,(R u113 Z2507 113),Z3540⟩,⟨⟨Z599,(R Z6961 u6 6),Z599,Z599⟩,Z1731,Z2678,Z3874⟩,⟨⟨Z989,(R Z7301 u16 16),Z989,Z989⟩,Z2044,Z2879,(R (R Z5255 u27 27) u91 91)⟩,⟨⟨Z1125,Z7457,Z1125,Z1125⟩,(R u43 Z2246 43),(R u109 Z3139 109),(R (R Z5675 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5705 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1132,(R (R Z7482 u64 64) u128 128),Z1132,Z1132⟩,(R u43 Z2251 43),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z6790,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,Z1459,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3617⟩,⟨⟨Z609,(R Z6972 u6 6),Z609,Z609⟩,Z1777,(R u113 Z2712 113),Z3879⟩,⟨⟨Z994,(R Z7310 u16 16),Z994,Z994⟩,(R u38 Z2050 38),(R Z2891 u128 128),Z5282⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5984,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1153 23),Z7601,(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u45 Z2311 45),(R Z3210 u128 128)⟩,⟨⟨(R u8 Z372 8),Z6863,(R u8 Z372 8),(R u8 Z372 8)⟩,(R u93 Z1515 93),(R u113 Z2556 113),Z3683⟩,⟨⟨(R u14 Z677 14),(R Z7007 u6 6),(R u14 Z677 14),(R u14 Z677 14)⟩,Z1862,Z2771,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z1016,(R Z7334 u16 16),Z1016,Z1016⟩,Z2081,Z2984,(R (R Z5358 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,(R (R Z6600 u64 64) u128 128),Z141,Z141⟩,⟨(R u23 Z1172 23),(R (R Z7747 u64 64) u128 128),(R u23 Z1172 23),(R u23 Z1172 23)⟩,(R u109 Z2358 109),Z3357⟩,⟨⟨(R Z507 u78 78),(R Z6905 u6 6),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1582,Z2628,Z3761⟩,⟨⟨Z774,(R Z7065 u16 16),Z774,Z774⟩,Z1889,(R u23 Z2807 23),(R (R Z5000 u27 27) u91 91)⟩,⟨⟨Z1033,(R Z7378 u16 16),Z1033,Z1033⟩,Z2201,(R u107 Z3037 107),(R (R (R (R Z5596 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6736,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1240,Z2476,Z3458⟩,⟨⟨Z565,(R (R Z6929 u6 6) u16 16),Z565,Z565⟩,Z1656,Z2666,Z3830⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z7237 u64 64) u128 128),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,Z2017,(R Z2861 u64 64),(R (R Z5240 u26 26) u90 90)⟩,⟨⟨Z1099,Z7414,Z1099,Z1099⟩,(R u107 Z2230 107),(R Z3099 u128 128),(R (R Z5641 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,Z7507,Z1138,Z1138⟩,(R u107 Z2271 107),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z6801,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,(R u93 Z1493 93),(R u49 Z2526 49),Z3632⟩,⟨⟨Z613,(R Z6976 u6 6),Z613,Z613⟩,(R Z1781 u97 97),(R u113 Z2719 113),Z3883⟩,⟨⟨Z998,(R Z7318 u16 16),Z998,Z998⟩,(R u8 Z2056 8),(R u113 Z2934 113),Z5301⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z6098 u6 6) u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1157 23),(R (R Z7632 u64 64) u128 128),(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u109 Z2315 109),(R Z3235 u64 64)⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R Z6877 u64 64) u128 128),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,Z1519,(R u49 Z2577 49),Z3707⟩,⟨⟨(R (R (R u14 (R Z697 u6 6) 14) u16 16) u46 46),(R (R (R Z7021 u6 6) u64 64) u128 128),(R (R (R u14 (R Z697 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z697 u6 6) 14) u16 16) u46 46)⟩,Z1870,(R Z2781 u102 102),(R (R Z4981 u26 26) u90 90)⟩,⟨⟨Z1020,(R Z7339 u16 16),Z1020,Z1020⟩,(R (R Z2098 u72 72) u102 102),(R Z2995 u90 90),Z5408⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z6710 u64 64) u128 128),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u23 Z1206 23),(R (R Z7781 u64 64) u128 128),(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u45 (R u43 Z2393 43) 45),Z3395⟩,⟨⟨Z512,(R (R (R Z6916 u6 6) u64 64) u128 128),Z512,Z512⟩,Z1608,Z2647,Z3765⟩,⟨⟨Z813,(R (R Z7081 u64 64) u128 128),Z813,Z813⟩,(R u45 (R u38 Z1899 38) 45),Z2819,Z5048⟩,⟨⟨Z1037,(R Z7390 u16 16),Z1037,Z1037⟩,Z2205,Z3061,(R (R Z5614 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6764 u16 16),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1250 u72 72) u87 87),(R Z2484 u128 128),Z3464⟩,⟨⟨(R Z588 u16 16),(R Z6936 u6 6),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1665,Z2671,Z3859⟩,⟨⟨Z936,(R (R Z7282 u64 64) u128 128),Z936,Z936⟩,Z2025,Z2867,(R (R Z5244 u26 26) u90 90)⟩,⟨⟨Z1106,Z7424,Z1106,Z1106⟩,(R u107 Z2238 107),(R Z3103 u128 128),(R (R Z5647 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5797,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1143,(R (R Z7538 u64 64) u128 128),Z1143,Z1143⟩,(R u107 Z2275 107),Z3189⟩,⟨⟨(R u23 Z320 23),Z6819,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u93 Z1500 93),(R u49 Z2530 49),Z3653⟩,⟨⟨Z617,(R Z6980 u6 6),Z617,Z617⟩,(R u107 Z1818 107),Z2734,Z4921⟩,⟨⟨Z1002,(R Z7323 u16 16),Z1002,Z1002⟩,(R u38 (R u8 Z2062 8) 38),Z2947,(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6296,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1161 23),(R (R Z7659 u64 64) u128 128),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 Z2322 109),(R Z3258 u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z6886 u6 6),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1547 93),(R u113 Z2604 113),Z3713⟩,⟨⟨(R Z748 u16 16),(R (R (R Z7033 u6 6) u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1879,(R Z2786 u102 102),(R (R Z4987 u26 26) u90 90)⟩,⟨⟨Z1025,(R Z7357 u16 16),Z1025,Z1025⟩,(R u109 (R u107 Z2129 107) 109),Z2999,(R (R Z5441 u26 26) u90 90)⟩⟩,⟨⟨⟨Z175,(R Z6717 u6 6),Z175,Z175⟩,⟨(R u23 Z1210 23),(R (R Z7795 u64 64) u128 128),(R u23 Z1210 23),(R u23 Z1210 23)⟩,(R u109 (R u107 Z2419 107) 109),Z3434⟩,⟨⟨(R u43 Z525 43),(R (R Z6920 u6 6) u16 16),(R u43 Z525 43),(R u43 Z525 43)⟩,(R Z1646 u16 16),Z2652,Z3794⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z7144 u64 64) u128 128),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,(R u38 Z1949 38),(R Z2837 u87 87),(R (R Z5196 u27 27) u91 91)⟩,⟨⟨Z1041,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1041,Z1041⟩,(R u43 Z2214 43),(R Z3075 u64 64),(R (R Z5622 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6769 u16 16),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1304 u81 81) u90 90) u91 91),(R u49 Z2496 49),Z3496⟩,⟨⟨Z594,(R Z6947 u6 6),Z594,Z594⟩,(R Z1674 u128 128),Z2675,Z3866⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R Z7294 u16 16),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z2038,Z2873,(R (R Z5251 u27 27) u91 91)⟩,⟨⟨Z1122,(R (R Z7433 u64 64) u128 128),Z1122,Z1122⟩,(R u43 Z2243 43),(R u45 Z3119 45),(R (R Z5651 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1147,(R (R Z7566 u64 64) u128 128),Z1147,Z1147⟩,(R u45 Z2306 45),(R Z3206 u128 128)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z6847 u64 64) u128 128),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,(R u93 Z1507 93),(R u113 Z2552 113),Z3672⟩,⟨⟨(R u109 Z659 109),(R Z7001 u6 6),(R u109 Z659 109),(R u109 Z659 109)⟩,(R Z1833 u97 97),Z2756,Z4933⟩,⟨⟨Z1006,(R Z7329 u16 16),Z1006,Z1006⟩,(R u8 Z2067 8),Z2973,(R (R Z5348 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6476,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1165 23),(R (R Z7681 u64 64) u128 128),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u109 Z2326 109),Z3325⟩,⟨⟨(R u14 Z472 14),(R Z6897 u6 6),(R u14 Z472 14),(R u14 Z472 14)⟩,(R (R Z1571 u78 78) u90 90),(R u113 Z2614 113),Z3756⟩,⟨⟨Z755,(R Z7055 u16 16),Z755,Z755⟩,Z1885,Z2801,(R (R Z4993 u27 27) u91 91)⟩,⟨⟨Z1029,(R Z7368 u16 16),Z1029,Z1029⟩,Z2175,(R u43 Z3016 43),(R (R (R (R Z5592 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨Z183,(R Z6722 u6 6),Z183,Z183⟩,⟨Z1216,(R (R Z7836 u64 64) u128 128),Z1216,Z1216⟩,(R (R Z2456 u46 46) u64 64),Z3452⟩,⟨⟨(R u107 Z547 107),(R (R Z6925 u6 6) u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,(R (R Z1651 u16 16) u64 64),Z2661,Z3826⟩,⟨⟨(R Z906 u17 17),(R Z7176 u16 16),(R Z906 u17 17),(R Z906 u17 17)⟩,(R (R u38 (R Z1967 u6 6) 38) u46 46),Z2841,(R (R Z5209 u26 26) u90 90)⟩,⟨⟨(R (R Z1091 u81 81) u87 87),Z7406,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u43 Z2224 43),Z3087,(R (R Z5636 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1433,(R u113 Z2508 113),Z3613⟩,⟨⟨Z602,(R Z6962 u6 6),Z602,Z602⟩,(R u38 Z1742 38),Z2679,Z3875⟩,⟨⟨Z990,(R Z7303 u16 16),Z990,Z990⟩,Z2046,Z2882,(R (R Z5256 u27 27) u91 91)⟩,⟨⟨Z1127,(R (R Z7460 u64 64) u128 128),Z1127,Z1127⟩,(R u43 Z2247 43),(R u109 (R u93 Z3141 93) 109),(R (R Z5688 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5706 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1133,(R (R Z7485 u64 64) u128 128),Z1133,Z1133⟩,(R u43 Z2252 43),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z6792 u64 64) u128 128),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,(R (R Z1460 u90 90) u91 91),(R u49 Z2523 49),Z3618⟩,⟨⟨Z610,(R Z6973 u6 6),Z610,Z610⟩,(R (R Z1778 u97 97) u102 102),(R u113 Z2713 113),Z3880⟩,⟨⟨Z995,(R Z7311 u16 16),Z995,Z995⟩,(R u38 Z2051 38),(R Z2892 u128 128),Z5283⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6012,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1154 23),(R (R Z7604 u64 64) u128 128),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R (R u45 Z2312 45) u46 46),Z3211⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R Z6868 u64 64) u128 128),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,(R u93 Z1516 93),(R u113 Z2557 113),Z3684⟩,⟨⟨(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R (R (R Z7008 u6 6) u64 64) u128 128),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46)⟩,Z1863,Z2773,(R (R Z4940 u27 27) u91 91)⟩,⟨⟨Z1017,(R Z7335 u16 16),Z1017,Z1017⟩,Z2083,Z2986,(R (R Z5362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z6626 u64 64) u128 128),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1201,(R (R Z7762 u64 64) u128 128),Z1201,Z1201⟩,(R u109 Z2361 109),Z3359⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z6908 u6 6),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,(R u23 Z1592 23),Z2633,Z3762⟩,⟨⟨Z776,(R Z7066 u16 16),Z776,Z776⟩,Z1890,Z2815,(R (R Z5001 u27 27) u91 91)⟩,⟨⟨Z1034,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1034,Z1034⟩,Z2202,(R u107 Z3042 107),(R (R (R (R Z5597 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z6748 u16 16),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1242,Z2479,Z3460⟩,⟨⟨Z579,(R (R (R (R Z6931 u6 6) u16 16) u64 64) u128 128),Z579,Z579⟩,Z1657,Z2667,Z3831⟩,⟨⟨(R Z932 u81 81),(R (R Z7256 u64 64) u128 128),(R Z932 u81 81),(R Z932 u81 81)⟩,Z2018,(R Z2862 u64 64),(R (R Z5241 u26 26) u90 90)⟩,⟨⟨Z1100,Z7415,Z1100,Z1100⟩,(R u107 Z2233 107),(R Z3100 u128 128),(R (R Z5642 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,(R (R Z7511 u64 64) u128 128),Z1139,Z1139⟩,(R u107 Z2272 107),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u8 Z309 8),Z6803,(R u8 Z309 8),(R u8 Z309 8)⟩,(R u93 Z1494 93),(R u49 Z2527 49),Z3633⟩,⟨⟨Z614,(R Z6977 u6 6),Z614,Z614⟩,(R (R Z1782 u97 97) u102 102),(R u113 Z2720 113),Z3884⟩,⟨⟨Z999,(R (R (R Z7319 u16 16) u64 64) u128 128),Z999,Z999⟩,(R u8 Z2058 8),(R u113 Z2937 113),Z5307⟩⟩,⟨⟨⟨Z87,(R (R Z6230 u64 64) u128 128),Z87,Z87⟩,⟨(R u23 Z1158 23),Z7647,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u109 Z2316 109),(R Z3236 u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z6880 u64 64) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u14 Z1533 14),(R u49 Z2579 49),Z3708⟩,⟨⟨Z724,(R (R (R Z7026 u6 6) u64 64) u128 128),Z724,Z724⟩,Z1875,(R Z2783 u102 102),(R (R Z4982 u26 26) u90 90)⟩,⟨⟨Z1021,(R Z7340 u16 16),Z1021,Z1021⟩,(R (R Z2099 u72 72) u102 102),(R Z2996 u90 90),Z5409⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z6713 u6 6),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R (R Z7786 u64 64) u128 128),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,(R u45 (R u43 Z2394 43) 45),Z3399⟩,⟨⟨(R u43 Z516 43),(R (R Z6917 u6 6) u16 16),(R u43 Z516 43),(R u43 Z516 43)⟩,(R u93 Z1614 93),Z2648,Z3773⟩,⟨⟨Z822,(R (R Z7094 u64 64) u128 128),Z822,Z822⟩,(R u109 Z1930 109),Z2821,Z5052⟩,⟨⟨Z1038,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1038,Z1038⟩,Z2206,Z3067,(R (R Z5615 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6765 u16 16),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1251 u72 72) u87 87),(R Z2485 u128 128),Z3465⟩,⟨⟨(R Z590 u16 16),(R Z6937 u6 6),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1668,Z2672,Z3860⟩,⟨⟨(R (R Z960 u17 17) u27 27),(R (R Z7291 u64 64) u128 128),(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,Z2026,Z2869,(R (R Z5245 u26 26) u90 90)⟩,⟨⟨Z1108,Z7425,Z1108,Z1108⟩,(R u107 Z2239 107),(R Z3104 u128 128),(R (R Z5648 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5798,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1144,(R (R Z7545 u64 64) u128 128),Z1144,Z1144⟩,(R u107 Z2276 107),Z3201⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z6824,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,(R u93 Z1503 93),(R u113 Z2549 113),Z3654⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R (R Z6981 u6 6) u64 64) u128 128),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R u107 Z1819 107),(R u38 Z2748 38),(R (R Z4924 u26 26) u90 90)⟩,⟨⟨Z1003,(R Z7325 u16 16),Z1003,Z1003⟩,(R u38 Z2063 38),Z2957,(R (R (R (R Z5340 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6304,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1162 23),(R (R Z7666 u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u109 Z2323 109),(R Z3260 u128 128)⟩,⟨⟨Z459,(R Z6889 u6 6),Z459,Z459⟩,(R u93 Z1549 93),(R u113 Z2605 113),Z3715⟩,⟨⟨(R Z749 u16 16),(R (R (R Z7035 u6 6) u64 64) u128 128),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1880,Z2787,(R (R Z4988 u26 26) u90 90)⟩,⟨⟨Z1026,(R (R (R Z7361 u16 16) u64 64) u128 128),Z1026,Z1026⟩,(R u109 (R u107 Z2140 107) 109),(R u43 Z3002 43),(R (R (R (R Z5588 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨Z176,(R Z6718 u6 6),Z176,Z176⟩,⟨(R u23 (R u8 Z1211 8) 23),(R (R Z7816 u64 64) u128 128),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,(R u109 (R u107 Z2420 107) 109),Z3436⟩,⟨⟨(R u43 Z530 43),(R (R Z6922 u6 6) u16 16),(R u43 Z530 43),(R u43 Z530 43)⟩,(R (R Z1648 u16 16) u64 64),Z2653,Z3799⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z7151 u64 64) u128 128),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,(R u38 Z1955 38),(R Z2838 u87 87),Z5199⟩,⟨⟨Z1042,Z7399,Z1042,Z1042⟩,(R u43 Z2221 43),(R Z3077 u64 64),(R (R Z5623 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6770 u16 16),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1413,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3498⟩,⟨⟨Z596,(R (R (R Z6958 u6 6) u64 64) u128 128),Z596,Z596⟩,(R Z1675 u128 128),Z2676,Z3868⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R Z7295 u16 16),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z2041,Z2876,(R (R Z5252 u27 27) u91 91)⟩,⟨⟨Z1123,Z7448,Z1123,Z1123⟩,(R u43 Z2244 43),(R u109 Z3134 109),(R (R Z5652 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5852,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1149 23),Z7569,(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u45 Z2308 45),(R Z3207 u128 128)⟩,⟨⟨(R u8 Z359 8),Z6854,(R u8 Z359 8),(R u8 Z359 8)⟩,(R u93 Z1510 93),(R u113 Z2553 113),Z3675⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z7002 u6 6),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1837,Z2762,Z4934⟩,⟨⟨Z1007,(R Z7330 u16 16),Z1007,Z1007⟩,(R u8 Z2068 8),Z2975,(R (R Z5349 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6490 u64 64) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1166 23),(R (R Z7684 u64 64) u128 128),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u109 Z2327 109),Z3327⟩,⟨⟨(R u14 Z477 14),(R (R (R Z6900 u6 6) u64 64) u128 128),(R u14 Z477 14),(R u14 Z477 14)⟩,Z1572,(R u113 Z2616 113),Z3758⟩,⟨⟨Z758,(R Z7056 u16 16),Z758,Z758⟩,Z1886,(R u23 Z2802 23),(R (R Z4995 u27 27) u91 91)⟩,⟨⟨Z1030,(R (R (R Z7369 u16 16) u64 64) u128 128),Z1030,Z1030⟩,(R Z2176 u46 46),(R u107 Z3028 107),(R (R (R (R Z5593 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨Z187,(R (R (R Z6730 u6 6) u64 64) u128 128),Z187,Z187⟩,⟨(R u8 Z1217 8),(R (R Z7845 u64 64) u128 128),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R (R Z2457 u16 16) u46 46),Z3454⟩,⟨⟨(R u107 Z551 107),(R (R Z6926 u6 6) u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1652,Z2663,Z3827⟩,⟨⟨Z921,(R Z7183 u16 16),Z921,Z921⟩,(R (R u38 (R Z1968 u6 6) 38) u46 46),Z2847,(R (R (R (R Z5235 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨Z1095,Z7408,Z1095,Z1095⟩,(R u43 Z2225 43),Z3093,(R (R Z5637 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z6779,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,Z1456,(R u113 Z2511 113),Z3614⟩,⟨⟨Z603,(R Z6963 u6 6),Z603,Z603⟩,(R u38 Z1748 38),Z2680,Z3876⟩,⟨⟨Z991,(R (R (R Z7306 u16 16) u64 64) u128 128),Z991,Z991⟩,Z2047,Z2885,(R (R Z5257 u27 27) u91 91)⟩,⟨⟨Z1128,Z7465,Z1128,Z1128⟩,(R u43 Z2248 43),(R u109 Z3143 109),(R (R Z5699 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5707 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R (R Z7500 u64 64) u128 128),Z1134,Z1134⟩,(R u107 Z2269 107),Z3158⟩,⟨⟨Z300,Z6794,Z300,Z300⟩,(R (R Z1462 u90 90) u91 91),(R u49 Z2524 49),Z3619⟩,⟨⟨Z611,(R Z6974 u6 6),Z611,Z611⟩,(R (R Z1779 u97 97) u102 102),(R u113 Z2714 113),Z3881⟩,⟨⟨Z996,(R Z7314 u16 16),Z996,Z996⟩,(R u38 Z2052 38),(R u113 Z2924 113),Z5295⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6026 u64 64) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1155 23),(R (R Z7629 u64 64) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u109 Z2313 109),(R Z3232 u64 64)⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R Z6873 u64 64) u128 128),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,(R u93 Z1517 93),(R u113 Z2558 113),Z3686⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R Z7015 u6 6) u64 64) u128 128),(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,Z1866,Z2775,(R (R Z4954 u27 27) u91 91)⟩,⟨⟨Z1018,(R Z7337 u16 16),Z1018,Z1018⟩,Z2092,Z2989,Z5378⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z6628 u64 64) u128 128),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u23 (R u8 Z1204 8) 23),(R (R Z7767 u64 64) u128 128),(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,(R (R Z2381 u78 78) u102 102),Z3392⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z6913 u6 6),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R u93 Z1601 93),Z2645,Z3763⟩,⟨⟨Z809,(R (R (R Z7067 u16 16) u64 64) u128 128),Z809,Z809⟩,(R u45 (R u38 Z1892 38) 45),Z2816,Z5023⟩,⟨⟨Z1035,(R Z7383 u16 16),Z1035,Z1035⟩,Z2203,(R Z3047 u91 91),(R (R Z5611 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z6755,(R Z193 u72 72),(R Z193 u72 72)⟩,Z1245,(R Z2482 u128 128),Z3462⟩,⟨⟨(R Z586 u16 16),(R Z6933 u6 6),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1659,Z2669,Z3842⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z7263,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,Z2020,(R Z2864 u64 64),(R (R Z5242 u26 26) u90 90)⟩,⟨⟨Z1102,Z7419,Z1102,Z1102⟩,(R u107 Z2234 107),(R Z3101 u128 128),(R (R Z5645 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5777,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1140,Z7526,Z1140,Z1140⟩,(R u107 Z2273 107),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R (R Z6805 u64 64) u128 128),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,(R u93 Z1495 93),(R u49 Z2528 49),Z3639⟩,⟨⟨Z615,(R Z6978 u6 6),Z615,Z615⟩,(R u43 Z1789 43),(R u113 Z2726 113),Z3885⟩,⟨⟨Z1000,(R Z7320 u16 16),Z1000,Z1000⟩,(R u38 Z2060 38),Z2942,Z5311⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1159 23),(R (R Z7651 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u109 Z2317 109),Z3250⟩,⟨⟨(R u65 Z437 65),(R (R Z6883 u64 64) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u14 Z1535 14),(R u113 Z2602 113),Z3710⟩,⟨⟨(R Z746 u16 16),(R (R (R Z7030 u6 6) u64 64) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1876,(R Z2784 u102 102),(R (R Z4984 u26 26) u90 90)⟩,⟨⟨Z1022,(R Z7341 u16 16),Z1022,Z1022⟩,(R (R Z2101 u72 72) u102 102),(R Z2997 u90 90),(R (R (R (R Z5431 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨Z161,(R (R Z6715 u6 6) u16 16),Z161,Z161⟩,⟨(R u23 Z1208 23),(R (R Z7790 u64 64) u128 128),(R u23 Z1208 23),(R u23 Z1208 23)⟩,(R u45 (R u43 Z2395 43) 45),Z3432⟩,⟨⟨(R u43 Z519 43),(R (R Z6918 u6 6) u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R Z1623 u87 87) u91 91),Z2650,Z3774⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z7117 u64 64) u128 128),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,(R u109 Z1931 109),(R Z2835 u87 87),Z5056⟩,⟨⟨Z1039,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1039,Z1039⟩,(R u43 Z2212 43),(R Z3073 u64 64),(R (R Z5616 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6766 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1252 u72 72) u87 87),(R Z2486 u128 128),Z3467⟩,⟨⟨(R Z591 u16 16),(R Z6942 u6 6),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1672,Z2673,Z3861⟩,⟨⟨(R (R (R Z983 u81 81) u87 87) u91 91),(R (R Z7292 u64 64) u128 128),(R (R (R Z983 u81 81) u87 87) u91 91),(R (R (R Z983 u81 81) u87 87) u91 91)⟩,Z2029,Z2870,(R (R Z5246 u26 26) u90 90)⟩,⟨⟨Z1110,Z7429,Z1110,Z1110⟩,(R u107 Z2240 107),(R u45 Z3108 45),(R (R Z5649 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1145,Z7558,Z1145,Z1145⟩,(R u107 Z2277 107),Z3202⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z6828 u64 64) u128 128),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u93 Z1504 93),(R u113 Z2550 113),Z3656⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z6997 u6 6),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,(R u107 Z1827 107),(R u38 Z2750 38),(R (R Z4925 u27 27) u91 91)⟩,⟨⟨Z1004,(R Z7327 u16 16),Z1004,Z1004⟩,(R u38 (R u8 Z2064 8) 38),Z2958,(R (R Z5343 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6332,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1163 23),(R (R Z7672 u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u109 Z2324 109),(R Z3261 u128 128)⟩,⟨⟨(R u14 Z460 14),(R Z6892 u6 6),(R u14 Z460 14),(R u14 Z460 14)⟩,(R u93 Z1554 93),(R u113 Z2612 113),Z3719⟩,⟨⟨Z750,(R (R (R Z7036 u6 6) u64 64) u128 128),Z750,Z750⟩,Z1882,(R u23 Z2796 23),(R (R Z4989 u26 26) u90 90)⟩,⟨⟨Z1027,(R Z7365 u16 16),Z1027,Z1027⟩,(R u109 (R u107 Z2141 107) 109),(R u43 Z3005 43),(R (R (R (R Z5589 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨Z177,(R Z6719 u6 6),Z177,Z177⟩,⟨(R u8 Z1213 8),(R (R Z7822 u64 64) u128 128),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u109 (R u107 Z2421 107) 109),Z3437⟩,⟨⟨(R u107 Z542 107),(R (R Z6923 u6 6) u16 16),(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1649 u16 16) u64 64),Z2654,Z3800⟩,⟨⟨Z883,(R (R Z7166 u64 64) u128 128),Z883,Z883⟩,(R (R u38 Z1964 38) u46 46),(R Z2839 u87 87),Z5204⟩,⟨⟨(R u93 Z1076 93),Z7401,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u43 Z2222 43),(R Z3078 u64 64),(R (R Z5624 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6776 u16 16),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1430,(R u113 Z2506 113),Z3506⟩,⟨⟨Z597,(R Z6959 u6 6),Z597,Z597⟩,(R Z1677 u128 128),Z2677,Z3873⟩,⟨⟨(R (R (R Z988 u81 81) u87 87) u91 91),(R Z7298 u16 16),(R (R (R Z988 u81 81) u87 87) u91 91),(R (R (R Z988 u81 81) u87 87) u91 91)⟩,Z2043,Z2878,(R (R Z5253 u27 27) u91 91)⟩,⟨⟨Z1124,(R (R Z7452 u64 64) u128 128),Z1124,Z1124⟩,(R u43 Z2245 43),(R u109 Z3137 109),(R (R Z5667 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5972,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1151 23),Z7574,(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u45 Z2309 45),(R Z3208 u128 128)⟩,⟨⟨(R u8 Z360 8),(R (R Z6855 u64 64) u128 128),(R u8 Z360 8),(R u8 Z360 8)⟩,(R u93 Z1513 93),(R u113 Z2554 113),Z3677⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z7003 u6 6),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1853,Z2764,Z4935⟩,⟨⟨Z1008,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1008,Z1008⟩,(R u8 Z2069 8),Z2978,(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6492 u64 64) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1167 23),(R (R Z7687 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u109 Z2328 109),Z3328⟩,⟨⟨Z500,(R (R Z6901 u6 6) u16 16),Z500,Z500⟩,(R u23 Z1580 23),(R u113 Z2617 113),Z3759⟩,⟨⟨Z772,(R Z7060 u16 16),Z772,Z772⟩,Z1887,Z2804,(R (R Z4997 u27 27) u91 91)⟩,⟨⟨Z1031,(R Z7374 u16 16),Z1031,Z1031⟩,(R Z2177 u46 46),(R u107 Z3031 107),(R (R (R (R Z5594 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6732 u16 16),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u8 Z1221 8),(R (R Z7848 u64 64) u128 128),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3455⟩,⟨⟨(R u107 Z556 107),(R (R Z6927 u6 6) u16 16),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1653,Z2664,Z3828⟩,⟨⟨Z922,(R (R (R Z7187 u16 16) u64 64) u128 128),Z922,Z922⟩,(R (R u38 (R Z1969 u6 6) 38) u46 46),Z2852,(R (R Z5237 u26 26) u90 90)⟩,⟨⟨Z1096,(R (R Z7410 u64 64) u128 128),Z1096,Z1096⟩,(R u107 Z2228 107),Z3094,(R (R Z5639 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z6781,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,Z1457,(R u113 Z2512 113),Z3615⟩,⟨⟨Z605,(R Z6967 u6 6),Z605,Z605⟩,(R Z1755 u33 33),(R u49 Z2687 49),Z3877⟩,⟨⟨Z992,(R Z7307 u16 16),Z992,Z992⟩,Z2048,(R Z2888 u128 128),Z5268⟩,⟨⟨Z1130,(R (R Z7467 u64 64) u128 128),Z1130,Z1130⟩,(R u43 Z2249 43),(R u109 Z3145 109),(R (R Z5700 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19596 ok19596)
