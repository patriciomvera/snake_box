import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29194 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 6862999526919656341528) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 17181016076) (lf 15503843527) (lf 15503843527)) (lf 16443547845)) (node (node (lf 84122371432583) (lf 3440975) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736881380117200906) (lf 954875276826345500) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707800064226900869260) (lf 828752495148138532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13429788191944845590604)) (node (node (lf 9731956871) (lf 3539327) (lf 9731956871) (lf 9731956871)) (node (lf 11363716797751741530132) (lf 1008919577772163150) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134704738771093) (lf 8781587028970692018232) (lf 134704738771093) (lf 134704738771093)) (lf 1990771)) (node (node (lf 10330428896601853558792) (lf 954846693550620696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 139650862661696) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6241755165) (lf 1153060609606975708))) (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 105563317338136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485861384) (lf 1098959680723877908) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15503777959)) (node (node (lf 7379454317793767399558) (lf 3391835) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129753983254668) (lf 16912449564) (lf 129753983254668) (lf 129753983254668)) (node (lf 1071970524325265550) (lf 1153049058962374692) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9298240007368016167084)) (node (node (lf 114909770817677) (lf 10201096216) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098979476296204436) (lf 7822284277342989189172) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023641) (lf 129756331606096) (lf 2023641) (lf 2023641)) (lf 13724936101521842143284)) (node (node (lf 6789122479188201341064) (lf 918826692624613416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325179) (lf 123159530176596) (lf 17114325179) (lf 17114325179)) (lf 1585320401457315920) (lf 1153061709118619886))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 131951596797976) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443753096) (lf 1153029266679037972) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132506789159081)) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446953) (lf 109962437656616) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858316945) (lf 1153049059096592422) (lf 114912858316945) (lf 114912858316945)) (lf 16175194319)) (node (node (lf 1220629) (lf 102266125443130) (lf 1220629) (lf 1220629)) (node (lf 11437512784544167936022) (lf 9372080995515052818484) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 14564368585) (lf 17114783975)) (node (node (lf 10478164980977407000588) (lf 1144016569598197818) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027620231119008) (lf 15838576735) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1925349) (lf 1157564759124345024))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335497) (lf 1409052) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388872717) (lf 13154648132) (lf 44535388872717) (lf 44535388872717)) (lf 16846266603)) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 837768498751226002) (lf 954862088592457780) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132506252353681) (lf 9002839868166017318962) (lf 132506252353681) (lf 132506252353681)) (lf 13577312605488510992464)) (node (node (lf 810731505810817156) (lf 13087801408) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565532881064) (lf 8855337980866691924032) (lf 105565532881064) (lf 105565532881064)) (lf 1728715) (lf 16846315707)) (node (node (lf 15100813465) (lf 15033565280) (lf 15100813465) (lf 15100813465)) (node (lf 112713432342661) (lf 828737101985349640) (lf 112713432342661) (lf 112713432342661)) (lf 7852597349) (lf 3293449)))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 98966247473176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 129751902421006) (lf 40136939708425) (lf 40136939708425)) (lf 7047274535)) (node (node (lf 84122371432581) (lf 3391829) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167038635) (lf 1008919572671741980) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 97867541135396) (lf 1695823) (lf 1695823)) (lf 139104127639757)) (node (node (lf 13892722831) (lf 131952335257712) (lf 13892722831) (lf 13892722831)) (node (lf 99517816152213) (lf 1144030865128407124) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 1153055657374416952) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662515)) (node (node (lf 10330573028832560988168) (lf 98965710602268) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564735) (lf 131954818023496) (lf 1564735) (lf 1564735)) (lf 16980386013) (lf 2089087))) (node (node (node (lf 872488965) (lf 3326251) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 109961363914776) (lf 11342766215) (lf 11342766215)) (node (lf 114912455598217) (lf 101165002326036) (lf 114912455598217) (lf 114912455598217)) (lf 62129453998121)) (node (node (lf 2885787659) (lf 3318163) (lf 2885787659) (lf 2885787659)) (node (lf 12819193999) (lf 7379508369780556333096) (lf 12819193999) (lf 12819193999)) (node (lf 62127843434573) (lf 11140464678) (lf 62127843434573) (lf 62127843434573)) (lf 9298240007367613317292)) (node (node (lf 936836693155233932) (lf 123156241842204) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4228325415) (lf 109963242962996) (lf 4228325415) (lf 4228325415)) (node (lf 2023623) (lf 130857453863016) (lf 2023623) (lf 2023623)) (lf 139104664461493)) (node (node (lf 7969822190145161576584) (lf 11275468840) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356228145) (lf 9372081013107238862932) (lf 35738356228145) (lf 35738356228145)) (lf 141302345375905) (lf 1148555360443678910))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 864783491727163420) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 882795697656070180) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1049465172316979368)) (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 167133284139057) (lf 113260972589096) (lf 167133284139057) (lf 167133284139057)) (node (lf 132506252353743) (lf 129753781469226) (lf 132506252353743) (lf 132506252353743)) (lf 9372026984762366017742)) (node (node (lf 46732801155093) (lf 1409187) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 9298023806540972556346) (lf 3825639449) (lf 3825639449)) (lf 14564270233) (lf 8389615731)) (node (node (lf 1279072873654419468) (lf 918844284810657864) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 565315) (lf 936853181668393022) (lf 565315) (lf 565315)) (lf 1925351) (lf 1157563658807279808))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160357) (lf 1008908577555300380) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344237589254090412032012) (lf 16375873652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943819)) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1089973376418857106) (lf 1144013272942362676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8855446076609906966672) (lf 134152364916786) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419363561)) (node (node (lf 954862087250813060) (lf 14228414548) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 864792845361676440) (lf 8855365002464456196160) (lf 864792845361676440) (lf 864792845361676440)) (lf 1663131) (lf 68727732084845)) (node (node (lf 106113677861009) (lf 17046831230) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377182341) (lf 8560117987306438590472) (lf 125908377182341) (lf 125908377182341)) (lf 7315693637) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 7527109335172172431384) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 10738630676) (lf 44535120437257) (lf 44535120437257)) (lf 16040927463)) (node (node (lf 92919001391241) (lf 3539285) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119232770189) (lf 1080980466318344220) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 7674674287159932289060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057823917)) (node (node (lf 79724190736521) (lf 1597584) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 16912842876) (lf 134702591025317) (lf 134702591025317)) (node (lf 729171) (lf 129755123646526) (lf 729171) (lf 729171)) (lf 2007157)) (node (node (lf 88520954929289) (lf 112159850332188) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523341883) (lf 123158993305676) (lf 8523341883) (lf 8523341883)) (lf 794719) (lf 14093884494345342271550))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 113259898847256) (lf 1384489) (lf 1384489)) (node (lf 119311039013001) (lf 114359142055956) (lf 119311039013001) (lf 119311039013001)) (lf 13282160193960348811304)) (node (node (lf 2885902347) (lf 3473761) (lf 2885902347) (lf 2885902347)) (node (lf 16040583335) (lf 8855274917277769089064) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395977) (lf 7674674288259443916838) (lf 53331750395977) (lf 53331750395977)) (lf 13503521126143666995278)) (node (node (lf 3422724115) (lf 1597468) (lf 3422724115) (lf 3422724115)) (node (lf 7986421799) (lf 8855364995867386429492) (lf 7986421799) (lf 7986421799)) (node (lf 1777753) (lf 17181802604) (lf 1777753) (lf 1777753)) (lf 1135041812513980596)) (node (node (lf 1269907) (lf 1409168) (lf 1269907) (lf 1269907)) (node (lf 1441187619047669808) (lf 139653010145376) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1153045214430625952) (lf 141304358904033))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 1080956277062172700) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 140748629737510) (lf 15772278987) (lf 15772278987)) (lf 7449976939)) (node (node (lf 1207006483456303114) (lf 3342701) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 3959857203) (lf 123156577386536) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579145) (lf 1044936275599491120) (lf 132505178579145) (lf 132505178579145)) (lf 62129856946225)) (node (node (lf 83418980840616371454885892) (lf 13087703092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953542185) (lf 8855392020763685584954) (lf 35737953542185) (lf 35737953542185)) (lf 1007699) (lf 8523833403)) (node (node (lf 12819062935) (lf 13422952520) (lf 12819062935) (lf 12819062935)) (node (lf 1663171) (lf 140748226887688) (lf 1663171) (lf 1663171)) (lf 1990891) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 3424585) (lf 22541666164743) (lf 22541666164743)) (node (lf 1044936279962468516) (lf 1008911876090232860) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323589) (lf 1062963872007028816) (lf 130306155323589) (lf 130306155323589)) (lf 9224444023324234301610)) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 918844286689706056) (lf 64325255864371) (lf 64325255864371)) (node (lf 1745107) (lf 104465953177656) (lf 1745107) (lf 1745107)) (lf 132507057856721)) (node (node (lf 188423) (lf 15033720928) (lf 188423) (lf 188423)) (node (lf 11585104751532957909018) (lf 9371900858127027437632) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6510321749) (lf 1711436586065690716)) (node (node (lf 1008911880453030032) (lf 1008889885857382424) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670170696942895236) (lf 129751499767816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 6778560549) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 7379562404179991855128) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 6567779561946705330196) (lf 57730333745161) (lf 57730333745161)) (lf 16577847527)) (node (node (lf 6198790635083801870468) (lf 3473751) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119165653132) (lf 1080987063388209180) (lf 95119165653132) (lf 95119165653132)) (node (lf 1071971074416656582) (lf 104464611000356) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 139104127590605)) (node (node (lf 114908697059465) (lf 954852741401444376) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098979476296319140) (lf 102266661453876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 974871) (lf 127556503011396) (lf 974871) (lf 974871)) (lf 68727329169461)) (node (node (lf 101715094446217) (lf 1179676) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581247) (lf 123159127523406) (lf 1581247) (lf 1581247)) (lf 12986944728738600517712) (lf 141304358985919))) (node (node (node (lf 4630683653) (lf 3227955) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 9298113859841822457880) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 17181081620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108608430249)) (node (node (lf 11476770955) (lf 3162467) (lf 11476770955) (lf 11476770955)) (node (lf 130854635782310) (lf 8265006128515753967656) (lf 130854635782310) (lf 130854635782310)) (node (lf 12396716473473078755400) (lf 107763280150566) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 132507192058063)) (node (node (lf 12013707411) (lf 1080956277062393896) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544570687526) (lf 123157382692916) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 6510288969) (lf 8560226106682844512324) (lf 6510288969) (lf 6510288969)) (lf 1135041811574325428)) (node (node (lf 12550627467) (lf 1144013271063314484) (lf 12550627467) (lf 12550627467)) (node (lf 141300197744801) (lf 1310803) (lf 141300197744801) (lf 141300197744801)) (lf 876647) (lf 141304224686273))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999369) (lf 112161729380380) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162635) (lf 11946688562) (lf 59928820162635) (lf 59928820162635)) (lf 7449960491)) (node (node (lf 112709673787531) (lf 3457393) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816485367955) (lf 139649252048936) (lf 102816485367955) (lf 102816485367955)) (node (lf 132505178579089) (lf 15838576688) (lf 132505178579089) (lf 132505178579089)) (lf 62129722695761)) (node (node (lf 99516071190661) (lf 1080969471201902627) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 138550948364346) (lf 106115288703129) (lf 106115288703129)) (lf 104576584825608356753915930) (lf 16980598971)) (node (node (lf 104464343285902) (lf 1080977169931173966) (lf 104464343285902) (lf 104464343285902)) (node (lf 97926681079912863791333380) (lf 1153011673687425032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990819) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 3391821) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1400875) (lf 1008916274136809500) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 747687701318516772) (lf 130305886822541) (lf 130305886822541)) (lf 68727060930637)) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 927853684967718988) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 134152767569976) (lf 1744981) (lf 1744981)) (lf 1085498367919587536)) (node (node (lf 1237139) (lf 17046986878) (lf 1237139) (lf 1237139)) (node (lf 105015911211163) (lf 131954281152576) (lf 105015911211163) (lf 105015911211163)) (lf 6241820749) (lf 141304224653533)) (node (node (lf 417827) (lf 92369177608216) (lf 417827) (lf 417827)) (node (lf 6912811079) (lf 1153051256106614792) (lf 6912811079) (lf 6912811079)) (lf 15638241445) (lf 3375385))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 90117) (lf 90117)) (node (lf 10773132748219717271556) (lf 7084360455804573614104) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893165191) (lf 101164599672846) (lf 13893165191) (lf 13893165191)) (lf 16443547813)) (node (node (lf 92918464454791) (lf 3457359) (lf 92918464454791) (lf 92918464454791)) (node (lf 12550774955) (lf 1008918473160097820) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 1044925280483147812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104396091627)) (node (node (lf 113809185431687) (lf 1597475) (lf 113809185431687) (lf 113809185431687)) (node (lf 101716973740197) (lf 1080977171810222158) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 8707908139066776682552) (lf 134705007206597) (lf 134705007206597)) (lf 7852679219)) (node (node (lf 10330573011789929414664) (lf 10201727000) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998013082) (lf 112163608428616) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 8389369885) (lf 1153060609606910172))) (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 9298023787849274884120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 6789203541226405904404) (lf 128106595147973) (lf 128106595147973)) (lf 9076870068535266164902)) (node (node (lf 7379454317793767399556) (lf 3440987) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819194023) (lf 17046683676) (lf 12819194023) (lf 12819194023)) (node (lf 1712209) (lf 1153055656032239652) (lf 1712209) (lf 1712209)) (lf 8855504637150434525356)) (node (node (lf 114909770817673) (lf 13087473688) (lf 114909770817673) (lf 114909770817673)) (node (lf 4228325427) (lf 8265006135112823734324) (lf 4228325427) (lf 4228325427)) (node (lf 1777815) (lf 130855843250256) (lf 1777815) (lf 1777815)) (lf 139104664576213)) (node (node (lf 7969714099905612644488) (lf 954855489643642920) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325179) (lf 131955623329876) (lf 17114325179) (lf 17114325179)) (lf 141302345474257) (lf 1153061709118619838))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 9372026936926361485336) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 9002947938064399990804) (lf 1663051) (lf 1663051)) (lf 1080992019110461640)) (node (node (lf 11476885643) (lf 3228009) (lf 11476885643) (lf 11476885643)) (node (lf 167130062790696) (lf 8855355982071061905448) (lf 167130062790696) (lf 167130062790696)) (node (lf 123709085573321) (lf 1153022671085568042) (lf 123709085573321) (lf 123709085573321)) (lf 17114718443)) (node (node (lf 15944596496403) (lf 112163273670732) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 8265006138411358617658) (lf 1515577) (lf 1515577)) (lf 14564368537) (lf 139654554599654)) (node (node (lf 1279072873654468628) (lf 900825488254632000) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140750441922720) (lf 2097235) (lf 140750441922720) (lf 140750441922720)) (lf 1990885) (lf 1157564759124213952))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 864790088797028380) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162573) (lf 13959954512) (lf 59928820162573) (lf 59928820162573)) (lf 15906726091)) (node (node (lf 112711552835717) (lf 3449251) (lf 112711552835717) (lf 112711552835717)) (node (lf 1089973376486105250) (lf 1008905284121002036) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 8855446076609906966728) (lf 1153022671622438962) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507192107241)) (node (node (lf 954846693886673028) (lf 13423370312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532881048) (lf 109964048269376) (lf 105565532881048) (lf 105565532881048)) (lf 2056403) (lf 16846250171)) (node (node (lf 12953329809) (lf 16107307120) (lf 12953329809) (lf 12953329809)) (node (lf 125908377215173) (lf 1044909887320358920) (lf 125908377215173) (lf 125908377215173)) (lf 7047258181) (lf 3326217)))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 1138821) (lf 1138821)) (node (lf 10773348927598900822020) (lf 9371756720948718764056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 17181032462) (lf 44535120453641) (lf 44535120453641)) (lf 7449927719)) (node (node (lf 92918464454789) (lf 3424597) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550758539) (lf 1080977167783411740) (lf 12550758539) (lf 12550758539)) (node (lf 61028331806735) (lf 9002812838871671652388) (lf 61028331806735) (lf 61028331806735)) (lf 139104127639725)) (node (node (lf 1171595) (lf 1179683) (lf 1171595) (lf 1171595)) (node (lf 134702322573477) (lf 15033794656) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 107764890763326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880243)) (node (node (lf 10330573028832560971784) (lf 102264245534748) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592315) (lf 138551887888456) (lf 4362592315) (lf 4362592315)) (lf 14832804045) (lf 14093884496544902529118))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1409359877) (lf 1409359877)) (node (lf 15503532199) (lf 9371846792941266337816) (lf 15503532199) (lf 15503532199)) (node (lf 128107668906181) (lf 9002839851673342902292) (lf 128107668906181) (lf 128107668906181)) (lf 13282160193960349040712)) (node (node (lf 5033271307) (lf 3375457) (lf 5033271307) (lf 5033271307)) (node (lf 16040583339) (lf 7527082322370501181480) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412361) (lf 1044926379994775590) (lf 53331750412361) (lf 53331750412361)) (lf 1957999)) (node (node (lf 936836693155233928) (lf 123158389325852) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4228325399) (lf 7600977391653600460852) (lf 4228325399) (lf 4228325399)) (node (lf 1630359) (lf 17181769832) (lf 1630359) (lf 1630359)) (lf 139104664330421)) (node (node (lf 7969822190145161560200) (lf 102266125287482) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1441187619047669808) (lf 131956428636256) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1153045214430691536) (lf 141304359002353))) (node (node (node (lf 11074183301) (lf 3391803) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 918826688060915740) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 1098968479770247204) (lf 13893214411) (lf 13893214411)) (lf 1080992019110232232)) (node (node (lf 1206980094170578948) (lf 3195245) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369155863667154984) (lf 116559507521576) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085573265) (lf 134151828045866) (lf 123709085573265) (lf 123709085573265)) (lf 1974385)) (node (node (lf 46732801187861) (lf 1597612) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 109963645616186) (lf 4362543145) (lf 4362543145)) (lf 1007709) (lf 8389615675)) (node (node (lf 10805764239) (lf 927851484065415240) (lf 10805764239) (lf 10805764239)) (node (lf 614467) (lf 87970057420808) (lf 614467) (lf 614467)) (lf 1990887) (lf 3162371))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 12482723868) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 2097312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943787)) (node (node (lf 918828891648401546) (lf 3391869) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1482805) (lf 1008908582655885370) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906933904) (lf 17181327410) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507192074449)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 113262583201856) (lf 1531963) (lf 1531963)) (lf 2056347) (lf 14020088513050675347548)) (node (node (lf 123705863905425) (lf 756688302966538264) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167502018) (lf 1153022668803866632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315693605) (lf 3293453)))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1138823) (lf 1138823)) (node (lf 99517145063557) (lf 7822257240352062128152) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166948361) (lf 936836693356052500) (lf 48933166948361) (lf 48933166948361)) (lf 16577798375)) (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125925) (lf 14227767324) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 8560118002699601379364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104396091597)) (node (node (lf 88520417992845) (lf 139648916652158) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702591025301) (lf 17047060606) (lf 134702591025301) (lf 134702591025301)) (node (lf 974937) (lf 134153170223166) (lf 974937) (lf 974937)) (lf 68727329415253)) (node (node (lf 101715094462601) (lf 113259361976348) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575611) (lf 138552156323916) (lf 12953575611) (lf 12953575611)) (lf 778319) (lf 115457101795695841518534718))) (node (node (node (lf 2483134469) (lf 3326257) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 8265096191712208519192) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 129752305074196) (lf 128107132035209) (lf 128107132035209)) (lf 13282160193960214593576)) (node (node (lf 5033517067) (lf 3490145) (lf 5033517067) (lf 5033517067)) (node (lf 16040386703) (lf 102265856147496) (lf 16040386703) (lf 16040386703)) (node (lf 62127843418185) (lf 8560118003799113007142) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735787)) (node (node (lf 3422773267) (lf 138546787147804) (lf 3422773267) (lf 3422773267)) (node (lf 4228276263) (lf 113261777895476) (lf 4228276263) (lf 4228276263)) (node (lf 6510288981) (lf 17181818990) (lf 6510288981) (lf 6510288981)) (lf 1135041812513849524)) (node (node (lf 1269899) (lf 927840488949137460) (lf 1269899) (lf 1269899)) (node (lf 175926222979120) (lf 138554572243056) (lf 175926222979120) (lf 175926222979120)) (lf 1153045214162190496) (lf 141304358904001))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 31339370061833) (lf 11274616860) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 11409817642) (lf 13893197963) (lf 13893197963)) (lf 7315742795)) (node (node (lf 9887797112474035109892) (lf 3162479) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3557187603) (lf 131952670539816) (lf 3557187603) (lf 3557187603)) (node (lf 114912724066449) (lf 1062950674377408560) (lf 114912724066449) (lf 114912724066449)) (lf 62129856913489)) (node (node (lf 99516071190675) (lf 1144021519816441908) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542169) (lf 116560715481146) (lf 35737953542169) (lf 35737953542169)) (lf 1007691) (lf 17114833147)) (node (node (lf 87971266216078) (lf 927853683088670796) (lf 87971266216078) (lf 87971266216078)) (node (lf 1613893) (lf 6125057697579801018376) (lf 1613893) (lf 1613893)) (lf 1925315) (lf 3260675))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 12885426204) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724033677) (lf 1071984265401319528) (lf 114912724033677) (lf 114912724033677)) (lf 1941613)) (node (node (lf 148435076464646) (lf 3539325) (lf 148435076464646) (lf 148435076464646)) (node (lf 29140480991253) (lf 927851485944463432) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 107764488110136) (lf 1728707) (lf 1728707)) (lf 141303419347153)) (node (node (lf 10268893331) (lf 15033983072) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 8855446067257749012544) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 6510321741) (lf 1711436585663037532)) (node (node (lf 303139) (lf 10200776728) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 17180983304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906709733) (lf 3293455)))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 7527136356769936703512) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135754527527676485877828) (lf 6789140490831622602772) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040911047)) (node (node (lf 7379382255801213173892) (lf 3490135) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129753983303844) (lf 15033171996) (lf 129753983303844) (lf 129753983303844)) (node (lf 936862535504150670) (lf 129753378816036) (lf 936862535504150670) (lf 936862535504150670)) (lf 139104127590573)) (node (node (lf 114909770817679) (lf 954870333587488792) (lf 114909770817679) (lf 114909770817679)) (node (lf 1098979476296319124) (lf 9371783757939645825076) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038938879508502) (lf 129755526299716) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 64328208916533)) (node (node (lf 101715631349897) (lf 138548129792028) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114341567) (lf 138552290541646) (lf 17114341567) (lf 17114341567)) (lf 12986944728738600517712) (lf 141304358953199))) (node (node (node (lf 4630814725) (lf 3375413) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 9371900836136794882072) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560226109437932765320) (lf 9002866873271107174420) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132506789388489)) (node (node (lf 13624254603) (lf 3228003) (lf 13624254603) (lf 13624254603)) (node (lf 130853293572238) (lf 8855301938875533361192) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912858317001) (lf 129753513033766) (lf 114912858317001) (lf 114912858317001)) (lf 16175194343)) (node (node (lf 12013723795) (lf 11275624488) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544570687510) (lf 131953475846196) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 6510288921) (lf 1153049061109858372) (lf 6510288921) (lf 6510288921)) (lf 2023543)) (node (node (lf 15944730714125) (lf 927843787484020794) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695649) (lf 13154017348) (lf 141300197695649) (lf 141300197695649)) (lf 843843) (lf 141304224555201))) (node (node (node (lf 2617434119) (lf 3506497) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335525) (lf 116559775957020) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 12349341752) (lf 42336231399437) (lf 42336231399437)) (lf 8255266859)) (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 133603213615283) (lf 900818893063913524) (lf 133603213615283) (lf 133603213615283)) (node (lf 132506252353737) (lf 2097200) (lf 132506252353737) (lf 132506252353737)) (lf 62129722695729)) (node (node (lf 117108257235077) (lf 1080969471201927232) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973658265) (lf 139650460008506) (lf 101716973658265) (lf 101716973658265)) (lf 1810635) (lf 17114816755)) (node (node (lf 104463940632718) (lf 13825605710) (lf 104463940632718) (lf 104463940632718)) (node (lf 97926681115941660810297348) (lf 747672308155727880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1597603) (lf 3178761))) (node (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1342104577679573002) (lf 1080973869248479260) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130306960629901) (lf 6789149506826970382372) (lf 130306960629901) (lf 130306960629901)) (lf 110016824881924623630630988)) (node (node (lf 9731956875) (lf 3441023) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 1008918478260535372) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 17181376568) (lf 64327135043605) (lf 64327135043605)) (lf 1153054011731837136)) (node (node (lf 1237127) (lf 17047249022) (lf 1237127) (lf 1237127)) (node (lf 138001528610987) (lf 9298239982621621616704) (lf 138001528610987) (lf 138001528610987)) (lf 8389369941) (lf 139104664527069)) (node (node (lf 1351843) (lf 810742501127651352) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 1153052355618258952) (lf 13893181639) (lf 13893181639)) (lf 16443613413) (lf 3408153))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 90119) (lf 90119)) (node (lf 10773348927599102173218) (lf 7379508360984463310872) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8486430125394151096454) (lf 7674674275065304383502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15369543845)) (node (node (lf 110510650499207) (lf 3211601) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611234443) (lf 1080976068271767580) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 140748494602276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057873101)) (node (node (lf 1187983) (lf 105564056191040) (lf 1187983) (lf 1187983)) (node (lf 101716973740181) (lf 13825835086) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 1153049060304551992) (lf 134704470204565) (lf 134704470204565)) (lf 16577896691)) (node (node (lf 10330573028832560988180) (lf 92368640737308) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126002723126591642) (lf 116561655005256) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15101305045) (lf 1139548161054703836))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9371810764144247308312) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 97866467393556) (lf 110514274869385) (lf 110514274869385)) (lf 1908841)) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 11476983951) (lf 11544100904) (lf 11476983951) (lf 11476983951)) (node (lf 44535523156041) (lf 93469628776486) (lf 44535523156041) (lf 44535523156041)) (lf 9298240007368015970476)) (node (node (lf 720655664502898824) (lf 11544059932) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825623079) (lf 105565196386356) (lf 3825623079) (lf 3825623079)) (node (lf 2023635) (lf 17181573200) (lf 2023635) (lf 2023635)) (lf 139104664576181)) (node (node (lf 7969822190145161576596) (lf 1008898685172187176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2089151) (lf 138552693194836) (lf 2089151) (lf 2089151)) (lf 123709622460577) (lf 1153061709118554302))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 138548666662936) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 9003056024455457079316) (lf 5302231115) (lf 5302231115)) (lf 1080992019110461608)) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 1369155863667154984) (lf 112161460944936) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132505178595529) (lf 114360618450986) (lf 132505178595529) (lf 132505178595529)) (lf 17114718439)) (node (node (lf 29139004497941) (lf 123156846370912) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 8855301948771138011194) (lf 4362543157) (lf 4362543157)) (lf 15101272265) (lf 2056315)) (node (node (lf 1279072873654468620) (lf 1080969473349779520) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 140750441873568) (lf 2097363) (lf 140750441873568) (lf 140750441873568)) (lf 1876163) (lf 9482770506746634698944))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 12080021532) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 15570567272) (lf 59928551661581) (lf 59928551661581)) (lf 15906726059)) (node (node (lf 774698310208405636) (lf 3187075) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089970077883973778) (lf 1080962878159061044) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8265082710607389065360) (lf 104465550524466) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419363565)) (node (node (lf 954862087250813074) (lf 13691805772) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716906541208) (lf 8855355995265201438784) (lf 101716906541208) (lf 101716906541208)) (lf 1728667) (lf 9372081034555501134010)) (node (node (lf 15100813457) (lf 1144046256412147824) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853765) (lf 140746615554056) (lf 117111478853765) (lf 117111478853765)) (lf 7047258149) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 7084387477402337886232) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 738678309751390228) (lf 57729259986953) (lf 57729259986953)) (lf 7986798631)) (node (node (lf 110510650499205) (lf 3473749) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772115115) (lf 13825064988) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465414) (lf 1153019372147982372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104396091621)) (node (node (lf 1171591) (lf 1335440) (lf 1171591) (lf 1171591)) (node (lf 134702322573461) (lf 1144037462198173792) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 114361960628286) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16846315699)) (node (node (lf 84122774184073) (lf 105562780467228) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956091) (lf 139651399532616) (lf 69823350956091) (lf 69823350956091)) (lf 16980353237) (lf 14093884496544902398014))) (node (node (node (lf 2483101701) (lf 3211569) (lf 2483101701) (lf 2483101701)) (node (lf 15503515783) (lf 112160387203096) (lf 15503515783) (lf 15503515783)) (node (lf 119310502109321) (lf 1153022669609173012) (lf 119310502109321) (lf 119310502109321)) (lf 13282160193960349040680)) (node (node (lf 2885804043) (lf 3408225) (lf 2885804043) (lf 2885804043)) (node (lf 16040419471) (lf 8264952085320225423400) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434569) (lf 140748628820006) (lf 62127843434569) (lf 62127843434569)) (lf 69826572574799)) (node (node (lf 936836693155217544) (lf 131954482479132) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7986470969) (lf 7822338320538517733428) (lf 7986470969) (lf 7986470969)) (node (lf 2023575) (lf 130857722298476) (lf 2023575) (lf 2023575)) (lf 134705544077493)) (node (node (lf 1269787) (lf 113261241565262) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 9372026976508780085344) (lf 175926223028280) (lf 175926223028280)) (lf 1013430876934635680) (lf 141304359002337))) (node (node (node (lf 13221666949) (lf 3440955) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 927833887449874460) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 140748495519780) (lf 15772262603) (lf 15772262603)) (lf 1080992018976014504)) (node (node (lf 9887797112474035109892) (lf 3244397) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1369155863667154984) (lf 9371900844932887904296) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132505178595473) (lf 17181261866) (lf 132505178595473) (lf 132505178595473)) (lf 62129856946281)) (node (node (lf 83417800140907063963435012) (lf 139649520787582) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543129) (lf 112162668904506) (lf 4362543129) (lf 4362543129)) (lf 761883) (lf 8523833459)) (node (node (lf 12819112087) (lf 954873081829687368) (lf 12819112087) (lf 12819112087)) (node (lf 1614019) (lf 1044923083607834632) (lf 1614019) (lf 1614019)) (lf 1892547) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160329) (lf 918839882200645660) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323595) (lf 140750240350270) (lf 130306155323595) (lf 130306155323595)) (lf 16846250155)) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 12483657786) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609772716176) (lf 1153035865762168882) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419363537)) (node (node (lf 204823) (lf 1144030864524427348) (lf 204823) (lf 204823)) (node (lf 34638576115755) (lf 116561118134336) (lf 34638576115755) (lf 34638576115755)) (lf 1126020867216195738) (lf 1711436586065756268)) (node (node (lf 123708011454617) (lf 837753097467166744) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 104462731952136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852564549) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 8264979098121896673304) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 1098966279941685268) (lf 57729259970569) (lf 57729259970569)) (lf 15638257863)) (node (node (lf 110512261177481) (lf 3408215) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125901) (lf 1135023662652096540) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967695) (lf 9002839860469435924516) (lf 131405666967695) (lf 131405666967695)) (lf 139104396091565)) (node (node (lf 114908697059469) (lf 94568939978776) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 7379535397975390371892) (lf 134702322458773) (lf 134702322458773)) (node (lf 729111) (lf 17181425726) (lf 729111) (lf 729111)) (lf 64329148440629)) (node (node (lf 88520954912905) (lf 123154966773788) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575611) (lf 139651667968076) (lf 12953575611) (lf 12953575611)) (lf 1040479) (lf 141304358985975))) (node (node (node (lf 4630618117) (lf 3162419) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 8855392002071987912728) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906121) (lf 130851816718356) (lf 128107668906121) (lf 128107668906121)) (lf 132506789404873)) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 16040583311) (lf 7527136365566029725736) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192781) (lf 1153022670817132582) (lf 62128917192781) (lf 62128917192781)) (lf 16175194347)) (node (node (lf 10134659219) (lf 810740302842593320) (lf 10134659219) (lf 10134659219)) (node (lf 4228276247) (lf 9298086853637220974644) (lf 4228276247) (lf 4228276247)) (node (lf 5973385289) (lf 17181868148) (lf 5973385289) (lf 5973385289)) (lf 1103514964915290292)) (node (node (lf 1532059) (lf 1080962876280012852) (lf 1532059) (lf 1532059)) (node (lf 106115691389089) (lf 139654083887216) (lf 106115691389089) (lf 106115691389089)) (lf 843877) (lf 141304358772929))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 57728186064937) (lf 98967589650460) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 1310768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742763)) (node (node (lf 1207006483456303108) (lf 3285391) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 7718002739) (lf 9372026945722454507560) (lf 7718002739) (lf 7718002739)) (node (lf 132506252353741) (lf 140749836845104) (lf 132506252353741) (lf 132506252353741)) (lf 62129856913457)) (node (node (lf 117108257235091) (lf 12483584058) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953443865) (lf 123157785346106) (lf 35737953443865) (lf 35737953443865)) (lf 614427) (lf 16980599027)) (node (node (lf 104464343318678) (lf 1080976070419546188) (lf 104464343318678) (lf 104464343318678)) (node (lf 46734412161093) (lf 738665108900970504) (lf 46734412161093) (lf 46734412161093)) (lf 1925283) (lf 3293443))) (node (node (node (lf 9740061028098481635332) (lf 3244363) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962468488) (lf 918844280247222300) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306960662733) (lf 140753058922600) (lf 130306960662733) (lf 130306960662733)) (lf 68727060930667)) (node (node (lf 1216014781350232070) (lf 3359103) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 64324987412517) (lf 1008916279237279816) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 127555697705016) (lf 1990867) (lf 1990867)) (lf 141303419314385)) (node (node (lf 1253527) (lf 16107724912) (lf 1253527) (lf 1253527)) (node (lf 11585104749883086422042) (lf 123158187999296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 8389402717) (lf 139105067245805)) (node (node (lf 319523) (lf 6641584554839210524696) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1153029265873731592) (lf 1630279) (lf 1630279)) (lf 16443580645) (lf 3227925)))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 7600923333064909127704) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135164195684672269221896) (lf 90169885884436) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040911015)) (node (node (lf 7379454313395251101828) (lf 3539287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062944631225090188) (lf 1144037459110920220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071971074416656526) (lf 134151425392676) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 139104127393965)) (node (node (lf 88520417976457) (lf 10200834072) (lf 88520417976457) (lf 88520417976457)) (node (lf 9002839869819446395028) (lf 7379562419573154644020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777875) (lf 17181474884) (lf 1777875) (lf 1777875)) (lf 13724936101522781798452)) (node (node (lf 119309428072601) (lf 139647641436188) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114341567) (lf 139651802185806) (lf 17114341567) (lf 17114341567)) (lf 1585320401457348696) (lf 141304358953151))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 123155503644696) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262138234951729288) (lf 7674728321559367811092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789388457)) (node (node (lf 10403045515) (lf 3309923) (lf 10403045515) (lf 10403045515)) (node (lf 130854635782286) (lf 105564391079976) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085573325) (lf 134151559610406) (lf 123709085573325) (lf 123709085573325)) (lf 140203907735759)) (node (node (lf 12013756563) (lf 13087604776) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245633052694) (lf 138550545711156) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 5973286937) (lf 1040503)) (node (node (lf 51129237020685) (lf 1080966174814896186) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115624272032) (lf 13959323728) (lf 106115624272032) (lf 106115624272032)) (lf 106994141370981130044981282) (lf 141303419248833))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 92919941079177) (lf 123156845821980) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 855785095008075832) (lf 59928551710733) (lf 59928551710733)) (lf 7181262891)) (node (node (lf 95117487743109) (lf 3178869) (lf 95117487743109) (lf 95117487743109)) (node (lf 133602810945683) (lf 918833291573428276) (lf 133602810945683) (lf 133602810945683)) (node (lf 123709085524113) (lf 140753058463792) (lf 123709085524113) (lf 123709085524113)) (lf 62129722499121)) (node (node (lf 117110136316053) (lf 1080971125838446656) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288604825) (lf 7527172407557188288576) (lf 106115288604825) (lf 106115288604825)) (lf 2056413) (lf 17114816747)) (node (node (lf 10805780625) (lf 1135020365459718222) (lf 10805780625) (lf 10805780625)) (node (lf 97926681115943859833552900) (lf 6789149491433807593480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8929278100447367282850) (lf 3211529))) (node (node (node (lf 9740205152083657170950) (lf 3359055) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1342130966965346338) (lf 13422362652) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8707854109071898132676) (lf 8560036937906308562980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13429788193594314408036)) (node (node (lf 113809185431691) (lf 3473791) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864341) (lf 1080976072298594380) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 1153025970560024632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1153054011731804368)) (node (node (lf 1253401) (lf 1144052856904466556) (lf 1253401) (lf 1253401)) (node (lf 855786745484361882) (lf 9372026958916594040896) (lf 855786745484361882) (lf 855786745484361882)) (lf 6241820701) (lf 9445872513900345131228)) (node (node (lf 1368227) (lf 1008900884732313624) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 101164465455116) (lf 15503794375) (lf 15503794375)) (lf 15906676933) (lf 3424537))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 8264952076524132401176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 1153022669206519822) (lf 1646665) (lf 1646665)) (lf 7449944167)) (node (node (lf 92919001325703) (lf 3375445) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772000427) (lf 13690830876) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 6789203550022498926628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057873069)) (node (node (lf 13892722831) (lf 113260637585486) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025331) (lf 14228488276) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 8781713129760258621496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846332147)) (node (node (lf 84628054252196339615170568) (lf 11543904284) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227823600260169882) (lf 9371900862525073948744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15101305037) (lf 1153060609204256988))) (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 10847144904496058220550) (lf 7822320290746845429784) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035269) (lf 9002812830075578630164) (lf 128107132035269) (lf 128107132035269)) (lf 62129454243913)) (node (node (lf 1006739467) (lf 3539291) (lf 1006739467) (lf 1006739467)) (node (lf 16040419495) (lf 7084360464600666636328) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412365) (lf 828753594659766310) (lf 53331750412365) (lf 53331750412365)) (lf 9298226494919463764140)) (node (node (lf 936828446616682632) (lf 13087637532) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825623063) (lf 7822320306140008218676) (lf 3825623063) (lf 3825623063)) (node (lf 1728663) (lf 129757942218856) (lf 1728663) (lf 1728663)) (lf 139104664461525)) (node (node (lf 7969822186296669536392) (lf 1080956279210246184) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 139652204838996) (lf 1581121) (lf 1581121)) (lf 141302345441441) (lf 1153061708850118846))) (node (node (node (lf 11074117765) (lf 3522871) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 139648178307096) (lf 31339370061861) (lf 31339370061861)) (node (lf 5167996939) (lf 11007164452) (lf 5167996939) (lf 5167996939)) (lf 8855486620552901755048)) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 167133284016168) (lf 8855364989270316662824) (lf 167133284016168) (lf 167133284016168)) (node (lf 114912858284177) (lf 127554758180906) (lf 114912858284177) (lf 114912858284177)) (lf 17114718415)) (node (node (lf 46731190542357) (lf 1409059) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 105565599039546) (lf 3825639465) (lf 3825639465)) (lf 15101272217) (lf 8523849851)) (node (node (lf 10478164980977407000588) (lf 12886081600) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 2097247) (lf 1597507) (lf 1597507)) (lf 1876131) (lf 1157564758318907584))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 954865381221548060) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947140) (lf 15839002732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846282987)) (node (node (lf 918813498284261508) (lf 3219847) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061900174174208146) (lf 12081004596) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8855378520966094717072) (lf 129754318340146) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 132507192107217)) (node (node (lf 954862087049461892) (lf 13826023502) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532782744) (lf 112163071557696) (lf 105565532782744) (lf 105565532782744)) (lf 2056395) (lf 2072701)) (node (node (lf 15101075617) (lf 16912613500) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 101164197019656) (lf 117111747289221) (lf 117111747289221)) (lf 7852630117) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 7379535382582227583000) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874309) (lf 828750302298963988) (lf 57729796874309) (lf 57729796874309)) (lf 6912794663)) (node (node (lf 92919001325701) (lf 3490133) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633913990596238000266) (lf 1008922871206674460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100948774286038799349235726) (lf 101166076067876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507057823949)) (node (node (lf 1695887) (lf 1179715) (lf 1695887) (lf 1695887)) (node (lf 101716973625493) (lf 16107536496) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 127556100358206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056519836713138)) (node (node (lf 101715094462613) (lf 109960827043868) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523358271) (lf 116561923440716) (lf 8523358271) (lf 8523358271)) (lf 16980353229) (lf 14093884496544365527102))) (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 1035920284480454790) (lf 9371864807339775852568) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 104463537258516) (lf 128106595131529) (lf 128106595131529)) (lf 108807456308923179341512744)) (node (node (lf 5033287691) (lf 3440993) (lf 5033287691) (lf 5033287691)) (node (lf 12819161231) (lf 98967321215016) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192783) (lf 101166210285606) (lf 62128917192783) (lf 62128917192783)) (lf 13503584177088541573222)) (node (node (lf 1204243) (lf 1335324) (lf 1204243) (lf 1204243)) (node (lf 3825524759) (lf 112162266251316) (lf 3825524759) (lf 3825524759)) (node (lf 1108004269683425430) (lf 134156257230956) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1135041812513980628)) (node (node (lf 3959660571) (lf 123156846215264) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028272) (lf 138553498501216) (lf 175926223028272) (lf 175926223028272)) (lf 1153045214430691488) (lf 141304359002305))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 1008898681950502940) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 11141382182) (lf 13758980235) (lf 13758980235)) (lf 1925227)) (node (node (lf 1207006482449645572) (lf 3309933) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1466419) (lf 8855446054063609479208) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 12348489776) (lf 123709085556937) (lf 123709085556937)) (lf 62129856946257)) (node (node (lf 83418980840614172431630340) (lf 12080930868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825541145) (lf 113262180548666) (lf 3825541145) (lf 3825541145)) (lf 680011) (lf 8523833451)) (node (node (lf 12819112079) (lf 1080973871396290632) (lf 12819112079) (lf 12819112079)) (node (lf 1630403) (lf 1071944681372106760) (lf 1630403) (lf 1630403)) (lf 1892515) (lf 3227907))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 828755251310133384) (lf 954868679756480540) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130305886871693) (lf 1071964474192019524) (lf 130305886871693) (lf 130305886871693)) (lf 15772246187)) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579221) (lf 12886310976) (lf 31339638579221) (lf 31339638579221)) (node (lf 696403) (lf 1153055656971763762) (lf 696403) (lf 696403)) (lf 141303419347177)) (node (node (lf 188435) (lf 1144030866671910996) (lf 188435) (lf 188435)) (node (lf 34638576050203) (lf 9298113881832055013440) (lf 34638576050203) (lf 34638576050203)) (lf 1810525) (lf 1711436586065756252)) (node (node (lf 123708011454609) (lf 918817891967795224) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 114358336749576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852564517) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 102264782405656) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 140748226986004) (lf 57729796874249) (lf 57729796874249)) (lf 15638257831)) (node (node (lf 110512261243017) (lf 3424599) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 1144030862041055260) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717199) (lf 1153022670682914852) (lf 131405532717199) (lf 131405532717199)) (lf 132507057627309)) (node (node (lf 88520417992841) (lf 878300893584719896) (lf 88520417992841) (lf 88520417992841)) (node (lf 828761849185206420) (lf 7600896326860307644468) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 974919) (lf 114362363281476) (lf 974919) (lf 974919)) (lf 68727329300565)) (node (node (lf 101715631349909) (lf 131951059927068) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117051) (lf 116562057658446) (lf 140200686117051) (lf 140200686117051)) (lf 1843297) (lf 141304358985967))) (node (node (node (lf 2483200005) (lf 3195187) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 116558433779736) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 134150351650836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789404841)) (node (node (lf 10403029131) (lf 3539297) (lf 10403029131) (lf 10403029131)) (node (lf 104465014505614) (lf 7600923341861002149928) (lf 104465014505614) (lf 104465014505614)) (node (lf 62128917192777) (lf 104464745218086) (lf 62128917192777) (lf 62128917192777)) (lf 140203907735783)) (node (node (lf 10403094675) (lf 954870334661230632) (lf 10403094675) (lf 10403094675)) (node (lf 4228177943) (lf 116560312827956) (lf 4228177943) (lf 4228177943)) (node (lf 5973385241) (lf 1153035866567475262) (lf 5973385241) (lf 5973385241)) (lf 9298262528114529304756)) (node (node (lf 12550627475) (lf 12080775220) (lf 12550627475) (lf 12550627475)) (node (lf 141300197744825) (lf 139654889193596) (lf 141300197744825) (lf 141300197744825)) (lf 876645) (lf 141304224686305))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 109962706092060) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 17181179952) (lf 1679437) (lf 1679437)) (lf 7449960523)) (node (node (lf 95117487743115) (lf 3342703) (lf 95117487743115) (lf 95117487743115)) (node (lf 92487031319405306755432466) (lf 138549740404776) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085556881) (lf 12751192112) (lf 123709085556881) (lf 123709085556881)) (lf 62129856716849)) (node (node (lf 117110136283283) (lf 13087752250) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703145) (lf 131953878499386) (lf 106115288703145) (lf 106115288703145)) (lf 1007643) (lf 16980599019)) (node (node (lf 104464343318670) (lf 13691387980) (lf 104464343318670) (lf 104464343318670)) (node (lf 46734143692805) (lf 8560027915313891016712) (lf 46734143692805) (lf 46734143692805)) (lf 1990851) (lf 3350935))) (node (node (node (lf 9740205143286557491204) (lf 3375437) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936279962452104) (lf 927851479636181020) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306155323533) (lf 140753327358060) (lf 130306155323533) (lf 130306155323533)) (lf 68727060930661)) (node (node (lf 148439304364038) (lf 3383707) (lf 148439304364038) (lf 148439304364038)) (node (lf 64324987412501) (lf 13423181896) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 129754720993336) (lf 1728659) (lf 1728659)) (lf 1153054011731837160)) (node (node (lf 10268893319) (lf 16913031292) (lf 10268893319) (lf 10268893319)) (node (lf 105015911276699) (lf 9371954901322555981888) (lf 105015911276699) (lf 105015911276699)) (lf 6510321693) (lf 141304224719085)) (node (node (lf 352291) (lf 7084306412609045069848) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 1153049057083326472) (lf 5302198343) (lf 5302198343)) (lf 15638241477) (lf 3277077)))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 8855301930079440338968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877768) (lf 9002749779680795328532) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16577781927)) (node (node (lf 7379454317793297612932) (lf 3359067) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129753983303820) (lf 16107044892) (lf 129753983303820) (lf 129753983303820)) (node (lf 1071971074416623758) (lf 17181212708) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 9298240007368016167116)) (node (node (lf 114908697043081) (lf 10939990040) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098977826827436180) (lf 7527136372163099492404) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777863) (lf 127557308317776) (lf 1777863) (lf 1777863)) (lf 13724904574675183108148)) (node (node (lf 119309428007049) (lf 864783497096069160) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564859) (lf 8855446078252865290324) (lf 1564859) (lf 1564859)) (lf 1585320401457348688) (lf 141304358887615))) (node (node (node (lf 10000343173) (lf 3506485) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 9371954879332323426328) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 9002893894868871446548) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 128108474212521)) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 130854635749518) (lf 8855337967672552390696) (lf 130854635749518) (lf 130854635749518)) (node (lf 132505178595533) (lf 17181229094) (lf 132505178595533) (lf 132505178595533)) (lf 17114734831)) (node (node (lf 7748434236364146507923) (lf 98967590559796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544570589206) (lf 139650057355316) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 15101272277) (lf 17114783987)) (node (node (lf 1279038238836817932) (lf 12483428410) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140750441922744) (lf 15838576723) (lf 140750441922744) (lf 140750441922744)) (lf 1892581) (lf 1157564759124345056))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 131952938975260) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 12751994942) (lf 59928820162629) (lf 59928820162629)) (lf 16040960235)) (node (node (lf 112709673787525) (lf 3342709) (lf 112709673787525) (lf 112709673787525)) (node (lf 133603213598867) (lf 927840490828185652) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178546321) (lf 101167015591986) (lf 132505178546321) (lf 132505178546321)) (lf 62129454063665)) (node (node (lf 117110136283269) (lf 12886237248) (lf 117110136283269) (lf 117110136283269)) (node (lf 864792845361676440) (lf 7822320312737077985344) (lf 864792845361676440) (lf 864792845361676440)) (lf 1810587) (lf 17114816699)) (node (node (lf 12953329817) (lf 14228258900) (lf 12953329817) (lf 12953329817)) (node (lf 117111747322053) (lf 8560036922513145774088) (lf 117111747322053) (lf 117111747322053)) (lf 7315726437) (lf 3227913))) (node (node (node (lf 9740205152083657170948) (lf 3408207) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1342130965958639626) (lf 927853678659469340) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8117504253868195217548) (lf 1153012775078117412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13429734148749317144652)) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 13691617356) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 8560226100085774745656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153054011597586640)) (node (node (lf 31337759285257) (lf 83572547616792) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 138551351017536) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8389369933) (lf 1153060609606975724)) (node (node (lf 1400995) (lf 11543969816) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 129751768203276) (lf 13490512007) (lf 13490512007)) (lf 15906676901) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p29194 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a3a75ac809116a23c2759c64b18c93ac62a181a49d5f1ebc74a4ead8aba157c1c04eab8282070a6bbc0931aed3aa63de8e8c9d4f022404080249d4b1ee41e2484b91da212a420c8f710813a8e3618ea0912723dc449851a9d431cfc3a085dc9d3f1e043c1865f0bf61a8a74ec4db1d3715142d5485d90be217274cc8fd1107236c4414e978d2613642414e958ea61e8a749c72b0b1a1e02748c14703093a3e3c68e250b393a3627085b09d170e2c1d64e878f763a1a6a9c3a31aa53a263d68e878b1216ba285c15d0a153a1608384ba9d07185c3234e81899a127a73fc58709aa16aa73ec14503850f061cc83c09bff37fc47a4e7b872a354a70cc5771c3139e608281f09bd713c46f54e778b0e135c2d64e758ad61e02739c33b1087238c4214e718aee14ec70c81851cdf22bc3fec8e30ff923ae47688eb0ee139b63a38e149cd71624734c7590f0138561c78e151c39380e70188f49ccf0e7c6a94e498b2a15dc7244e65873e37f2731c6bd093139861ce81d50ad61e8a72fc75d0eb6177272ec04502c2396e00d80ec8e1f13d43ad870e9cb31d7c1d187a89caf13c42c5850a9cab13c42854e5387be141a728c5750b22215445588e9075e167c36e87709c9f13c42834e4d916a22ca6f9c65f0dc637ca725c13905c1392629d8e270b39391e0b681849c8b06bc0e14e43900a1fea720c3a501471afc3d340a1814200240514e3f874a1e8a71ec34d0759376630885f31bb138ee0cb8cfa9c730b446754e378d861b142ee4e358d7e1e82702c4ef1c0938ce3a5876e99cb0b446724e3185a2316235bc6b30d6e1772717c349067538b60d980f903a538ae16881aa9c1714dc2778e0a908f217c4234e299a8a389e1d688b3116a216a712c8ab1c4723dc47a4e218b1e1a4c3c14e1f8e8e38762ca873d071e1e3270dc28d0bb9386629d859c9c2f1e3470ac8f511ee21541d64e018e7a0e3c7004e1391da23aa708c8ef111613fa444c88f116a23c43b74421884221be44488ed10dd383e3b78d6d1a89222e471888a9aeb13bc29984ff1aea3512700c5950e8e38043c68e0d91d623b447c4e0b89fe0614704c88911da1fea703c3a10f45381627f888b11c6201c0e14d6d9ada23aa402c8ed1009380e47b88549c031d1c3b74dff91ee200a6fec1751aa5081e01d82069bf7162c1ef8508902f01e440b88e50fb51886310861f0a5d237e0fe862111bd1ffe45a87fe9bf3180428287389bef185c6ed4df58bea19126f9c5f30d45378e33280b9052a0a3a410c2c31042203a077c0c30ad903ae075800b01dd1c2e100870b1bc608ba6f8c6010e6137be32c8dec8b4b147c29085a49bdb02b413f4deb8b0a142a434c8a910d137a66dc880c9bcf0ffc0124de5879213ec1ed4de3802a0ba26f0c80f10420b126a0c2011a81377e05380ca9bbb15042974ddb8be619126ecc6e30c8d237e035822e8cd3013433447d78fae237a6ebc82f118723844614dd5837206dc0124dd387260df23f3c8e70fcd37462c787808f971f2c0034dcf902e23946e6c82b0585372e2ff86a09b93238446643f3879a11e41f94dc7879217b427d83dc9b8b1fd447087e8906b1504285480191ca20d23ecc7d910011e1e2b384828eff1dfc2ae87869b870f341f94dc180d614ba6dfc6110c8d19f633e82c51b7b208446547cd8caa07dc3e64dbb8fce2086473882c8f9b02a4232867f11921f34410827e91a31f5c4684db991ca205a6dbc1fb009e1814110481b8c2219123e8c7d1103536d632a827c9b671984331856c9b630b146d7c81711ca20aa411c8e7104536b66d387e49b570f34027860507dd36a61e6804f0c0a0fc26d3c8e5104120de4738836890f014c1174481890e156c2404da5889e120a6d1c8cf0fd722a43f54da18fd2367e470886485cf1c241734d9d83f6013c302821e9b372334408c8e11021082e2f580370415366633780c5051d22ee3e888bb0b79365e33f882111ca2322354c5850a7e16b2352c6a50b821aa26cac1f700b2089a6c9c5fd0ef9274e384830b0e69272e4e589d3096612944ec49cb93a6273c25489ca9b2326dc4ef871913cd274e4e989d5095a27226c7c0570c12089a6c6caa50c522bda6c5c27504de17e43214d89818a15b26c3c5dd0d721a8a2d2c5a70b4a1e842b3849890e7236c439464d8a8a13742d6464b8c9a16fc3254d8589e214fc2974bd7847e08cc5eb44bd897a360e225849a9b03199c3644d7f870a35f63b187610bb935ee6ac81db088306cc012443b8882147c21d4669879a141430083f28ccf19a4333856c9af315240d34d778a9206a26bac8ad0c6723b444446318c6616d43184d739116238c4034d718aee07042cd8d6f900a35b647688ac9ad7111423444bb87f6112c25d849a9ad31d646b3c283070535961fd849e89870fec261849a9ac71d7c3d24d618b0e16aa6afc7590f093576156838286ff2f6c5f0824317c506ae0d78370834306ac29181a086fb0dfc2b5837c9ab7181c32c86b09ab305e40d881da9aaf17d43214d558d161a6c2ee4d53836a07526a8c34507160b4419d4d4f82da05240c34d4d85a20c026a5c951129e17726a4c6d30d9e349a6a3c1a3034a02441b04d458b2214cc2b8859c9a87350c1a683491649350e51083451411166629d8598816f02dc05d856c9a8304e41724d3f83e6081a69ec04501cd) (q (ReplayFast.packedGroup 6 0x14b40ea4f718af6052438c84fe9edf03242424e3f8ea638fa7b6c05f01353dae3af87a29ed3010c01e84809ecf159c241847d00920fc27b2c04501c93d8e70481809ec311342ee4f5f8aa61e2a7aec28b070523de29f88f69eb719442ef862f0cfe229c4604f59836a076a7abc01b02c13d563ec89009e2b172c39746678e223c5224bc667092e11527a9c3fb09353d4602183ec9e9f0254320812d025610ec0248f4d816a03b27a5c10909393d26084812a9c4b38942ce488d8c6622b42ce487b87aa3bb4233887b11193d1e7768633115a166a437c57907aa21bc7764f4582f200927a1c7470f193d062b484a09e7f1cac2874f3d8c020fba61ec3d518791ce635580f107ee124a399c7390b861cca79dcde11a7d3ce62f28d3e9e6f05e409f4f358a1e36ac19048a18faa2282799c5f707dd3cae366848c9e4b160c7194f0f90620b0a762c66b051d39f60278605044539c63a987a09c1f3cac3d04e05888a12326f6c5771e1d36d623385530ee1363e02683ee9b0f1ab42464d758bee0faa6b8c8130fd60352471c8e30df9353e01f80430a112f5e0a0850c91ef16142d548ed8e7a1e2a473c34f1d8923962a18f2491c7197c6c348e18afa381246dc5751c1d235e2c88e70890f07f424348d58b2235c2469c5711ae9232e2c18e7c918f0d146a648bd8a6e353a103c5f1040d22e60fa8dec916b08f45eb48a9848a363a42fc1f71b69082e0f9820a8b4316442d042d783f20b5a113c1f5044d09fe0fb827e84f707dc13d427d83ee09f2140c1f705010f661e483d887b70f241ed43dd87920f72102c1f30409123e2c9848e89ff13bc27f459f8b22167a3c6c5950f191e3e2ca878e8f1716543c547938b2a1e4a249c593092512362c9848c8923164c248420983e60822101c1f30405214642f8850913b22d444e4875916a21d2404c8b510111f3e47087ce8feb23843fa47df91c21f7a431c8e710c5203e473880e914f239c465487b91b621ea44ac8e3112920f6471883c913323b444c487991da21e244dc8f71135212647b884890a7214c46b48a590a6231a435c85310d51fce45487f28fc322a43f047f791aa1fda2dec8e50b791f2e47287ca9147239446947ef91ca1fba2dec8b90b79228645e85bc8ab3229c2ac489f9146156244ec8a50ab1226e44f8558913322842ac451b9132146a44bc89d0a35225644b851a90eb226c28d47d3912a146a224c8750891001e3e980068f9f1f3c0034f0f8a76166e2c8859a82770c1c384813b05c9394e2a0858b1ca53c2e0ba81d48f2316543c843e38b1a0f8a777c7b71e1d3b362a48f0a898b13147774ea98ea63b32725c1ef1d511c2e1008e4a8c3f187c3854dc78072371a6f7c1f71bdd274e30189d285cf0804173422383f6088a110c1fb04410fae1e683ea87e30f341f8413f89ee04fa10ec1fb0439087e0fd821e845f07f4117450f89e2143a284c4f10a111436278850c88ab0f4422a43ed879a0fb21f7c3cd07dd10161e78404851f07fc14742e984020ba2172c20105c90b8610082e085c7080417144cf8a8a133a387c73f0e1d378e0ff8de29b3307fc6cc4f31821212f22ccc53b0b22062473785989e5f048c0504f2d8b9619121f1c4f10e4e0f8a795c7270e461ada794c6831d413c9e17e82ff191d3c960d281a902aa3a9a708c7191c21133e2c384cf0b59141e2c8834f0a0d372633f88659b922192791c5831c893c6e38c8f1a9c2313bc2c18e109e4321f44784f1f8bf2191a78ec7470b061dba708c76f02963842703c75f1c0d21be437841a9c33164470c40f981f203fc0124f1b8b06381278cc1751aa516762c8859c9e2f15f40a38e449e2b050472a43ab9c060eaa789c7570eaa1772438c8e310e113f627781471c8a35cc27e4f0d8d1a3c32788c8b71c8a202e42f880a9daf162476b4f0f8b123a32786c6830bb93c2e0ba81dd0126068a777c6c11ddd3c263d587531c692bee2528afa91eb23dc2ca88f50f193c1e3a987ab1de71afc779483991c220e2782c5911c3222ac47b88f51e071d442ca83910e7a1e32780c80311ee212477fc751072238aa040c1dd02ea041409581d3010202240d884409dfb07740ba8107099a074c2b48efb8d82127277cc1750abe3bde08281d29d1b0794746450b8a86142a77ac0c908d53bce1d287a49de3037c0124eef821e3592776c4ef09f93bae2c48ee98a8e07842d74ee78afa3b960a38e0a9dc7197c7504ee187ee107a76fc1eb0c993b761a582c107613b6e0a581c29c0b052c70247d5800e22a43ea450b8e56142a76cc0c90381223e2a48093025a04ac05a80ed0092011421c852b0345130e08484c290fb22d4447435186aa0d444fd418b91ee21f20c0c18b0a2a060276bc7b71d393b560f08e649da7155c2a581c29da30bdc0e14ecf830a1ff442c4e5389e2394a6fdc4f11bf53b363d58ecb8d7e1e9246cc8db11b1141e0b68e7087c70f8c2834ec9874637f241ac4f10b1a1cac41a4e799cf2076a6fecdfd03ba26c2748c5371d21142e278858d0a150dfe0ba81dd03a606a40d280f91d910966655825906fd3b260a98ea6916722cc45a885b07653b1e2628d649d8b05b419e824503113b0e0a381c29d83160c0a28e7d1c86061270bc5951c2d3afe0af815700493af60d78e7c9d7716343c24eb982aa009275bc6bf0f913a3e2c885750e8e) (ReplayFast.packedGroup 6 0xd5c0b68b3706863a7c53241038806040c24d4f4f801a0b927a2c09520613cde1da90189ce71ee47104185855a076a0b7c16f030a2a4a19cc73d1d1d0616739816f06ba0ce40c24f2b836205e40ea418586ba27cc2b8853306860612469c71911a522362b8888c830b05b40c24eff8e7a0cea739c16f01562a6a6c3cfbf07b131160d88f3698870e540eb4c3f82f239ea610c283053d05be0b7835d067202ac1a1816d1842078c46b89e0984340ec1ae83391821305e2c7869d0f0530561c88a4682df0d5c1ae903b015628f40b78339187105be51b85330afa05bc3d78a470b3a22ac4248eff142e06d43ac901113fd05be51b833902dd24863178079123b1f84462490189be3d3a477c8ad1c3122f60b6900491431254274489d807a039a448c4a7088a124243dc2a7053502ae0f380aa90a31a543c1484585060df23ecc5670f491c6e356879088173abc3a9873f0f023f343c1433986722a4c0a489f2867305140a58a36815740ec1ae835701560ce43da87bb0f7a102c38a8b37028a304238ac147182118560bd8f4488171ccc5498a6515462a8454f853702921cf438c8f710e8e15ec61088871116388c477878b0da21daa19cc35706ba40ec055834306722a4c53284ef0a6e05b420587110e322a842c48e690b6240245358a7d20a60b4455185950e7a0e4419d884510ea0fdc54684cb1331102e5498a65029214dc4cc830120962a1c53e85790c2a221c448818b0fb222f4205871509461384265886f153e20ec54647158b621c542c4873310a1102e8258a7d07ee102c38d8a8c90a30f5420b8c3e909b12cc22283f71b0d20ee25984451e5621ea38dc4cb0e2b310c2d8433986ae0d7481d80ab0672305c59b43d7820a075a19cc35706ba40ec82480aa8603161c82341719c96132c59d86ad166502ae51b8a0913e602ac0b883010e221c647358a4486030c0474385231cf50c064f98a09146e052c60a4171941228dc0a587bb02df1ccc5228719186d02ae504814b0686285c05587b50f7639cc5238719201902ae50b82d1035e052c2be84ef123a24841a183010e221c6438a871b148a162474390090a6228a48298a470b2a1cf477f875107222144426884f113a2404448884310121e4c77683390676071c305865707ae05bc0b880ab11410c0650b82d102960c0441d88491dfe3114523505d9dfe212c47c8f02a0b73c0c51d5059899616c282bc3930785310e2c48733188541563da8c44a0a71d4c3c050518732398608281d8988b31142d785210a463982622c55f0aba0e747b9839d0f4530fe61f8d751889305e0a28c16a09f0e640ec4c158e663052826c6bf0ded402e2c3900aa097151426e85b2a093051c60b4ee58afa05b4772504789ae16c2822c6790e961dc2821c54509b616ca820c10f03ad382e0a48e0aa07f1744351503d88aa15b281dc35d06ae059281cc89d11e1222644484fea06f0a3c156875d0f5140d640887e8a067272c2758ceca063190426f843aa05f1a54150502d809640ae3018222a0531a5414d46158af213fa309c6150c2614ba813c6c9057510862598420a04b28dc29d8ba09ff317d47fc502383ee081a810cd3519d60bd464f501f8e7a23d647a859aa03717fc80d501d8c4a09ca80dc297044506160c28e6f0b3940661db8c6aa02f0f547764e0b8af6382a80ac0ad04f5404e26485b0a0230e4c6b3500f85060a62423c847120139ce59e8e73148940366a68f031c4620ea805c4d50b611ffe3ff8184a01315142d74e73976e2d64781839102da0b4439e8e7311f5208e411882ca00f06bc2c181c49d830d247605005828a235a801c7290efd4006468867e9fff06bc0e24ffd9b4e09fa7f4c1451fd13d9e76b858909aa1a4c7b38e2091eb23d44554ffb9012213a0b4c58f0d2611f20b2c169001a059274fc14711ad382e0b687191c151a263a983b51d3e3abc3c087830d1217ec75040e5808e0392224c8bb08913fe62f9877e9fef043c2504ff595de3fce0f189b09b9719946e54ff19e463fbe6b78e189fdb1b0437e4e0b8692382a7f5c7090e693fa61a481849fcf12fc24e4fe587a215b27f1c6030e5d3f861ab82749fbf1ecc1cb8fdd8d7e358a7edc0c907a611fa7ecc5710b353f5e1cd87a49d3f1d4c1da8e9f0f493f5638c8e329a2f0f5468b4fd38a5a076a7e8c047044518fe31c863f0bb93f3e114826e9f9b17ec39a4fcb8cbe17727e4c75f07013f1e6d083d89eab3d540c44fc5851a0e0a7e1c67914b13f061248cd49f7f21ac40a4fbd8bfa0fba202c4050a5d3eee0a58c389f731c640a58c369f6f1cf444a88fa9f6b17d46ab8fb38b961cc27d8ce4d0b393ebe38387309f5b02d40724fab8ebe1ea27d4c529087d3e9e1fd84989f4b39342cf4f298d1a3ca27d1c44511353e86290852d03453e7e34984d90dfd0fb602483ec9f3b15a42414f9b87ee38127a3c5710a6612c41ea8f46911b223427f4f9983b63e5e085810d00493e563608e809f2702440d04f91812206a27a1c73d1e8523b635688ec9f1f18146e14f8d910622c27c5c17503513e262538e049f0f134c21c812707c203640124f858cbe1a8a7c1c06304e13e067378dec9eff14a42504f7d910623f43c8442187aa15e42108eec9ef701241f74f798e1a35027bbc59502da1cf443a88ff0f153a662468e990f153dd66a782769ee7))) (q (q (ReplayFast.packedGroup 6 0x1adc34485d30b8a1ebc3a987a5215a102c2c686b70d12163c2c487af0d2a0efc1a189cb924625ac4b289751262427c4b9440b8d6e1a2475783cd0ba614843d789cb2166102a4e5c9cb0f5e0d641df49cb99161d4c3d786b70d123abc1e68011004600643bd87410e7e14a429087a5198e0ba443d8c230816428449b8ea30786078c04c843d09da1b1c4e58cec98471adc3448eaf0ea6174c3d78e931845331e35b868907a23abc2928753194b06d42b64c8b8d3a42f243dc1e71d0d1ade4a481ff03f6003c00e86b703fe07ec0fe87af07860a6408982b68d6f42d414d46899d5e1d0439f87af0ea61e941e183bf1dc602ac35b903121861afc36386890b122f6c43d8bd509c6322c39490a91396347a645c7af1d5e1cfc3a0877f1aaa331a5eac5290a422f525edc5fd0c021dfa43dc7af077e0f0c34485890ea61e9436386bf2062430c757873f0e823b8c05586b70a52148443d8bd5887a10dc09184e890f71ebc1df83c30ea63abc3d28ee30156329443d8bd521520d940cd8bd313512f563d7875320621e9435f83bf1d5e3b8c05587410e7e1ca43bf8d551b192f4e5ea824b047e095c5e94bd597aa094411c8bda97ab322c5ea46b79ff21adc8554ca58e821cfc862877f0cbe355465250c58c060c4439a4ee38ea61ebc2c68e931dc5430e2c786990f0536366c68b0ea18300fc04f50bf864204e417450319d5e1ebc3a9903090f71ebc3a987a50d863abc3a0873f0f5e1d4c3d28ea1217a35543bf860310f542f63d78cc6a13f12d40b68f809d5b002400a81628ef71ebc3bd8cc69d471b8c6ed4ccb803e00440764cc7874e3fd41e14ca58bfe426410f49418bfe087a3bdceaf0e7e1d043d787530ef61e0c4a08937194a32fc1998d14994b07f411780191aa924de1ab83be8ef725041678eaf0f5e1d4c3d290bf0ef6085c75189410ef61ebc49b8311077d24de4a0877b041a3abc3a08019045e085c2c7858d042a370c1678ead0f5e1dfc14986951bb60efc1878957198e332c49b836d194924de65b8cd7185e342c11f84fb126d332e689836d19951dee2c68941059e1ebc3a987a51d5e430432f877b0d36426484f90bca183250475787af0ea61e943bf872921821b0c84c50c18f5e163c1e1829b054202e40f180e6a17f16340fd81ff217e1dec14d50bf83f6008400790bd86320c7c1ac8162a17702ac1df50b986da3332663cd0f06da331a85bc1df03a925064a0858d0f5e0f0c1df80ab03be0d924a0ceaf0a421ebc3a987a508161e0c32f894103fe3b8c1e690b38a123abc3d783c3077e065c61149419d5e1ebc3a987a50f06197c20589411846077c1e14941a1663abc3d787530f4a1e0c32f85210816364c84c801d03f6250449f90b58d3a42d24a0c2cf06fa1ebc3a9878312821a743d7840b1d5e14843a987a50f06197c6c99099059e0df44a081fb003a42cc85ac0e7053125061688940a1671ebc858c1e3078542be0f68e86a15b1afc351421d8c060872855cff90c8932961998ca4a1530f0c1df81e9214f02ac1b24ee39d5e14843d787530f4a102c3c18d931dc542960b88364a14702e47625095828e2cda611c5210ea616346118d938b1a1c9c6c98e4e9847425400f8c2291c306bc47050a18f5e1d4c76550958b1a1d4c750872721421df2645c24518f1321e53282d114d5308e2909099213e3a8400c90949833308c6438c8b05fa3062643c2fb05f2309a611cce118460bfc64350a18a4241e472785fd213f00840118ea0a13b17fc10e509b808a059a84cc00f00223a8281ad0351a7d07262c2853f0b5d06fe0df854d0391425e21b826d087142560b08025079a14220b8c35d06ae05c450450938f4a1e9c3a08e5ea12315cc2cd508f873a4182846c573096a166a0b8c35702e226da845c049210f02d4073505f8dfe125437b505183fa07ec139417183c605c2754c04b0a1d05c60b880ab06ba0d5c1ce8f2b20a2148c2968eaf210e41c482f8ea8a113012c0278508a10f05c41ce855f07ad417e008905ea0e3171c00785d902c21cc472a4ea992a241820b8c1711d5202ac1ab8951129e299459f8e191156388c7818b19072a41c2707c7831c1e1e02842c1f503f20cf247ec5750b3505c60f380ab0a7e3a1c1ab8b3d06ae02ac29f85850d5216bc3de87b5167e2cec4db873d0e8e05c43268e7709961e2c5948b2f166623f4441884ca10714fc2c2907b0e12350483e50818bf61cc283fcf2b036a41fa83cce4f20f2395283fc28320220df43b082e49d530d5c59c468987763aa475787530d121cfc3a08d550f0541f639886010a1141ee72a8e4f027241e60268160a0ef15742af8382a0eb0a0c14d507183c641c2839c4df0c8210fa7d7cf131f5d41c682f9060a0df13ac6fd84e8a0db14ac0bd849b20d7114c0125069893e1274295856903b537ee2a08dfaa0cf150421f505f8732041482881d720be148c2af9065808a012428450619e564182707c7531e52383a7bcc3831ef20df2831c5f304e5418607c84419e5607640eb817b0881417e7959051020a05ec0eb81250366022c01250539d421e9a824c08b0106009280dc04720353e067c08e90a08f397c81dc7a320633a8c3d2416f8c5e229440a40ab82de0d741ab80ab141140660f19050a01b190437e4fcd8ea223d2055c0ab02de0d5c7e68b38a01306d40eb4fcd82de) (ReplayFast.packedGroup 6 0x17142e686429a7312cc1ea8d38a05b0a4481651d581560f128e9ce230f213e3e0278f8ea3a3225444f51cf861e47360258220a39710cc32551c9809646b28e3c141041a0c8285fd0bf063147166d59146a3871c1439885bf0e85470629f8deb1e7a44d281fc5c3207d46fe332828ea31b083414c4f358e563cd22d7c7b5072e46342d751bd841a0a82799c4271e6546ee09c830505c946e62ff8220a36f172434f51b5a3624202683c05f0131340e14b86a499a7334c68186d51a0d46ce2fd85fd0a1d46c62e185d10d3d46be2539090a35b17fc1114f7985063de28d5c459113546a605c80e8a34f3ec447851a5821204a28d1c603044146863a987829e9713343608f4aa33f0a0c15c519d817e0afa8cdc3971ac546662538d6a9f073e0c13b51979ada38ca8cac7331855464e10a82a08d0f1a1c2ee4f839f06026a8c8c35707793ca67948782a31f129c5b4518d8a423daa8c5c3fb01f9462630187309b131d7c6c483829e6b39542a08f34a30f12c44e751859a9e068a8c1d18318cd1db633c876ca30734c42d48d209d2b1eb474a51818c6e18f472f50278b9e07fc2ea9026a2ff0f3c279852e94ef2a242538a76a2fb035c06e8024951312942588a88a24309a421380509a0b325c66a91211a0945ee16c9176a2f317042e48648a2ef05cc09f5175899a3d22685cc2f1a1613ec689517387fe01b221fc43f087217dc6e14fab80be00f404e4eb78742381c75b8faaa2e323e4425837080ff13bc2bc889880fb01f4000807ea2df0d6c7c9516d86420c5c38482e8a2d70e7c8044f538212131c7a94d938ea61e8c81d85211b2545a60ec81d70a46157c2d65167899616b428f8523093615a40e950178af2405a8b2c5cf03fa07fc2ea86c9057142ee11f90baa08b15fc8225037817e40da7f4c16d1fd13d9e3db8f66884314d421048db8e32236a116c1fd0459433e12490cca16f0bf48674ea38c223a8a7b8c175216d1dee05c877a840f14dc7b841f383e6081a6eec1751bb944d629f9134a15f151c857516383ce4152816c31520590f8e2a083e2a2c31d64749515f85b61c3a8aec2cf06ea09e414f506b893e1274201906aa2b71ecc1df4ddd83be39ea24bc4f11bb903062b680c1092d3c6e78d85571c2145660da87590b1e15b28abc1b503a545560ee8175035238b4753515399ee2ff42328cf2a2a31eec0e4514f8736102a8a6ccf71a5e0bec64d514b89b211fa444c719111145261ac83bca28f14fc2c28e4ea28b0f441e784cb0212126a8a1c3cd07a2161c26b847ca2830f341e785cd0b8a151426e843708720254322513f879a175c2e285430a12393c0ae8730a27314d44b54c1f983230ac1768c1e97a715ac3c148b589be44e211bcbd3046e22d463e824917bd05a626c816886f30de42b6513d8eb21e0a89dc7590ad905a61e683d102d144e61e683cf0126152421c5137899a3af268bc4a51a2d3af61e883cf1cc521be34a877e846f2f4c5f18c83046e32aa229cded1ade3af207ec0fd08a6126a41dc3f70b0214f41ea81471dda21bc443818b107544d62c285088ee70a0c10b82988edb1db42a587728e5f0c842fd83170e121cba7e7c3931bc50fce02485fd07e5020e0418fcea2671aec35a85dca2630ac413a512f840207fc1c2512d80b236ba454c1f5115144ae0318098a253003c0764941808e2502893c5f9224b011c10f51238e060b5a890c24b15491f5e3eb8814a23f1f7c412511d8bea192288cc5f904d6446288dc7850f854466020821ea22f1be4882c2652209445603c91138fc2204a888c7ef01e9443e30e822ea21b10cc04e422d8b9a08b4012510b8c2e08ba884c06300be0aea883c80d1b4e37ba3e6c5e90f99441630b910380c608ba880c65504fd43fe1818380a1fb194433f50fb90460b2287cc1230df943de22b84e29bd337a48744b5f8a722d7a87ac7eb019543ce02b90e4a1e3203c41682c6a1df02b413f50ed8cb209fa875c6d50c0e18ba874c05921c9439e02c8226a1cb182c11350e3815a4312870c65921a9437e02c8609044d3f662998fd8956b2ae455b84a71569437603c90db8fbe20ba86cc2270c5e435e452881ea1ab02b4861d0c30585434e0198202a1a3151c2d750cf85f23272066c03507b2368406650cd805a34fa6cdc5eb2192366c33f416f8c0e05ba865c0a9218905be2f2816f219300cc69f50c7885236aa862c659058e430e411827ea177016485d50bd858e36ec06750bb8c1236be1638daf044d42d62da85b90cfd42ce03c886b0fc542b6054827ea1430e6485050ab8a8e07ac73b50a987ee12ac24750a183c60f5a84fc70905c940ce2e58d56a06300f408890869efb197c34f4ee3823213b20c6c061031a43021f8c42f0bee010c1f840bd826e02f401248fd8a7223f2757c5390b4133b6356884d0e7a3df2044c5430112056c0d14cc78aee322e713859c984714e425b88f49397010c2fb842f07dd1ebe33285ff05261a8a3bdc291008e03b235bc29321391a263448347069227e2344ca09069e2aba205c7af0ea61e9435f8eaf0e7e1ebc205877f0d6e1a242e287530f06163439a858f0b120efc1a183591395102e3d7840b0b1a42ec205858f0d6e1a242e285d321421a8c757855f184616241e680230ef61d0439f87af0ea61e9475186c71ad20f0c17481e917aa40ca611c40b0b1e)) (q (ReplayFast.packedGroup 6 0xe4c422420b85fe082a972c42f259d37a66f48208993b182c119912c989f0a4c88c4c47988e31541198c4e984b309460e8c9d05ee3222612d2e5184a0bd461b52e585fe0bcc67452e38da243f20a7c039029d1b3e36790fca5c3067c21a80a0a22700bc8898078a5bf02b46f792dd81ea1fcc41352db903e20a496cc227000a09fa96bc56b03b54b561d286c7021e41a2969c34d1d15391e1a68e46a5a3079482552cf8bee192274dc4dd1d3541061cc9040a2ab05d40d49155259b0464965c1b103a523ae2a3837e909b19e42c18747109a23ac43f529d83da43427b1cf63202d219e265929c81ff05dc0ee80ff03a5053e0a7886707b94b2664f8c3905e633aa963cbf3082a3472186c30d1a81273e36f8417139d4b168db8dda950315c42b98577150110f646f822f0c2e10f2961c71911c1444e88981f2a5832014456859ea57f36dc11085f908794af670990449ed707943264185874606d47b58d630a5a06126b7cd6f1e454aee4788e4d1fb14ae60ba9019136d02f60d481a500be00fc05e52b780824ad62fc8220a09f05d40ef904ea30b150c0ad9184a5671c2417152b182ea40628e6c31523994abe02a92ad805201e2955c19b013105262f8880f10c6052410451f9874606d43af91f8818303047e9519da33a0a3a6aec1b50ebe357472c466d8cda0a3a954cce9193a0bb467c52a799ee0c9467344938316388c249523f8b0620147098f23247e38ca952c80311d23c8c792923f828248fa83ec5430b1641f472b4c938f6a0722640c3112345312e12590c898933204649823f18f5306e60d82f7192930366258c0d09f63122202c62108094a8e3a985890f5a1e02950c3a71a850cfe39e833ea53f44cc37b50a58b2615cc7d14137826e05827afd0a506c5124e24984910a2e3d7a94ec10722ce07942ad855f09364a6e29581d2a5331ef418040a38f66028a94bc17503c207620a4c14907b54a5620a83d886ff0dfc949c1b122a93f8e7f1831aa52315d42cf50a7a14e0d8a8b3c1e522cd3b2e1cd8ecaa02f14d480b4fab82223eaa836c17920d93b060b68ec0907712a441d40a387363b2c35f80a30eba1bec3478ea09eff3dfc3d3528f889a19c2946c71916a54a2e1a283ac886f0ff421b4e519c463942944c747068a3852943c29f23720a62942c8ab0b3d4a0e3ac8382a5030f441e68484a4ff1d1c3b84e738eb239ca27bc4f709ea0b9290cd2190e39031e14580c6a4fb15d42b88ba49d971ecc7654fa59f4a23fa8c6c28323191806300847c812f0d6c04b518b898e462a93dc63b0c6a17727f2c4f31fc93f8e7f18316a3a7474c45552799022432293bc69309a211f293ac44b093935e634e878490cf1fdc4334097812e35e2939c641086d3f9e2258fe687cf0f9c284515b82e2456a938c8631181398e1d0903a897f112c25f8e62a4df19046ce526d82421bfa935c4011d013a5e2c78e969db303e476c521d86b64872934c6130c890d0616783409ebb37547ae80249db33b640924e218ea61eac7105267828e13fa922c0c92489499634e80e12379498e007802102c146660649198a4c30acc13a525f828e3d1a440c895115d1546259884d0d5a11141fb88811d32154444a525d9caa143c2a08daaa4b717f46e15259989a08cc62852579c2e495692183aca4a70abc092525181c20492927c4b70b413abe4558eaea49b0ab437c524b90a6207a79ec5091e7a39527c4c3f71d5e22ac0c58f88a4933ec442d40b781f602dc092517b82a645ea46ac14111a9491e14182b687cb15240ad83e49d573aac72a5245824a04b407884a3091d490e42b88051da549063958dea9d2b3a242908e94a47f1c446f5523d842a0a6291dc23d21e548e61b18c5aa46f0ea462a5235840207fc1be4ebb8e563aea79ac58d1e693e560848f9490e721cc45852338d2e0a8220ec3f7094a1072918c2bd245f019c117522d8bfa17ec727522b808a058a914c20d20e9360e2608d82a44f45f414c52259fde401a911c1411f2522262bd8888a443083414182710dde0a6a90fc02d041145ee0db917aa43b023c0ac81a0a437135c35452198b7a237290bc2cf06e1485626c8480a427136409451eb8b0e13542d6476ba0ca039a2d2c46723d61daa1f2c3e51a9e419484480508993169435e84c90ab6157424c85290f413e6e2528f9aa4230384240520f8fa24392906c4dd0d51482e2a385aca0e3008483852098aea1672903c8531029481622e87709be314246f88e549b6b15fc6da4eb59d6a0712901c6c10ded480626f86fe97a3315c5e88249189947fe141829ca3fb14b475b43b385820eca8fdc28320ed47e66c4856ca3ef0a448d451f58bfa0faa8f9c7290e4a17728f8c7d10fd13bd614d82990ce63bd26c4c75f1b120e0c337c66f08a93f763d883a11fb937ae29f8dea9bcf0f3c6f351ef8fce1f728f6c7b10145404e36086f88b4b1ec435e84c9202616942d541038996040a74ec7b11d3947ae1e98711228d22260a48888a3d317cc3214f29888a01fa41bc8a900ae205a40cc819106e0b5a784c7530f563ca478451e78e521c9471b51e58e4e39528f1c665057147862638d64907f100c03647ff8ffe20fa2ecc5c70bb21cc27d9c5bf1f65477e6478cdf05e630a28eec5c50bae1cc28edc621045d46de2df91b6a3b317342eb874322fd409e0fe9026a3af) (ReplayFast.packedGroup 6 0x4cee78b81472676201a7fec77105aa02a432a85e70e3f1c7c7fe88dc87670d541d94e678eb2399a444c53711113f960a38e469ccf06d47f24c958b0a44fa60fc5431ccd0bce60c8c1f05de0bcc64a52b784d64ada9afc5630a5d037e06f808d0259314662b823f18a12f4e2af8bd2a6bb16347274853824203aa343c6910d0d16ae2c485aa9053214c4144d1f85f6347a9adcd1d08ca300295dc2a9077d3f561338c809d63195485644498aea4aec7ea43f987ee0fe42244e0f8a6a383c80b4d3d861e34f414c47d39c9a4a422bcc15d1d6110762c984a507ee13bc2bc83d50fa6224c28d887910da220c20e53598692051460753578d2e1bea97ec53311e93b161cc85c983c6041498d90a120323b142b281b30a4614b497385c90c3a0a3c15e4ec583c6041498d90a1056e0afc0d98ec4a43307fc0fe810507320ada1a3c34715cd124e25786ad0925211e1c8873d108e3c0a743cb11112f26c45308eef10ce07949aa8e870a8e14fc29884c315da2c3c5828b0713fe164c1fb816d10762bfc18087ad2432225a743c4c31d123a1c73b8aef15da0e2c97e535583ca4c6a97ecb13161e2c146768afea4ff0d344ff52198e7a2c4a6b5cd6b10f547f63db8e7e846b08d46684f7f9efe3bb42f69218908f211c7175183874606d48fe8e789c4f0d3471344c98f621322717c16d05a238ba7b7c6731edd399e0ae850c95ef1384040488f82ea077473344c395ee130c44789b0a08719e48c15039895219e43a3927f0d5a38144744e5ba0724112447c4cf09ba223a63bc1751ded130e2618af698e349fc97e88e88987130c32689b08987410c2c484c31621168e0228e5b02c5130e36584cf0b121a942618c770cf22bfa261c9b1099e2bfc2d186cb099e1624352855b0cf231c425484c31609410e9aa8aef161e410c76b87b113fe2c4c97c8b10a6ab2bdc4d893539ed6157c8504d6b8a46406220ec41d00de35aa6e0d089205510166e08404a6a30d34772503f886613b227fc57b09fd0c36384830c9aa321046a84dd18eaa374481f534f869a4a560b68e439e2e390c7484f91805e4a52359c1e91f2119c63598670a69b32cc1258ca689ff14d427f534b86220d929a4c39d1d9639042b58f72a68f150c0ba904f230a47647cb530d8e56163441a850f24ba3ef4986831e843b427410e877ea0b307bc82c4e0f9c12061a672c1eb25d92bee1c58ce495eb16343a98e0e95e32bc42558afa95e32bd42538af09cdf39bc72346a18be61b8c3504f3388e63cca9a2c8c30c614b762fb8f7a850302b424592dd0501435e3ed807480f705fc015807a833f067c8ed4d958c1218bc86b8d94a687228c3584de58072379298bc0610326026286cc2390c12016486c48658c12016498b467b90ca19ea891c13122454d063049316a67f010c7de533d875a216499dc7fd1c8d4ce67cb8d7aa66f4874012533586a64012999c5f107b63efe7df81f2910f221c80b4ea9809e3aa2428c7b910a149160f881751eb135ae1fb8445248a35aa249c4931fb13f3639e8fcc9ddb051c776533183c64c6a8e9d1d31c311fc63e787f101e5221e443932f83163e6a996c583035e226c952532b820a41848328d4f0249499e0f183bc9eff15f493347d98fb23dfa994c7230eb235041c053278026039a0e0c57d028e0702992c39903a94c8e2c6856ca643200c4028e23115a1e363c685130b39455e0ba81dd22ad4c7e0ba839f1eb1069e0f6854706b2057497981a0811f023c0d352cd82ea077471692cd1d4d4c7604881a6a63704148b5444b889612ec1fd847f022210e205ec175017949a62fc9268a39b180c8e652958bc64a5298cc1b50ebe0e8c1c152d98c16196496c48b99b72369c6ca85b911714c5e11390d70c594c562f9869ea6270e9408787a90ace15ac250852b03b54c4614c8aeea51b0d540a380731ec503be6cc866501de0a3a713ce271c31487e29d8e19115e1ff47f44d49a51a2d62694c20103fe0e1a20dc4670d9a106a691cb7f16da1c645924d1f8bde487a44bc4ef1e2e202c44b46d98db2352468f86cd1a411b666918d290db234b2987c1b303a54c3600682e89e4f3c9c6144cf999f20bdc6144c89a61a0bc417d8c88a61b323c17a8cde9e4f3c9c67c50038d1a400a76dc57d1db53c660ee8f18a61717ac8644c4383ce310a702c18b1c46381428bc5170f154c261c98936a60f12d42cf53058f7a410a706ce0d20894c0e1cc83c2a0171ef48054d6d9ada4242980c1451fe145c63a8839105a245c478152ff8e9606aa97bc1b525ed0ebe92483ae9f63144c7d852fd9c46387a97dcf2502820b3c388831ca5f31d1c7b352f7873e35a205ec1e10a8e02f494b52f586a6051492bc73d071e495a969c7511ecd02f605e81d4853b09e414e4fd38aea14ec92492d28927124c4554f439ca23d0a7b3c34d1c29380e7018f028c033f4c3d444d589aa1a4c3db85890f061dfc7b385670c011a3e34785dca5e716146a791c0a5e3129c84890a5115539e673c81d4a46f317c91b8c5aa3670b1441787d121d127361c9828e934746cc2878e5508f215047bd42fd982231a417e8c5a930326044d18073139943be32a90eea5df117c20883d8a5db151c2d952eb8c9617d409d83070e12191430985410e69314e29192e686db317c1b68c52a5d31a5c24052e791be08bc034852e85ff)))) (q (q (q (ReplayFast.packedGroup 6 0x143423f871112ee3adc78e897a830313ec61941699262248c4b2816912c207bc0c089752282258c41d896b2286324c4bb884d12f506060f787bd09c24c140e48963094a11220b4c9650b02248c1e683cf02d225d42708eeb12d614dc0a385cd094a258c2a28c19087224f4037835503021fec4028633037e118477645cd92463bac4b581470022008c0b184e103ca304a224c923079a0044011896b02c6051c61e4169924625942e985c50d9612a48a08963107625ac8a189770d3e410a04dc1b5188500664b38169089222d44ba914f12f600644b984af126215dc7d2401992ce22d44ba81690892453c4bd86ad0ba6173436490af0f7621ec0f3854523ae258c0e4896b079a004400c8c6f18e60f5420a8965179e0c0404d48b582d211243dc930303c62442224c16912ce24c44be8975089225cc45a89031c962442481c9230f7a24c41e68011004616142c3896b02c625940a38c4107aa079c9828962916b05a43de929d0a8e157c481444992ee160c0d7874b079a30d449188b5089244fc4b2859f115622b48528511177511264bb8c35124622d44b5844912a20d644bb874b0b0625ac7ec88ad1c261dc433988051156212422489511cc2252a61ac1af1a7638644b588ad100a396a45ac4ab122222d44b1497d92ee24c42c181af12ce25f461a8c95227e25cc4b29045198a23c42888e4d211930d64be893112ee259c4918d3b186a25ca69dc1af0e960f3429d8e19115a2eec4b2858b1a7530d61e68d7692fb24c40b489670022008c4b58e1112e625f44918163028e1b2c0b489670ba6173461c87b512f61b243568c3492fb259c4bb8931035e160c4b584ef198a25940b48e1112e6161c2a3929d0f6a25f2708c977035e160c4b5874b0a6612bc708859b12a222ac4568849100a384c72d87711246252c33983591cc306bc3a585d71e46401c0a080c922ba3f8a72dc5771d8534ee70c8d3b115935de89a91470f3b0504388879c9a77160c1e683d1100a384c0e28f6f0ee12ef61e683d10b16452a5ddce13100a15dc0d7874b200e4bc43b88465177511fe2c683cd0022008c23f8508924f1ecc9a4490392fa23f61ce8f70918f1ef4868487184d2473a2dec38b1c51114e0ee81750b790f1e0ee81751aed05a60b4896112ce0f1c4b5845312e615c4498887112ea12bc2cf88ad116e201442e892690e30f1c4b58911116a248c41ecfef1e2d114e0b48453124620f445a8910907b4504488445382d2259c4b083c712d614dc99d8930878f0f341e38973226a451c0a0871108a625dc498879d8b063c8c389c80b11e638ca229d1430b0a3b7c48843c78a820f1c2298977227e25942539291115a244470988b5208a25d2229c3cd126215dc2e985d70b9a17142c6850b0a12393c6a581410e223914403883d118d0f1e4918541079a004401183c70282114c2c6847fa272393a229c53b12ee15d49048f1112610f1e2a083cd0a121434498856f0b1a1c4470c919712ed05a64b383cd02d21e741e3847f0b1a25d44b98963095e14e44388923249e22b440289310aee114c722871312a121c629c83cd0a8624c4284857702823c44927471382823cfa33ad08d1f1a3e6a23fc96102d21e7423f83c68b7b0e94730447f92ce0f341e8897312ea258c4b584af0ae23f6445588ad1c4620143c7897b126206bc78b81c5124603242de8175074a106c4b2847f09d6189e0ee8e60883712bc7ec88af10e222b443c85710a720fdc22283d508363e222dec96312ce0f342c784e31a2e25921e3c79d02d2475c4b383c70f922ef44ba89731206258c93e897712d612bc47e874b089222b44a888051c2638cc3b887170e2619d44a58d3b0c52189c36d893d0b7a08344068205190934ee1e68d3b09f63c8c4984bbd92ea259c1e683d112e6258c4bb84af11fa1d2c2ba88ad1c2641143b889650ce6252c2c5928108fa0384275479d82d225844b38bbd12ea1e7472d5143879a004401191429cb70f3400880231262248c72d834d02da390c4b59143a26a451c89cc72b02c1396e498892312ee0d340b68e8b1c86215c91f896a8f3b306c64a893112ee25ac0d7857d071613bc66289650b0e151c0f0817522fe43443ce8c5e998b1d2c2c984451cb52ef64b0897b0ea24d9c7b3892292fb05d48ec416992ce05a44b18931122244e44be84e1079a25948a186ef03ca3184632840f18c525f6488936322721edc4be84e10b261114252936b02fa25dc6628bbd26594dae89c87b709c20f344918c951a2e25aa9b1c7b12273138489c8965235f0794180513991ee3394662c5812272248c4b583d509f905a64b1896112ce25cc29c81690ae646bc45688b7100a217449889279c8a050448885d30bae17342e2838b1d164a2c1a5834d1a9624f449181dd22dd05a64b38973122212ac29c836b079a174c00f896502d21364974828f198a249a686c3a51a19331666285a1115a2014709936316214da61d2810505794ba626c80e125d144fe2c5913ea6cf05d42a391d8a4e7079490d4eeb89c207943544c1b8f5a3baa60cc3cd079e151426d927285e70bcc60c82f105ea306a954c8ab235d322664492a89f4b3e94781536587323dc29b1c74b0b06401c7918771006202a40678dad220125f63a8874b12f91e3e1c6878ea6c3129c85288ab25213ede0b68fb71e051e3e3a886ad0f1d) (ReplayFast.packedGroup 6 0x236e46d818f0fe21d4c3af875b0e8a157450983451c5d2d463998d130f3234d2533cf231ff64bfa509c343032e0eb40fc885510ae2d4c5498849100a384c0d783710b063b4479249ed86c638ba46dc18f1a1e317a2d3ca91173e2d449808a3485a714fc6f841f98a8637c20c7c3890ebe1d6c1718afb031d067693192c8831f07e42d3819d068a1d7c3ad82e30ea60e9c2b1855d1be20b4c72783cd031e41c41b1907911b6322409a86050c42397a0c7c55d1c9e0f341a28389031e236c0fe80bc831f15ac0cb818f03a90b4e2ae87530eb6169c0ce8df103f21d7c171856b1bf23ecc39891890bea0e24169876f82ea07840ea42d389f20d141c483a706c6236c6798c8f05a600540068f2b045e07941188f83080e3622169c161001200fc13b822e83f3169c0ce875f0eb60b8c1c48753074e15ac2ae876f03b635640ba90791be20d8c1a28cdf03f2050428282d3079233ca3b7c345033a169c3b7875f0eb60b8c1c48753074e15ac2ae81cb13da089446d8df1032e39e24f6c345033a169c3b781cb07121d4c1d3875b0ad615744f6879522fe072c6f88e79032e05540ad8caf03fa3e5a4f6c1cb0ea60e9c3ad856b0aba37c471d8e788edf0e242b581d502ea1dba46dccdf066632ba3b7c3a72471169e1a2875f0eb60b8c1c48753074e15ac2d381d502ea05941b1873319f2337a2d3c7f10ebe1d142d3876f11b62d523b7c75f16a5169e1a2875f074e07840b285a714ce284c0a283631851169e0b287f10ea61d7c38c8e0b13da052c3998c36833b0d143af875b05c60e241d3856b0a461dbc0ea85a70666337c0ce90a68b4f148c2b5838903aa076c3af83a70fe21dbc29087452072169c8218a6911b6299a821c5311e362d4a81cc7a71fdf0acc65f476f8a460e242a1853f1cf1199e2c187450aba201470981c30cce1dba770c3631fa938be678879919f5300e2ff90628fe30e943f84bfd9fd2144c71747f18ebe1d6c1718afb0ebe1d4c5ac42d3868a300c66f8c2905a605840138045007e2ff45f380a700aa1fc2687c79918d532de424885497db32dc66b8233047e08f464c8d0f17da01047704fe3835e33127eac2d119bd3f2e1cf8f989f631d441c683ad1c2e3ec442d4fbb82ca3eea397c3210eee1cba7e4c2a504e136ee6dd82c69f5b1b4432884650cfd1f2e11f90de8b7701640fa8db90f9616ec8734f9b847e47c486f4f8984e208d45524f6f905e18b6461862c9e8316e413f4f3f869a01d2796c04104ce4aaa793c869119e231485a862e9e3b49c43174f1780f23c3e3f08f0e9ddb48ec11e8dce9dc309a495a40438086496a6e3c5e5047218243174a8f89f6371c65584b1151d3b0e36b82c689eb1bac45044f389ea13cc2f98fca9d7b015403c4e63a16a18b228ec51d0ad9398630590e924961ac2708c81d0fe603d26f6cdab239a393a60ecf27216e307417d8c3686f72a8438c8a9286f30dec1bc41398272058a6f2c40f111935760da8fc898a714b46294c7b8ebe398a517c3a31ab905260f1908e814731ec0514037806e0522446c03b145d134e299888c81bf134c06f46718eba19c26e5c7b920ad362601d93329b0f14dc7764d778a7e4bca6a9c5e925dd2f8e2f88be29a770a4c6e54d1f849a347a17bc2f722451a8632f86a0996709b49704cab8bda3792653d1450031320e083916698fb01047ea4941852e2502337c0c50cdd31ee75e801898f344dc00c45518b2a1542639c55b1b1131be136912094ef165c53b4c4981c248ca621c58f24ed310629c924e97d302548394be380760f725f0c175011241825efc03d1f592f761348c80945f17c46c381f287cf01241f9847920ce3ef212cc5eb1a7d093e2c583e6848708c432242418482090c12c825504a62f7a121c24117ba329c12b8cb284830904121823d047e2fa2121c24117c2091466842418476090c1208be2846b093c11a8c490476090c641424f945e4d34123824f195528be63d8c7904aa31f211ac233047208d2508c9ef142241745174c3d8bd6433233dc5e90cf60f721f0c48309d60f842424c359a7e16d48734c198b863cb2609cd530a5a39625e7c6c726251f661d286c7021e1f6498987950c012ef63638175074a043c98981db177714a47a0497d8ea61eac3d2497781c21a5c26c92e90df20fc4093497583ca135c8b448e582ce00940bb88e492cf0d6c98e450989be192218ace4f062a14224b2d1dd02c2143a446c1471119189e0ba8626910f148c73c46b38b1a399a234c2e5259106ee1ae86b280ff3e6c43f88790b0211142c983d5110e01fc0dd846892c707bc825495187a213cc2c4913a927b15fc81c49038282141a45ac5391f36062c954487ba48a45aa426c6291dc11736070918c86ab0d3474f41698a7639ba00cc019079a0f442798957122205a48ac89771262160c42681e503ba25cc4918e19115a2014709835509b217342ab87710ce6485423e80c90b1606fc0a3896a86ab244442681e512e600644ab81e303ba259c4ba84af06a9213600c8957263624422e9c52308fd17362bb8e5b038a25ac0648bbc82d3244400c8957111e05a2224c7bd09c24bb20b4c9110032255c98d891103c625944b3801912ae24440b48973094e0d560da8961124625cc4988ded115e1ff44568e130a760f34082839f03b605b41a68e470a4614b47c0814112d6)) (q (ReplayFast.packedGroup 6 0x13344714e2b8c6e3c4a706cb33165e2ce445a8b289c17049c15686fa9bf3006c00680ec9be313c49914dc1a4b2315a6aec0bf055a46fc6ae828e9af3133424d4167801e00840b34d73802a00240b34d6d9f2e11026aec6fb0dee137c8bc4d4b821e0062691c7bb06011f5e2c68e7d1b824d72287c58d0a1d1c863eb872099f3184c3244cdf832a00fc0b04cb78b7e3c5209bc76f026e40f2657c5f90c89328e36287411cb132262c78d789467269c25a89a093db1d647ae48f39c1a3c0a477c38b1c5632dc94548e190964bfa465ced30ee120de1c7901e90470d0c8e3480b83de486a3ffc5771e2235123cac38b16ad0bc617682f119450c660b2813906311cde1a584828183149406047318b1a4792047c35b011d1c4e8a38d8f1bd51b660a58edb1ae6405a366c3a31ab90c2e18591a28d131b3487e46678bd200d41ec45a78d9a3d6a241c9f9069a2af21f0c5e504a234fa1bdc7df25590dd612282f286db163c24142f3805220da169c4111119088600c90470d91086602b88a9082e00ac40b4207a1de208c16341cb8aee4b040df418f8e5a3952025c04b0ad61f6209fd0250a6614dc51e404b8032199c02589ed0e8a0dec67c85830ce61dc447888091c9a1d4c3ad908107c20bcc1698207073623843ff81af0eba1d7c2ae82e3027e063c66f83bb191217fc69d8ea90bba0ae411591b8831f05947dc902511964824519413f8ebe1d6c171875321020bcc169820707361ffc2ae85cf0f4e17fc2fe8521184a393c0b2404b8cce15ac103801905e60b4c1cd87ff06f627b467c818f0eb61d7c171804b0b9e1e9c290852d03aa04fc3898ff4827f06bc2c1855d028205940e1880b11e638cc3888e4f0c0a4082025c56b040e0064169839b0ffe157402581d51e56075c2918f97027e0ef4853908920ca0a8209fc56b040e0e6c02581d70f2a1d7c3ad82e319f240dc1b6404b8ebe1d6c333856b040e42841f082f305a60e6c47087ff06f627b467c818f0eba1d4c1dd8ff505c600642b3855d027e148c0bd81cb057a0afc1428615043246241078db70522012c754910b090a3ee427486d90b4d086664482a120ca1cca09fc2e30ad61d140ed8219027e0844644829b0bea3f2209fc019035e160c2ee87310456322415c820f04f23e641ba813e84330b8c00c855d04321cc4644822100963aa47dc89de843315ac0ed810d035e160c3a285bf045e0ae413c821906eb05040e1880310920b441ba4219827e3e6410c868923bd1c4e3af875b05c6081c1cd82d30b9e0bcc3a9856b0aba37c409f87331f3208646124667840e199c3cb82ad19f20e6c3ad875f05c6348a333c56b040e0e6c6ac81db0a461d6c3cb87ff040e0dec4f68cf9035e160c3a9855d0cce37c483c81410e221c4a333c39b195d0f868b1820685e71ffc50489ed06f633e410387ff05e642541f045cf8eb61d7471b905287c328248b18ff116710bce10382f322c62ce2179c7ff141215743a987ff11de0b4c470820706f627b467c8d6d0e8a160c70c88ad1c261dc433981af100a07140648f230282199c291853b0f321d6c3af856b05c604fc2cb839b0ad6159c2ae87d921423e641f08b2e85a71d6c3ae85c70b9e352c3ff837b13da33e41699301123d0b4e3ff926305e61d6c3a9855d05a625c2179c1fb0b8e08043ad87530e6e429c1794d6d91c22cea6a6c1af0b063ad47924c59814226045f9436d86da3162691cd15217233aa470c207073a1ecc3ff88e1195f429c1df496583fa07fc15c48e1840e1ecc72085210ad61f6400c87ff0ea62382477c02300220f344b2429d81920a72470c55d20e232ba445c03b1e75201e51e8a29146222d451647ff8ffe081a3ccc4b51ada4112333c66711dd1dbe0058f5688b346248e2420786f627b467c818f1a9a081c3cc875b0ea615ac3b781af0b061d142ae88e103f2150c0a08667038622b4401880b11e61dc4792871116ea164490492910a2214e444d8b6308b2394c5b3420786f627b467c818f1bf2348c6fc8d4d06f627b467c81af031e1ec45108b791196201c405888b11e6081c792904516da1c445b38e5316c614f47604df9831e2c92691cb7526022882470cd23164a2db4470853316e935363af875b031e353467c47138e26070a6a6c2e31c722c92687c4e1138d32be3d9875d0aba0e6c35f8caf20a533e60c7875f168e1d7c58c837b19f21d7c8b18b5499f31d7c3ff921f142d1ffe2b588fc86f715ac3ff88fd06f627ca679c3491fa90dee1bd87ff22c62a6a670c7b320991ffe0c78a7286f7063c5398a6506921d7c535837b0a761d6c3a9856b0aba05b41ce8cf30e2233840ea85231be205043ff8d4c99e705f466f8ce183c6266266fc56b0aba0754795852320f10dee0be875b0ea61d7c39982e3214e2994643837b06923382657d22d16921bda4f6c753154215ac4f688fd195d2d262fb85f51c9d27b666f89ed031e33cc3a9875f16921d6c17183491dc133ce66f91630ea627b490f8bae99bf1d4c5224caf831e1d4c5bf4c8f823a0f0a61bc53b069a2e7e1c58cc693db1d4c59e418f8ad627b45cf87991e1607740c789b6973f1d7c0c783a51a2a0e2c58c4b51874a284e1c58d1493db1d7c0c783a706c6350c58c838b1c5d236e1778c388fe307845d0418f831e1fc43a988db09f21c645a848db831e0e9c46d89ed2542) (ReplayFast.packedGroup 6 0x3bec360825108a21bec83582e70bba1f0c02280dd0e46429c577927f23be2b9a1dac11d20920a8449f4377840207ec612434794c6280c58f8b23163a497c59042fb899a404a095c12b007a04a2128c39f04a10bd61a2834913ed0bc6083812701ba45f4836883e85c70eb442d8e4d150238a42cf8b2709622cb2128c6c120d109360ff81fd1c920e2415b42478d82041c266849d1d0215a494d4239955a2aa42588aaa83a31c143a140238046338c64682fb19dd04d60f4835d1f25007e958801d826a007400f86950f721dfc5e990290eb244f41c2858d13a504d600e801f205207ec34a829f01ba1ee43bf813502421e0408986fb0a0a07448d186b523e5074600e801f205207ec3dc8695053e04d43c0877f0c06044c2828f1310a2163406e926d17ba048437d81ef01c20e9c3658231041a190412f92b302ca09340e886ab0d8238320e8c8db19d504d600e801f20521ee434a877f0c0607ec14f80dd078a32040558bdd0eaa2c02011c2f1192e0bd4684401d8f7200740118135008e08e4801821f06ae0f14090811d03a108e68d6902b0efd074637f86fd20360d5c8988936826b1ee400e8023026a0742111c3e70875087602b860912410746552821d0446337411c8251195a07445f24223849609241198bf703a2330210ecca1190a095c11f8bd918fe074608e811f07860ac437e413d9b62437a09ac7b9003a04d4055875506ae05c40118f9f1cba4b246fc82e4826b0f1417183be804700743dc821d0046143c3aa813d2376088c1ab8171033a1dbc81087270a0211fc0e887751f5e091c37b81350c3a412413941d18f720874011801d0a1e1d5409e91bb044605c4810850108fe1c9c1ab876f033a16342788f9f0f061a0c4718f0d08aa04dc2b6808b04e618840f181d10785091e3ba8faf0dee186c30c935e84471ee400e821d003e04f4287875500460d945529003044608dc6e083b5022e0ada111caa503fa088c03190c1045e137c785422397a20ed471d82bd02361bf209ec3c5077e3e2417182b1154a1bf426f8f2f048e32845ec82571909008e111801f043a1ee400e8f9f0a1e1d543118023027a0efc1718d05068e2a92171c27104ee0ac487c413d876a3d7c96482e505c604f494140238f72087400e8f9f0446143c311819d0eaa1634341868d078a0f0c7af83652592240417282e306ee006c00680230eb23cf447184550a39188e3aa91612619143e1d38ff5078a02ac5528c4d18ea092c62b4223843a00743dc86f70dfe133400c850f0b1a44f4111450f874e3fd41e280ab0ead088e3bf858d0eaa1c9c3958783033a0b8c7d792c91ebe2be210ec3a71fea00743dc821d0a1e1bdc3018c51044601041e182b502490876287860318a2088c0208011043a07ec00e87b90d06078c1e2812d0156096c37387550fae177428f85210c45314610e87b9074e0d5c7704beb870a15a46bc8dd48a1f08743dc801d1f3e1dfc287804f1f7a39f426f8095201a0d5c93081268a1f1ee43bf850f23920c3c5f5450f8f72087428780ab17d70e9c770450587a235e210ec7b9043a400c10f804117d61412603cdd705952fae1d38ff524a60f0a282c7b9003a0e9c5528ff518a231d205fc25f078100763dc80bf003a078c88c83c5018a04b200ec7b9003a2a947f985048783185c917401d8782007c00e80bf0f723fe4055835704c609b43aa812d076a0674429ce3b05710f063dc83c0849b330c66a8c07196a0b3445c882a803b1ee41d3801d1dc1091e1268beb048e2f92126c24d1f8111f62db86b0803b02fc23e86e30d061a4c3dc83a7003a2a947fa85059b8244145e8401d89321ee47fc80ab0c6e1d5400e85dc89330f3c1e88499003111f605f87b90efe1bec3ab80ab06ae05c42c68755227a1e0c17185672592141423e8e5c8eaf0e9c5528ff507860ac46e040c584d2449a05fc7b90de21dfc266801909be078c1e280bf04d24d2a05fc7b9078a3fe405f80ab1da22a9430b8dc0817f1dfc7fc858d0e561e0c1b2819d1c55007e00f8ec11fe5007e05f8ec1018a1ee4752801f20060d5c3bf87251b96357475a86fb0dee137c429401f8f72415c752801f214d02fe0f180be803f163476087b91d523c441b28f15003e0ed415482ab017e3a5c092401f9e223aa43dc8ec103fe0f0c3ab91bf003e38e23abc7550b1a07fc3bf87830e4e1d5c3368eb5003e467437b86170bb93c5605c8de30cda1e0a788c7b91d2615ac8504ea98f7239ce1cc83be90a745e473988530026002c7544e398d1a1ee41b290a70eaa3c3471d8637045638e2785c6bb0c6a1bf2754c3c3078a04a409282ab09be027c74bc26d0ded214e42980b91ce7372c14740c58f7239cc26c86931b321bec8518e9681871d542ee40bf8f720f0c1e28ec10d261a0c7e789cd017e031409484df1e1602ac1ab858d1d521dd40614f0b939a3f3c1da8013001602fc04f81249dc33fd41e240c38016030c3b7851d1e790f060f183c09da302ac3244ec18f721a545e990a09d6b07fc71d4b019c761bda57cc6110c3a3e22579c6fb0c221bfa3c0c12124da184437d47558b1a1d54391878095e32bc45808af909622bca140c659050135e61e78d7900313aa63b7801b0016163483c850f0a823ef20cec201033a24fa71dc6c1003244ca71cc6fd02360afa00ec01d225138be2c98f2891c7))) (q (q (ReplayFast.packedGroup 6 0x2b3403989df170e04147c344598b2e460c5b844519c3222ac7118e1f16d9101613a90ff04e510062cb8b6f03a2460c5d443b587562d4a1d8c5970f7d0eae0da90a113bd037e0f180df20c10d461419318868f078c8c84137871e0d3429d813683a30d340e843158e9a08f440c90f283a30e3c29d83ad03a23d9a17ecb5305eb4bdc58342f18b2e04fc51b8a931c3222bc3fe8fe9166d06160c29318846f457418d4137826e0ec40e8c54b249106ee0f28e8d09c2157c2d985231ded03060da83a31c0e03046b141a7868a0e2c6638e8b0a2a144c6a88854831b0e9c8c14157873e317a09bce1d069a0eaa05bc1ef241a14fc2c2880b05e202dc12681ba816f07bc2c2853f016e353c8328135820a049205bc1ef241a202c8e081370b0a392c178864b026a324c8a886a9016e047c0c6809f00c601946c281d1238646dc18982a11f1102de0f7920d1016470409b91511926161472580b705e2055c18982e682af192c29f84f11f66470c9738237155d04de6f5813702ae14fc0f786a90996324c2c28e4b1016483438985bf0b821b242e385c31c9e01341788ca7039213c43a192e701f20aec15f866f06f20edc85f41378a7e161440581ef241a1c4c91685c30b82393c6f5804d1c9604d405b86a90996128c649915109e204dc3b29075034d0bc60f780b702e20b9e1cc83bc849b36ac18a41a795ba2b945748b1106a22b7a0c3c4050c421d0a09ac1ef0a7e07243548ca7241a454440581a705ea0bc205bc1ef241a454440582eb05ea329c35481c90a7e0bc42c28e4b016e29041a480b703de1614725920d1482202c8a882eb08020bd465381c90a7e04d41738187073241820c3d0891ee904d62c28e4b03de02dc405920d17121aa48a882eb08020bd41288ca7039214fc0dd8ad300e60b9c5f38cf5023e0a846c640b7876a07bc90691511016161472582eb08020d1c1288c9308a2061c05b835d05f902de0f786a90996324c2c28e4b241a454440582eb030e11642e585d10d9236ac8a387070a7e09441a38401172a19e422882f5194e13c46698349148e024405b8134830f07bc90685851016324c3548e4b22a20bac12883470802132c5ce8b950cf211445c6824d04ee01bc6bb80910282291c29e834902da061c66987f90d564cba126c1ef19260d741268a4688a32e5433c8b8d15b218a469344018b0a14fc7da8b490e250ed60f7920d22a2202c17582f5194e1aa40e4853f05e20d1c40581ef241a1aa426584a3076a28c4423931b169d0ed63a386ad06a22e0c516873d07ee14f41b4ce990a9e3dda1a8c6ad0e8e15fc33c84451c0a21dc47485a4868f07bc35484cb0b0a392c649880b22a248345c58bb717662e4c5cd8351148a14f439e834686bf14f4039884c86a307bc8a8880b0d52483417582f5194e072429f82f0868f05b42a842fd8d52132c2c2853f241a13c46d5908908b244d48a385d10e0e04da0ddd0891bda468c92e413583760d7409a817302b6239217ac5c70bb21c4a178cbe1076e4552128c53f236a48b4389424d849a0dac17588670032078c0be825124c60594385853f0b0a072467982e7876e4caa128c24d06d60bac0f1817d04a24acc6f590a705f9094612681e31c6109360f1931b16b5091e2a381e102ea068a11ccfbf17c50086010800f032e05820e6c1ff0402374a0cec2e505c213dc3868ca4802f133408385051dfa091c0f18017039a0d1c1268239033a41243608107099a049c17d85051fce1274835845101ba09442ee86a705ce1c243bb92c885cf0d8c60e42518b8617ec1728c24833b171c0ff85d506ee094408e8299033a1b943bb8fe70d4d094600784cd20a2049c3718fe70bb21a540764239899a041c2828017039a093411c8efd048e078c1b1424d83f6406c82481268473073408380170a0a133411c81fd2092049c13b86e320d60374573423984de253c82441cd802e091c77e82510d821334083834703c60d7c28288671fce41a47638e81039a237c178824d05ce0bd449a823913ea0d348358c9119fe30146588d01004e17946f442f586be307417a909f23bd093626681071d02147c24e85611d8e09321a3c16119be011409342f183f60bc48dc42fb8d7249aa178d09d00820bc2128cefd048e005c0f1810710ce094437786e51d02100c200835f045e0b9c55389f714922ae417a88bc85cf08d412080412371094612380170d82041c2669069093a3b1c74086fd039a158428f824d8be633e200bc2471dfa0bec126801703c6041c28284cd10ce049c17186c11fce12747638e810ab6147c2018401223a0da483c8165183a0d1c17381ff22fa09446cc42e785362b8455289fb14aa2b6c9468adc85c7011c95a401783c6047466f92b705421b040838017154a2bbc1a892b70a0a13344338fe720d212747638e8120d60e242ad851f080244746a78369183a0b8c5714017a56e005c007819d013e1ba48f0424d85f6091c0f18efd020e1414126811d19be412495b826d054208041da891515de0d4c8ef424d848e078c77e810710ce0b9c0fe81fb03fe09bc280829b068624544a68945124a093457742e7820e133409382fb0c7a1414173825f05e23f42173c2e70a03133496a42e785ce041c266824703c6219c360849d0df6156c2b3911a85cf041c266812705f618f431b824703c63bf4282886725aa) (ReplayFast.packedGroup 6 0x1b41d2867680db020c1d384f90f921d4c30082a101ba02e41d286150f5235647ac8d7b0a521cfc174922b209201b413183168c030e9c3e48083074a1d4c30081b50b791a360828685810618fa33bc7a70f4a14b496b463f874a0af2041c6c7010517d67218b5485bb15f416e45c39c0e13ce1d1852d1eb103be98c86828107020c0fe81ff074a041415b40838c22020c07785f30cbe0e941104387874606d41c3431d9d5a0c7216ec1bf1ffe051c50b40ef81060e9c27c8611074a1b0c08282211ab2170c7fc85f90bea460c85f82e904c60c7c15b81632456002c150828e8107006430883a70f921e7c3cb867723d21ddc3bc865f09e618fc8af870f020a020c106825f01de0ada041c65f0c7e0b7408280950c2213cc3cb879f01060a9c077829504de1a141428127060a31bc0124083856e098c04185bc8d0b05ec8b9468385362c2c576883d13fd19de3cb879f074e1f2400c86ab23ce19da2ded27f161616f45764677820a35641d384f90f0a157c2c78e7903ae148c0b5852b02f61a0c134820d04be3e3c10982b702c61dec68586770752454c57f4683803200fc190834304c60adc34180b922fa03b40908049212e201c0a38af118611a0e150804596163a7c4ff403f89f2058c01f8045024e0a84251927f16163e044ff42e385360b8c14f467b8d8e006471b40a38ce6028a33bcccf19ae0ca4654466f874a12fa31dc14b11a513fe79084fe83d30e2c0f44637a2fa1dca311c1071b0518860a385370afa391c30187fb0ce618cc24083d31b0d180e0a385370afa391c3fd88051c26232a1afc4ad06bd0d560b6835485eb0d3499e41e9a5fe4bec79141d185fa07440f487b11de6157474689de83d32e9c30182f5146e07a497c8ba48c37115c8184603946e07a49698b528aa31a5c37c41d183d2154451b8ba103a22e9a2a8c2fd1e0e00748c18a3703d22e8461b8b5285fb2e8c17e85510b2e00745b687f11daa2d4c3018ba7071a277c0ba90ab10ce04145c78b9703a633b42af8edf1709180e30d82fc8aa300745b682fd174215442bb84b50b3e22ac711861b174e3e9470f86028c37114c4ef4603960e2e9497b8b5287430e843d68d6323ce39aa2fbc09103d6151c0ba8105048e3e2c0e9812506b606c484d45d18ea61f222e3c3a310f50bf65d18a370ba207a42e382fd12d625a41a6838b1d16180c42a8859174e21043fe87530f5a0e945fe903b0bee2cda060c1b50eb20e7c69485891cce1eb40608c7b0d321df2301c38d075a2154711878f172e219c4ef45f78e524a8a2e8ca3703d2171c5d08c3705f9172639782a08b8f07a45d28ba3146e0d342248b5325f22e9c1a88b068893160c0d7874b07163a2c477885510ae21244028e1325fe0dcc8038f250ee20b5432a80a90cee1c7a0f4c01d16d906a60f4844882ef05dc0d445b38f72077c63545a591c223e200ec9df256200721d5c6910c761bfa004c009264d00764ef9331075600746b589de87570eac00e85b3003a079c98287bd0b4916ce0f387bd1d1a13842af85b30a464c921d5c01d174a0eac5a985c7171e23cc5d143aba2c62e9a00ec3ab0039153e37982a088bb050446b4083841a020c913401d96a611742a785c9003a2a522e4c54f174211742e485d1003b00744ef45d194723c145d445c988ba17222a7cba108ba04fc2e38b8f0a9e2a54548908d1156388c8a78f03152d153e5d0845d027e171c5c7854f146a28e484688ab1c46453c82d454f974211742a785c9a29e2e9222eca9316a62e842e389df146e078c3a581af0b222e3c2bf8e19115a201470990070ee211745dc88988b8f17242e885c71cf6148c73b89de8acf159c2b4901086d314f41fb86ad0e7a0da22e3c5c716a517460f385c88b9b04144ba45cb87324a5a2e3c5c70b9242ac4ef45c78b8e458c2e4c4570aa22e822e3cba708ae15445d081e7099e171c1a180ab146e2e14565816d1e0614f40398f548b8f115c2a88ba103ce0b9a2d2d1d518b115460508a92853b19cc14e451d850e4a3a25fcf2b1f2e0762050cb07097e02845c7851d13be114c050451d93be05d407081dd1c5a041409481d3024a13040d88019204e3a9a25fcb07171e02844ef869709b24ba407081dd053e04b409483f1249906e60258eca81bf175401240a3a2ba0c72050ca37014206e461b8b6c8143277c5c781b9014228dc70c88af0ffa14ec051839b01bd028e2a780a281bf40640f1810524ce05ac1a180ab031217240379250814728d451d85770ea2246c48c83910e7a308c51389df0732037a050c1b9171e1b2c2a886bf0f663b2c1cd87a70aba159c3ad85290e8212fc00c8a371c3222b440289650146173c28e84d909a233842fb91810bf212144c080a117b203245fd8bf517f2401c328803b0cf515460dc8a370a9f3c145d3431ba42e0c6a178c3bb18bd06e61788b5281f7136404040c781b2113c0dc80fb018d0bc628a82f08a03043c00c839f0a0248d47cb451d8d0a1a3a28ac88f13bd140634b84a181c6464a22cc4a1003111466d48c488803038c91e43b58fa623c2178c2fd05e228dc1da8b53171e14ec2cb8401152a29bc90488ab1c46387c8c18a96880305b429d85971c3222bc3fe840108a211641a681890a02460c58485cd13bd143e06c8ef08a0306d42cb839f1cf205e40bd852b0a46460c037896d12de)) (q (ReplayFast.packedGroup 6 0xf242f688411c4618cc19f908502660cea2dec283042a0a6a18fc39f108a080418f45a9820e455a18dc1af0ea20e3418d8e448267183c099431b82820c6a1c1c9b9092626ca16bc1c31f2e06b40e941338e0614dc2ca857d09de3dfc38e874f11ba1e4c400865705ae04cc44f40e38b2a13bc0b685370e7a0e843fc8893071e0d34420833f0c1e4d4419d87030ff618cc711857d080a0e0c70e40db81b6038c30a8f988a5306d41cf8d6689fb043c98f44f39c063b72248c34b1c29121671788f88907135c908445d8fe603ca210ccf707523442202c14b06390e8629b8fe487071d3c7bf431f850606d4082888f073e03046ac82b707060af40bd86370c3a35f218ec34524ad058e0a3853705e903060da839f1cf1003e007831d183603041d08163063a003c27c873303c20e946348c5f0716352218ec31f0742052c18e857d13c2351445688051db639140d689bf074635a44d843af8c8248021d0c163001e0c8622989b6863b0c7418fc453001d0c760b189b713c218ec4f342e98f6239fa145c6290841058e0b1800f03c2114c76a83a5046a317a13ad231233d058e0078453074a15f413a85330b3a22b440288b710ba0a2c1a8857d09f226fc0b18fff1c8a3a2c0648141068609dc0df820d0b910a2e0078453136109de1a589a884eb114c4f0424187162d520b1c9e102c608d61c589be837f34541d48cfa82c714cc1d740c1801e3c64047c3511361022e0ac808e801f022c0608a0902960e9c1b192a109f2059400781bf02c629120dfc4f90ece1c648ca41638f5a30b2060c08b09f2059495083a706c6051c607800f03ca058c0b68ee51c861c444df80c113cd058e0a384f90ece1ccc6c88c2a8117022c0b1800f0f621afc1d28677020a260a0b1c08b02c6285c520891f1246003c1d281bf148a1d4c3d687a523ce4a8a0dfc1af0afa13bc4c188670b9a28c46628a2c82c7022c1a889fe810703c435580828117003c0b1808b0f620e948f68ef30a42157473f8e9d030b051c29b816d069a391c72187fb169a2d2c319901682c70e94045800f02c607a474a81e502da0d3472189be82c70e94045800f028e14dc0b6834d0c060bd472187950cf226fc2e68b4c8117003c04583a30ebe06d469489510741022e007935513ce06140079355028e14dc0b6834d1c8e180c02287fb100a06fc23289d70c06051c29b8e470ff620140df834d019215f40e185550ff2062c772871122be05b402283d30ce606d43ec801919460e8c3af8d290b0e188424284a30b52113460990090bba1aac078877309222c12007c08b001e058c51e8a090c763c1c52241e9869a07a210dc5fd087507a694a8b588117058c27c813f0afa28f42ce88b710ba22b470988051156212400783a71e0e460c5228a171d160d0c39b808b03d1058e00783a701de3c1c8c140ef82da0d3474f85f4807f052c607400f807e03bc10d8343074a0e9c00781f1246d003e1d3803f01de086c39b8d43001e022e10685bc801f04141d3803f01de086c39b83a51ab2350c1a1800f09f209dc045816322d9086e27c813f252a2e7c51e40458afa3a447048d86807f003c1d3804525420d8c0da83a30ebe34a473c87d902d614b400c8e59007e4c6414582a70c2a010413a8241043500fe0da83a31cf205ac2968e5902f205ec3af803f221e08d410dc9f91d3e2b42022c00f074e06d41d1875f1a52328c8c18e790fb24c640b5852d02f605e400c86cd05160a3472c8a2f1eba47cc16d82a70b8e19ec10d804506ce41242024045846a0c8413889f915a2120c22e400f801e011495080ef252a28f4109c1a7141101161d2800f074e06d48c192f71cf205ac9508044807f06d41d28d290d8e00641c182ad054e0a2c2e3904904dd003e1d3803f03e2003c1d2821318260ba2109c3a7007e07c400783a504260ba61d383670e6e03bc1c58c5c842745ac0ebc2ad2631003e1d3803f03e2003c0fd821303ab0e940368f2b003235b2007c3a7007e07c4036800e81df285c1aa8b5480db0e945e7810f0a5a0762007c3a5074e00fc0f8800f182613e42e88f2b0a5a1cfc0ea82e90ad61e943e4806d0be61ddc91b831f04c6058c8f1909880db003c01f8019074e07c42e8852d03aa15ac3d287c90abe1d0460989650d061e148f982870b79003e363800e804f1044630400f874e00fc0f883a500da042c3618611055a4c6400c823105d603bc2f991e9080e075c2de869d246e0a6484580e71a7a003c01391e7181a080c409886918c230446558c6883af0e9c3e4890d044103be03682ad01dd01b600c8611074e00fc0f884f9027e15f41d2916b03ae07642af856b0366148c295852d0f461f2403691e9246e098c15b91bf0d3a13a484b83d3137e13f44c1406d8d061e140ff91e6807f0e9c036803f0bf2206c32287410d1d00fe082806d074e13e401f808306ce0e9418b85d10c2e442c30f8df50639020e2798e58807f18440368df51d4630641d38367217e0e946ac8f59064205ac01f406d81061a1430081070a521a143008083020e478403691e90e822f3a036c6850c02020c08391e123ae01b431f468589f204fc4b8891f028e39bc6a24601820a020c30085f300320e9c34286651d421a3e1d285d18f4e17443d44601820a1802346c3a31ac518063468019010601b4294c25f062f0e9415f406d8106) (ReplayFast.packedGroup 6 0x2d6a1a0c3a7064e0404060816b0682291c4918a45063e49fc736434186d60e9c1a0897b063e2c4a193c3270ea6003c17e872b074a04042bb83a7076630dc1c5891f124629044ff8ebb1912335c339868b0d3628b41608ea1096a27e42e88bcf0b3e08343558a31115a326445a844510f2362423343b3801e0bf4193872b0b1a0e941bf8101074e2d5c50b853b02ce38640a088b7106a395442e8b4b0a420ecc2e88bcf15662bb43558b4f24ca19d45a64327874a041400782fd06fe04041d387c90cee284c36186c50d8e0e942bb800f05fa0e9c4aa8a170442059c70c872d028222b440283270f4615742b588871ca90c9e290852d064e39e21bfc3a7040b0e8c0da875f1a5203048c185d3018d04061bf8b55147a0d34102840502022ce2202c14505b908161c58bb10e7a1d4470b4101801e0bf451e837f16aa0404395838b17560e9466b82eb0ece0b045688b0b041a344c64c85ef0e420812080cbab02022eba1bfca3d12e225cc00782fd074e031c1b0c00f05fa0e9c3e38bb125f24bd45d791611671031e060817902f6148c8c1858d018e41e484f86cc818f16340da87d909e21cac06391f886ab26d44f2905d13790d2e1c784f284eb0a0c13a41e98aee07a217ac74b035e15dc2c882f486830d34802813685bb0e2c47792432515056e0aa815b1f2d06562c082dd032a276216ec4a705ba22420cac581096a167c45588ad0316201443c8e13112206544ee433b871e33b218aca1520ba281a0a1c38d0aee1d449908e44826f386445787fd1156388c420853b0e7a0e3c1a6816d026e059c19f8e1d23a60cec0c4814306290c9e2af81ad1d5503f60a0838f069a0c9a00bc0fd002d0c9e92a8326818f395c0638ebe864f385c1d685190a263b3a180c1dd18ed037e0ba81dd1c5a06d43ac85a901fe15b406f845485eb3a2c663885710ba14444028e130ab2481480342dd9f1a167a123c23d197d07a625a859f115a201443c8e13032b1db43888679032a1dc20e9c49b003106566da8ed307a62f5a0c2cdfb0f3a394a0b4c1fd03fe0ada0b3c1691c31058e1c582f48203003c1a6844881df138467240e38a8e07a2048c8f3137d011697484cf08a100fe98d8982801f0404071800f080a26da007c0e3001e024427c83a7194e05d40f5854702c6059c6a3400f81c602440078eef09f20594048873326aa074c5048fb91489003e07184f902ca02441d3800f0ece162407781e5008a350c1b1803e801f02449aa800e81c702440718547020215f40c28247121a24444df817503c21d447818e1511f20d0c13b88051f16069490e8194848f02442a381eb03d2024465381eb2156151c08084f90bee219c3138c770712157c76f82470ea22d5c5a68b4f19da2d2a123ce1506860d2c49d837e83d3138477c85ac830b024476a80e381c60614080809109c203bc0e98a17020a079409480c91e0637fc16e41d38122040477792f903d106160c280e39306243c48580e302010616175809101de003c3b38589008b04042ca809109de219c7b58045142e28c439e8a29071e3c0c0d787511c2e14d41fb88f911fe21d4425832706e101160228100801f003c1d387c1012215f427781e510ce4b441808185142e29145208a311fc628b2071d2f901c5058e2a381750bee04141b0929303a5040600789e9048e04040a58091001e15f4277886721562e745ca80ef16b606bc72286d910062e340b18edf0e9616245db4247801e27a4080800f148e0d4c17584f902ca052c04883a703ca0d8c6074101801e04044f441638b263e8a080c00f02022d6c0d78b3f12f225ec048857d09de07944338b9d0b264d3c523854721560dfc5ca8343088a3a2c42a8857113620143a58ed3176e05042c48247259a16b2080c00f13d203be9aa8091820210140b181011a8a22ac711809101de3c0c58c416382c6040219cd2cb002d03be077834101220ce497b840515cd0ce62998091071e101419c8b3c868303bc0b1c091080a2ce2077c00f1762024459f863b06aa2eda048c0ef0122058c0808d451156388c0abcf03137d03be04881630202351445688051156388c0c58533071e0ce470e8e290aa63b4c1a5814101de05d427e931f01e2055c112d2f71361055e56b8b9b012e42a45c540ef874e07c40ab409182c604046a288ab1c4608940778f031a8a22b440288ab1c4615f44aa8957142e0e3c70e81dd1c52155c1a58091156508960b181011a8a22ac7118841074e1cf41c78e1d0f221d1435581b5111e04141cf8e79057e05ac112834107010246048921d22de05040a98ed882c7058c4f041c3873e3452022d34f0089058e080838f0e7a15f40b18a3d0b9a17d45aa87511e06385c47c8343069607744028ad12446070a2fac101071e058c4478a3c8b9b0e3c39e897112e606b42ab81af1c2e2d541a581dd02ea03fc8bd8ad11c5a4cda080c00f020227a21aad2f7162504060078bb102022d6c007934f148e0e2c2be8d451c5222b41a1834b100a077456c92231c8904060078101111e291a080c00f06aa2ec207cc10101f245f410a900e8b9338ec1e88ff700310b5e7818e0111f21c44425831a832b05d40a08153032a0b5a248c39f0a5248d43a28f970ee219cc2de43a18c62247403e41338e8e1242022c5950a6e13bc9a8816d07420d3439e838f008a1fe43fd87fd1126))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1440078b5312d225ac040845309463e945d340ff89b23692011c9e1018e2d540118051001e2e840d7854312e225cc0ba808101f607740828c7708a6137c9668b910112157c5d88f3d024a16040a0815d0192071c7808b38818f03fc08080c7044a26dc94489e681ff03fc4f481b50ebe0e8c69483a70b8e04cc063805100461afc5de8f0719463adc08580190e7e056c0fc907d0ab626c414182750d0e0e1c33882e51d42003410880e723fd03fe0288133018e0e9c2a18175036a077478c8e2d0642476407f808912f23ae2080c88f00a1031e02880c70f1204cc447854302ea008c1cf91d9136248d4080413380a2003c28a40c780a2003c1d380c702662e9c28587c3038504ce1a88ec900a1031e0288023001e0e240638ba712f625e4589810182ba150c27881b502ea45ec422828309fa3f2c8fd82db07ca063c0c38852818f0d4402883891bf9014602880c7147a291c2bb8101142e3ec41c68751028604cc50482ef0356213c4258e4d11f21e32099c577142e0e343a89321028605047d88343001e0744099858d0e563954298859d1156212418d41338aee285c1c6875126423ec41a182d7148904060638051148e248c48f800f03a20e9c060839f0a4614ac0bd81790e7a0e3c08081331a860d8c67841338b1a0632080c051148e0e3c51e8023074e29143e181331d1e31b44fc853903e22fa451440c780a2031c09b80510695031e0638101001e07443598759036a16341d380c1073e148c0b5817b02f234a499a81d7031b1cac4f6815f1ca9040600781d10b1a01440118bb125ea2ce43958d5f0d2a2c2a063c051018e040409bcc3716b64bd41d9410186d601440638023074e03040b5852b266a06340eb8167020204dc5db41678b8a175c2e4410180a2031c1d380c102d64cd40bc839f02ce040443d41d786d6014409b8b3e82030dac70c88ad1c2615dc2488100831b04dc4bc416780a2031c1d380c102d64cd41b587c308aa0c7c080c1371625031e5d892f9175d01460b3805102020e9c063818d03ae285a063c0510202003c0e88023074e31e40c6891f018e285a0c6ce19069a22ca028c05102cf008c080838b1e0e08140b38279031a389c4c142059c4e29120b3c1af0e96059c1b9418d8d7e4da20b3c74b0aee003c0e8884f1092393440488e91c3216742cf8fff1e4638cc3b8853108c605043888e5714590146028818d02020e9c0eb8166831b01441d381d7046901460288101001e07441d3820502cf389c50b40518046003c0e8805106fe3c1c5ac405187520e240118c79020215dc00781d1031a285c4aa853b1c321afc082831702da0d040b388ad115e356415e814110f21ff40c4806f15da0a1414380511566237c0398e8116962d3c26f85411bf610e40938b4d07a64662028c20d045608a48be802500a20fa4750829d9cbe1ea20c6c767031909063d58af483d30dcc14e8770820328f401183a71e0e2ebc8c18b55048200fe3a581af0b060d3400783ad080a215442b8849100a384c1b883731ffe3ff471940238202008c1d387c7007e14644f14197879e0f4422c40238202003c17e803f0a86119c2798023074e06540a0832106c226da0cac19516b60b7459f4195863a050c58c4023804600fc08083a708ce13cc00782fd0a8605d48ec87c7036a223c98f84fd073e1d64694815b20de126c4f44023807e04041d3846709e61f1c228803f02020e9c23384f3001e0bf42a1817523b21f1c44784fd004641bc011839f09fa223c0da81750a8607a48bb82df20fa0652011d31f1cca056c0cb820103f61764011894e89e72ec459c838f0e7a41749458b5510aa13f4711871b1731119e01f8175074e04043e3800f05fa150c285815d08ce13cc228c51908a2144a28cc1dd18d511461c589e908a2279a289cb5b16b20e3c3a38f4289e700fc00782fd0a8604041d381750a16057423391d90f8e06d444784fd073e45ec83781e983d2126e1c78d37095e276a0f4c979176e3e640f4824f1729119e5d88baf02662b444b389e0864f0e946c9432182ea07746a341018202003c17e803f064e142c22989e106420d860d389be864f040401f83a70f92114c1d282351a29084e2e7903a832b279c0f489d682030e8c3af81b51a5200fc0ba8f59001e0bf42a184f109fa328c00c815b02021634398856d1caa31cc3918f60820300fc78c800f05fa13f41d1875f036a34a40ba8f590032056c10980f10202150c1d387c91d6e1a3439f86ab20fa003c17e819513ad084e01f8f1913c1040601f83a7001e0bf428587c9001e0bf4703868d0b861cfc1d1875f036a34a40ba917b09fa043433d801926721cb41f48c1e807f0c9c080803f06c2260c10982eb064e00fc1b08c3707650d8651e834b96aa4b4c5d8403f874e0c9c08081f106d603040b5834b007e4cd409b89e886970d8451e43278202260c19383a70202075c61b89be864f04044f041d783e2171c0eb8c1282030e9c080832706961f1c22ac213074e03041cf8d4306c605ac67e838f148e4cd459f434b82020c9c1d3800f05fa0814109c3410426285a1a0cc3702ce051458c432782020c9c1d38341001e0bf43e39161001e0bf439582eb0aee0ecc61b8a4714820d2c0a18fb113fe208c4fc4341864e0bac0808341076630dc1c58a47148a2904228c7511ca23c0a1d9ca17026e) (ReplayFast.packedGroup 6 0x32fc3288e6080bb183c02e8226883b14d420e43b988c611841dc4455a2062fca228c3a50d7e19da225d0bb197d111601e8d06880b1014222844983ca31aa222cc6b03c2079c222898d133a262c969897e888b0e9468a84450716262a222cc6b03ce29ca21cc55f0aba0e947b987a2880b29a44ca8c6b03c6077453889f116a24b4c54e4361847e08cc11e8d2b06c2327a1d9c6a5076634c21dccd3123ea34721d9ca5f1f863a1a1c3c2a91a290e063d785ff199a3df40548d3301960d2e6d690ec8667177c9a04321801e2d9c5bc8b6310762daa0f4c1af0b063c0c1c888f9100a212c70981e9038d0c3622286ad09520c3218acf0307221692186c595113221fc47c851709190bc638c8a4485db003c5b6416399360bb4673415ba30a0e1a0a2c1451e6e0bc20a2cc5b19f60ee467840bd81c2484a048c091062a0c8459c80bd01220c54190815b028a05f40b183490eb20e540da8381061a0ccc1a58c390eaa3502199c3950eb206d41c083bb214e1634202430d82fa30a40b2830d0b1a41ec2919019135d056e0a2817d0692056c0b290a71851056e199858d028a05f43ac8395036a0e041d98405077630e40ad8e68880b39ec61f8523027641e21fcc00f16490fa64cf807313850f860078b4685e30bc468a43cb8732499a1d9c145072a0d240da8f791851024605e831501222784998833286d3388c47640918122079c0be8369003a059438a4369816e26da048c0911622079c5db836902fa0594853935886d305f41d9905d16b102460f38369080e024426143c78e8e0f2a048c1e7099e4c141f087471112007405b83c713c602444eb43e1878e27a405b801d11120f2e3a58b5a878f079c1ca907e86d30da43a38889003a02dc4d887471112007405b817d076641744df43b3a1060bfa1b4cb8d0a7a3c6c00e80b713d10d8e2568368862b003c5ba800f07660f1c9aa81ed801e271a05ec0bd06c60c540f68ddd0665057e80b815e870f0e6425f416382c62c320f6c0bd06c6003c577800f16462ddc97b81ec862b02f41b189fd25ee0c521b1c7671d0e0d8c85787671d0e003c97b83ca86c70c8497b836286431eec06fc1e718d502f600780df15de02f458689fd1bba058e57581af064102f606f89ff001e2bbc76a80bc81bf037c0b1833397622ce482e8b5483db41745a1416381be058c6ee8a3c82c7003c5ba40df870e0f8406f80bd87d2151c0ba93650b960e642af85650362043c08681ed05c2459405e816306ba1ccc8ed833316322abc1c88bec866741746a4833287d3151c0ba93650b960e642af85650362043c08681ed05c2459405e816306ba007439991db167e0ccc38c8bb68667344c674833319790f962428f0287c30e1c00783cb87660f1e592905d168d0ece0078b80870f3b54141837f0ace0e4c83b837d03ce30fc0ce437f801e288218ac315147d0d8e0078a0d140641745124361a56e2fca1a5cfbb00390d0633c8a1a867705e40d88e78864f13ec17e432195c645c4575431f908a0b6c14188530d2216f218ec55f23090c6e28e91f2862f075c05a80e504dd0bd61e383131d990bbe39d85d085bb136434986f885af407437042798afa16045c740bda52e352c05e427783c2151c2c391eb0f823ba2127c60b0d61050e2b48142846b1264835408182ce020207fc0d901fd038e0ee80e28453177c34442258a4e314a0b3c3cf02cd07b60f688c6840b00b41f041f988ca199a0ebc11117bd070e0f78d22835715f46c341a7805e354a0cac1ef2531063e2f28c4a831b0074537418780923cca0b1c1df268d057e1e583f882b71cac99441438ac231ca03fc4a500fd04de29c86748267179486c41259ba21dfa085c4c70895040630385a6807f161429f82a1053602e43b54023908a0a0c16c80f90579003e01f800f13be008c007803f03a20bf44b4896b15ed03f682e89e881bf285c504905d148d023e39f8e3480a30e94109403f80a2023c4f4803f0046037c4c1850b136e417476a89be81bf014404789e9007e008c97a89b701fa4902047c0511222243401f80230f5a0c9a028c03f0046161429f84f1074e49cc7758c831ed6079400c8e8900a205d428591851a8e05040aa80df011e2ed45ab905d1675023e047810105ba2cfc5998b2906762cba028c03f004614fc0f28e890b0a3dac6418eeb24e64d540288a41176a4b4c5ab4051811e040402887511ece28b45188ced145101460118a47171a101429e8b3f00a2058a080cb4d169e2d2c6768b5a811f0e2c1c78b5a807f008c01f8c95011e279c48681e10b0a05d48c28ed50cde26fc4f48f031c464a92047c0230b0a3ba41d38eeb08a61f0201fc0230202279c4c192f913d2023c4f18fdd137e08d401f408f8202279c4c192f913d20d340078449011e26fa080c0230b0a14fc1d38eeb1906079400c81c90f820e94063c10502d24caa04bc15f049d01460a092408047008c007810113be040406389bf00a2025c2858101034e26da04bc101018e025c2bb89e9046a279c0d387511f6226dc990834305ad025e1d28051177a06bc0ba8543020215dc063823513ce276c3a581a7136e057408589d705ea129c9b082771792025c272410b9cae37ec38889d11c6614e48d34101874e0144080810b0a16150c190814108a6031c0ca410b80a20e9c0ee84530f8631aa080c577018e)) (q (ReplayFast.packedGroup 6 0x196c69988ab0562226c1b78d148acb3004692855788c200d428280d50b6e178c3f28d2b1b4e313c2a9d0ad1999151620381f88a7b34cc2548ccc8a63063c1258813102a1fac4528ddf21d6302c69981190a3b1b9c4504505806a11847e380d489fb095c46187df21d601e475e8d3309e7015c25ccfef181512ce20381f91a6217fc0fd803507a6349421d846101aa1fa43f28d9f1b4e0f642db85ed1a6a42b466686650f5e0a4c35386350c82250c8f986b683f300d423281f91b42035221fcc0119b600d464f824903e6444c409800521e9108e1568d32880b029c3e580591c210ffe08c809c877300d407783b90fd21f946cf8da707fe34ac2f1840f07b10ffe3718c4f1a660fce66680a921d90b7e64f81f3031e0b7a1f6c38509d901960548035077201943f28d2b1b4e0e041f5d0ed1a650ece600803519b600dc2cb8c9f0766204c3f58ddf18160ee47718d24877303bc06a43b383e6063c11882331a5632fc2f98e82875f34c42f48cdb006a00dc2cb84e50756302c6ef87ed11a23eb43608d328757010402f905f04d602721c2c12318d50e06308826b1e3d0bee600802919b6327c12485f1206a0352171cd25005200dc2cb85e908ca03543f487e50fda367c3f788d11f223eb46958d330dd6138c24484951816015405380f4851b095c8658ccd005210542f190eb043a231465f87e1255e04e61528c0a8087010c25a918680cb103c032408581aa368c367406588c2178c066404393aa12dc4e44037933200dc541804319b604e40328085012a293c1468941193e092c16fc2331a560b068828cbe851b137c6928d312402117c4e58d1c810b04e44cc806509be336c0218037125224ac2028bf3010a0a343208f450dfa0fcc2fe804907ce197c1fe83ff0bba35f46ea87550d4e0a548be82df07090a3652789410492327a042cbf30272266403284df1a4a336c02180371506101469883af24021bec22f8a4f1a3a092411e8253009210ac2118c9f197e33ec95f877b05620c0c1be40658272010c01b8929150624ac4cc840514f2021408f8111007a349454482fb04f63ef468e840f1a5617cc3718d7d1d0208d40328df9052a1a1c16f8bea84f7349469886ff08be09ea144c5fd1ef502165f98999008600dc53c80850503105c2088d2b04f74b7468e413999b6010c01b8999153204e42d38d250dba1b7c36b827b1a6234ac69980950be6206a13dcbf30272101c01b8a9919b6010c4cc840506d61b7436f86d71a6234ac69985f31f0a0a5414b8ccd193e092401685530437302c0898c6a827300dc54c80431506266453c84b3010b169c6924043806e2a0c4cc8405180204e40218095010a02345278cdb04362a6426f8d2508c234744e58d2b0dfa08fc8878cbe8437293c1608a5d14e20a0c807928707260bfc18183be8273300401b804314ba00dc54180ef1a4a155c20240ef88c61184698933f1a39010e01b8c01080a29742988bf2806f2664202836b02721b2c27080ef11ee349410d8e9b2096010c08e811319b62fcc605805504f6168c61c8037199a41dc1408d33056232fc11e8219040e34ac3718d30806f266410d904b008604745f9813909c223dc077827b0b4630e401581131816336c20380b90ef603b464f8049049234747a28ebd13d600dc3ee427b843626648258043022604e4282811d17e6336c2028e9b0aba157c897854509c223dc1d580dd01ae370c21f8d1d1e8a10ec1fe8de709e60a246bf82d905c5010e4cc821b2096101c09c84e11a4a23dc3658c0104f6045c0218c0b0972029c44287e701a109ee6008999043604e476b84e1080a0dac5f980290702049c13d82ad0df61bf414685f30d4d0e0629e8c008437266410d8bf3048e266409c84e118020ee452c89990272138447b821b17e63d4468e8c01006a147210dccdb133204e42708d2511ee101410d8c0107da34742088a7508be34c452b828989c23494208802f0d960dac14a8297199a327c12485532226302c00280570226431465f85b11a660ac483b421b933204e42708d2511ee15941dc8a75082e10446958d1d0c7a0faa09cc99919b604e427e821b1d36412c26e80950b0a07bc08e8d251802010c5428a6d0582292a10dc1391332086c6008247823a31aa10dc13919b610142ab8d25077216945428d310dbe1b5c69585811a6504e666d8999080a0dac5f9857d080e151474d904b09ba16ac2ae855f0b0a07ac69283b30436044c06e8c0b00aa0a0c6669077070a40541408139104a34cc61c87df056200ac1238ebc843734945f98cdb080a300401485a51a62086c1c082890531086e34f93150435169623186dd150915f65f9857d1802266466d85a50b4f048463545a591ee34941f68d1d082229ec36f86d70dba34ac6998d310b0318448f4457d8a7a13f228ec51d080915964cc8ce5077229d44f780731495156611586911af9010e28a84611a62010c68e45578506032428e8299006a431c68e45539d7a447c80a453d97e61014298c0290a3b0dac141827b999a02a413d8dad0195145e0648d3105421194242451588c6119469285138852347227ec897076513ce1418404877323dc1dc8d2489e3118c4c844bf9a6612a61568c0a893736e46d3901504f609f460580050b7219641138fef1a65124630b8f1e890b36ac68e4467981622e465f44599a66) (ReplayFast.packedGroup 6 0x40cc006846884472fcc14481151816088c2fa8d2a844701541448d1d19b6327c12486f10bda138c14a848903e6333440680ad222107e65f98cdb193e092407380370b2e07e46008987132226141118407087e34741718d250b0212d44098997031e190469542e3880e109c1714223806e26442b980e70ce6165c4c784b10a7234942cd84ed115a1bc434a88791c2634ac4cd84151b6907e664f8cdb17e6039c01b81f9080e0e046928991094e12d44c9899707f6175c1114381993e336c2cb844705c734ac2e9820483f32fcc073803703f23494140898e83f32fcc2cb84470b5634aa0d3c4651a3a05362138daa81cf039c6008d31006e336c0fc8d2508c6169437d86ff029a272c68e85e90a0a12ac3608a7e829b039c6008d3119b607e4692846314b20a842d286ff0bf21bec0a68bf3024e00a415980d5197e1fa411e8d9f1496069c107864107de34720fcc14d03f20e145f9427b8dd60e020fcc4a3029a039c6008d3119b609ec171840703f234742138d2b04ae0ebe10d857d18150b8e0738c011a620b8c242427b980200a46988cdb193e0924985824f90261fac6ef8c0b0437046c635414d81ce3004698814d09e234920a6c14d17e6039c6008d31006e165c4c382a1218e34742a283af09d905360738c011a62336c01484f11322261c69284650a2e0a7c68e8407084e34ac36d85df04ae08744cb8cbf054e1bda073c14d048e0534818803d19b634c401b859701d6039c05c80bb053609ec1278d250dba26444cb84a71df6264a0a6ccdb1a622fcc27a877b008e33342d485a71a4a1b740a68d2b04ae081c10d414d9a62336c01b8bf309ea1dec66680470b52169c69286dd03ee17e43228231047a094c95a8cbf19f60bac1888303239e34d43bf8ceb187204c4015863f1816015487780ad104a369c41c87f50f9e20ac17b814d12663f4c164463f856618fa322cd3119b62fcc27a877b199a011c2d485a71a4a1b741038c0b0c7e0acc65f80570b960b1c203882f10561f7c6d380790006440231fcd3119b6349436e80370df62a142538109151516a607380a5016a302c02a90ef08bb117441344f597e6336c6988c9f005a092461e881310d21f8427a85a70b52101c315cebd043513d65f98d3119b6327c1248c3d102a229440987e110d200b401b859701d60a6c05c80e7009234740d38d250c5634cc27a8d2b0db64b1c6e38ebd097118de1598c0a89eb1bac27a84ed1816101c75e462b97e6092461e880f105a1b4416346218dbe04f2235c5e50c12371c45f88c11b72203c11380011a7d0b0687680031a7d010e14a8ccd139634741608d330dc6010c1188ea28087010c20389cb1a3a223425a846a85831b5c2358233058111ae87890228853408c4068db91b4e4b646f78cbf181609947d540e9993e336c01e86730192165c251811f0c4234ac1258429235203a466680a50c4e34cc3738f8509da1a945ed840708d510a62cb811f0c4234ac12584a30ce6032414a8ccd0c4e34cc37388a109da302c2038429015a11ae68e90231b12223440685711fb2369c456827f10f2197423546278c4234ac2f2824b0c4e101c21490eb1a3a230440790228c4f188469586d50496139499f84891a3a356c90390228c431bc481f461f97e6347496386028c1f1b9c7c24603805e178c300cebd123a43aa2e4c5f31a4a175c3518f850cc634cc7d386d70b9117de124911300aa086a2facc9f17e6015466d82491a3a4b1c88945ed993e336c2f986f1030e1a8c7c28d1d0cca34cc2f88ccd220e433a2ebc407049200b436586e30c8234cc5528295199a4314163800521b9174e2f28249005a204c40a87e1114a3af48758c0b0a3a34ca2d5cc9f0bca2fcc66d824909da1b9c69982891a3a4b1c87588c1101e07ca223cc9f19b6061c68e85f10b2e1bc42768407094609240168673019243346c4888d101a204c2b88fd91b72369c3f088ad1d7a21e4605846b0a3a111c69990ed247616ac66645c79e5a31aa22cc3d9007230e2127c231007a2f1408f91f7199a093c695823f04aa32fc67d806308634c5c04e843123b5093e32a811f0866173c27684e51f56018c36586eb0912302c65f8d3321de20a4127427b9a62336c2cb83ab1a4a1b7401e91f7199a195413d840708b234ac37f85df0b8a28cc12e8cbe88b3349469889cb04d6347422f89a084f7165c1d58d2500861bfc13d826b13410eae66d803d1a62047c8638d1d0bd247dc66683ab080e10cc2e38d2b18161b6c8778d95104a369c65f88c31056018c63590eb058a3cb469982b1037d0eae08f8d3109da139424483ab1816480c365826b0b9e1bac03184588b9f00f408f910c8b9b117c44645cb9b560a0468e802f2166069a2e4cafd094e2c0a2e3cd311a56177c66d86db008e02d408a80e90522333432a85c5197e0acc69986f721d6181c27488bf09124d0a2e2c6090c5e229496d45c3a476492c12745b19a4a1b7416345ab854a32fa2d4ccdb1a62349414081a71d7a347460592dd18d634ac37f8113139d168e163882f1056230c6d3827f0b6e16e4317458180521fac22d457d8052377c8f78ebc88b71f84065800500f10dbe66680a906de302c08c851d1a661b5430390ed104a230c315436f8bc602a4066845b0ae600d45e18bc71bbe1fa43f287d11b3e369c3e583db04fe43b480a8cbf1fb2))) (q (q (ReplayFast.packedGroup 6 0x34ac12f91270522333487780bf181500de5f98cdb0062115c64f802d049200dc0218c0105f6347406a84710fd21f943f58d2510221f446d38831219a16d42db8ec31a66154c15682a71816439c65f404399b6327c124845708ee11e469282d31a3900de5f98cdb193e0924016803108ae34c412c88130fd600dc06a8c00806f336c6988c9f17e600b41248259101e20b42d8803108ae336c6988c9f0bd62fcc016824904b2205446892e31a66204c434880d0fde369c6dc8bc3178e128c2398d1d07b22f8c209840909f200dc0218c0b00aa43bc66682a7197e0aac8738d150c1a0cdc28d80f301ee220c057848c8087327c66d8bf304922a940168259101a369c15682b3199a09bc32a80ab04fa2bbc15a8a12806f00c422b8cdb1a62327c2f5802d0492096440a88d125c634cc407882d0536038414182ab0586284c4c540318176039c01b8cdb008617fc02080651a56016c69286df01d200c410f80951322265c25386fd0d82264a018c0430186016c05d80e701d2101c2b28d1d1f1e13e46008cdb00ca34ac69286df008217fc1498ccd0152168c1188255250e33ec17591cf060630e46758031026206dc6e2815081d3030c600805b1a4a01946958043017636ac0778d1d081e29d2061c05b00ca010c05d80e7052e250409d809501d5016e0328d2b0176010c02080e70bfe336c01b8bc3178e128c8638d1d0bc6030c600803501d2101c0b7860f043e34cc118825d04ce1b54303862f197e33ec45f88c11b72218c872805d07b6016c198853311023f620b7c0e9080e02ec02190c71a3a039c0618c0100ca34ac2f184a319b600dc2cb829306dd03a605d838501ce010c2ff80e90c1e34cc66d80bb0082087c12e8cbf00ca34ac36a82670462030c60080370b2e139424490cb080a333460592bb055206fc4c640e9817600dc2cb83ed01ce02ec02180c318020a4c66680a9218e347401a86e71a6643b441387eb036d030e14b811f01d5019602180bb01ce313c88c89cb199a0a5c68e8c01018634942b2840707720192061c0e7008602ec88c82971802272c68e80350866030a021ccdb0176039c64f80e91a4a010c600803303f234744e5933f1a56101c36f818f049605bc40988151a661fac4528ddf1b8e12e20fccc9f006602ec23080d503371fa440882de8087336c0748d25193e02ec0738037206200f460580431a56179436f824b0276101c0cd80eb01da02548c5845a83370a5466680ad058e20bc41588c31b4e3d04317413b99b6349469586df0176039c01b933f1a3a103c53a8a7b1fda29da021c0bb01d2349464f8cdb01ce00dc123804301d503a664f8cdb0176039c01b859701d23004019813b080e10cc69585e50a6104ee64f80370176039c0748c010066336c2cb933f1a3a0b7c1d98813101e1b2c37886e70fd620b46958d331bbe092c60581190c4e333463582a9058a0e9c0df80cb833607c205dcbf319b604ec05d8c01019634941008d2b04ae1b7c0fc84070b020e02100c0cb1a4a336c07382011be634cc36b8bf3027602ec60081f90966297c9378d1c84032fcc09d80bb1802032c69281f90052039c2ff81fb052606dc2598ccd0fca34740548da7079a3e3c8768d330dc618447be87551aa907e66d58d1d08c2104453a40cb97e6336c05d8c01005204ec0fc8407019634ac12b83af0401088e3348c3884032fcc66d813b0176300401481f9019634ac12b8407130e00a407380370b2e0a4c0db857d199a1f9460580a91b4e14741f540cb880e128c60080e70bfe07ec33980370c4a1bc421387af1a3a333405480cb0fd21f946cf8da7215a43b432785b71a660f6c3088fd9116223643708997125a131c02886c883f32fcc66d80bb180200a4073813b0bfe36ac68e80c31a564b1c2f184fd0fd206dc3078d330daa0a320dbc293019602a466640c39802039c01b85970de21ebc2718ccd0152032c3f28da721da34cc6ec84950462097c23340bb8276336c5f980e70ef60a5c023901b128233346658f4d181602ec0db8d2503f210ec1f38f8f07fa030c32f86610dfa3a4c68140c38bfe07ec06186a683f337cc12f8d33197e1b5c32c848b0b8506de09d80e7052e169c07540bb8276039c14b804701da02ec0758bf3006e169c692828114ea12d453b8f4b14f504ee66d8bf301ce2f1464f82490446101c0fc8c01087e160468e8813079a17f40c790c921a634ac2f782eb085634d43348c3925920be4100870919f604ec39a86130a06177417292b3036e36ca0fccbf303f2088c2038c9f19b6093c6958249005a0b8c102424f849e336c0738447006d116e52584a71499111e2038c9f049200b45e285d70b9217dc68e83cd05c6433410185ef05d634d43348c3925920be4100870919f64bac31c8d5523690b8e40987e10c55093e2038cdb193e0924016824f180210fc68e84271a5617940c784fd10261fa422d424f99b6327c124802d022a302c75e87dd101e093c1028d2a849f336c64f8249030e07cc68e422397e6088c692824f1802336c64f8249006e0b8c53a8581096a0e0641882c685c700dc2588a86849f088c6928bf3050229f2111c1f917e6336c64f802d01ce00dc2cb822318020b8c695824f031d0b8e01b859701ce07e41118c0117e6336c64f8249005a17cc378824f219207cc10185ef1a3a0bac69a8fbd1b1e) (ReplayFast.packedGroup 6 0x93c69585df19b61b6c018845700b604ec65f823f0c1207e41004173855a333209dc13b1a6101760eb8c0a80b734c469981990932093c37f8cdb1a561b6c01b805b008207ec018845700ba08a405a811100be2344012883302e632fc11f82c682e7017c0208bc504ba0274683854902e6476a0cccd31049e34ac2ef8cdb0db6016c01b803108ae0b8c699819905cb32fc11f860901de333415690bb18150b8e6988031006e016c127810118020b8c66d8d2b0db6115c32886070452232446788d11b72369c45187eb10660b9465f823f0f964b6435782c5181633341c7838685cb0104018845704ba0a3460580a701a10b8e01b85450a2504066988d2b08ae11cc08085df19b61b6c22b8199197e08fc30480ef199a0a44140826715490a0614882ab017d0666031825d221d040668e8d311a56336c6998101197e08fc30385df0db608a431688cc8203047c0208d3119b6018c12e809d0132101c2ef8101045209544668cfb1b3e066422c424f80b600dc018826b049e0a04308827b25ca1202140c24f00b600dc13580311a660a0437d848105a710bc32542819a62336c368824f180200dc02d826b0bf20104018845708660a0465f860b051a302c053912d01a208ec3f68cfb11a231f497185e71a690a3602f83fe850310cc0318617013a1364323424f806e016c88c826b0bf234c466d803108ae03841488ccd0caa441465f824f04f6349436e8281047633ec63e91cf196634d472b8c391ac2179c1f8867f1a3a23346cf8a8e850300dc02d911904d600c4070898484f710cc13d424f99b6016c01b9119052209ac01880e1220a32fc6988d330da2093c37d8a5100ba08ec02f85c719f5093e01b91090b9d08e60198d71031d080660582ad199a03be32a900125b5016e6988cdb00b6349436e8031193e17ac22b80ef197e08cc0df8d3303f2302c1568ccd0caa19fc46488cd1b4e2044880800304b107e636e912d058e36f485a41bf846617ac36788c9119a36e440890e500020962077cd3119b6016c69286dd193e17ac018845701de04ee15982a71816333432a8d9721dd03be6988cdb00b6349436e86fb00ba0a9414d8a5e80bb34cc6928031181649d42458a8a80b734c466d8c9f0062115c02d8c0100ba32fc0748d2b0db6092c6cd86510caa34cc1538ccc80bb00cc66d85eb0062115c1198259101a204c40a8da70fd62344758805c81d3441401b405d9bbe4b8c29e405b9a62336c64f85eb006e00c422b84731a3a00ec02d8d2b0db6092c12c881511a22294731405b993e00ec6988cdb0bd62f0c5e3862500ca32fc1198259111a08e440688150a6a36e446892e31a6603a4666829b154a0174136805b19f503a6251806f17862f1c1568c0b21ce0174306841f10da224c19b80c585563452032c06304ca173a01bc065006e2fcc66d803108ae031469280e9180200a406a87e90fca1f443ef8da701de04ec6958257082e4ab42be84f2827700c401b806519b62fcc06280e9180200a422b80d50fd21f443f28da701de04ec66690ad0b7206fc65f8057047a089a0dfc6e30c22197c2ff81fb0566097c6ec81b7897605be158822082770194018803719b62fcc06280e9180200a422b8d2501aa1fa43e887e51b4e03bc37187ef05260ab469d8c0b024e0a9c3b38055014e32fc743823d135e15f425580f481df30045f98cdb1a6648ec65f83f31a66349414982a51816049c93a848b135903a65f980c51a4a00c422b8479052e250468e841101d210ec52b40e9805e08c412f8cbf00ae01e43ed87dd1b72218c1ec85b5044d0316018845708e211dc68e8c01005e03543f487e50fa2367c6d38f911a5603a465f8057047a48ec69980c5199a42b42dc822681d31bc430b825f1bb5019601b8bf319b600c422b8d3100ca300401480d50fd21f943f687d10fbe369c4688eb1199a03a42408605009e03bc60080290062115c06a87ed11a21f943f487d11b4e3ac466680e91a4a1b7485a82a7197e08f487384a881df34946988cdb1a661bec367923b0452179c65f8d2b1a6a185c12f8bdd239a191c67d8c39080e094c243807a81d3115c0578d33018b1fbc1568c0b00aa02ee05380f2815f4b8c91d82290bd232fc6958d1d0c2e097c21392ce80cb34c466d80af1a4a1b740328a5f0df61bfc01b8cdb0bf2449c0628fd1046202fc05d8ccd040e0ad4605406599b62fcc0578d251a621b7401b803101c20a444cb8ccd0df61bfc03280e79816030e02a90ef015a1172032c03717e6336c1598cbf047a261413482b500c902be698803717e6336c018845708e634742f480af018634ac36d8257258e3c9c7c840c399b634c40218d3308e6347401785f9224e03147e8823104be33ec65f80570176333432a80bf056a302c86a88b90fb63cfa05fccdb037e0efc57740bb817219ac14782ab261206fc57740af806211cc68e85e9006e2fcc66d84570522333432a80af1a561b6c6e48f90815f00dc1488ccd0caa00c40708cdb17e6010c69984731a3a00bc2fc86eb015e08c440d40af806e2fcc66d898504be09a41068cbf19f6262402b8065056a302c86a88b906a6435a032ccdb037e0efc4c6405b8caa17a44068813102a369c43488d12202217c1ee868106620cbc05880b30af61d2c8e8404388e634742f4845725c623244668db91b4e367c91d8f91197e)) (q (ReplayFast.packedGroup 6 0x32fc0008b7904d62fcc118864100ae336c018800f1a620b941628d33105e20b437587d1114e349411382e30b9500066988cbf19b603146058031001e08c464f8aef05360d2c5f9903108ae0ab46998001037e061c692434b8062003c1728422818b00c400782310696327c135826917e633ec1038ccd059620bc3e8923b1a660ca4062434b8062003c2f582c5105e20b440887d1114e43340f990e717e6347485a845713950cde13392ba864b0c945334333823a2272198c8b91b99039605c829101c90b8e22b90b4851b105c1d0414f8ea6305a09dc67716f9018665f813b00c234ac0a78cdb047e34c436d90bb134e0b8c605414f99b62fcc11f80571a621b6c1994061997e04ec6988cdb0062053c5528bc5001e192c203828d17e6472c21784351a4a347436e845f0b9a2aec5618c9f09023da4070806124d10a3632584071a62336c018814f154a003c146819b064f34cc172c6d101d10a3666d8d31193e0a6c0168c3d101a204c6dc87e124763af425f414f846608f411d8c9f17e633ec2fc8c7d239e30e469a864b085e10d468e850d064d04ee3658cdb027634ac37f86f70c1208fc0a7828d02022a9414f82ad225a302a080c10107550a3666d823f0062003c552829b055a07e609e8c0a829f336c09d8d2b047e34c42ef86ff0d962fcc0a781f9240213646d58d1d258e0cc20fcc13b1a56336c11f89a8829f2fcc69885df19b600c40078c9f005a3cea09dccdb1a6200c4007814f02762fcc14686110dd64b946928d1d08be07e460582e30dd6349430892e51a3a0cdc95b80410062341c1728359078a073c1df4337954a34c464f82a10b9a101c7d5428d99b62a943658031001e1bec69984332366302c1468fab00820a8209dcaa50d96015c0748d33059a20bc41588110fbe369c61e8c9f0276101c04280791802000c14891011999053e66d8d31006208cc11e823b06c2327c5f98cfb05d60c3c18180410bf231f461c8ceb1a6a04c42f3833715e6349497286491a3a10d422f84fb0a1a053c0be81d0866f2f142198649070a32cc98b8612866300bc10e432f9b6222a217dc11d18cd0b960078abc85bf15743c342a98abe3e72147cabb001e294212ccb73001e2a62065c0cb18d5093e018800f15dd08e62fc8dbe843f466c33687a484030aac109419184ba096c0c841b7916a2a32005c0130016027a0cdc5f91035066630a81da832344c41df413b8c2217e4324411f808244aa04cc5250ac61e82030c061262e02640c883c481d336c491d40d580c600f408f84308003035446488cd1b7220440f982591972000487240d58bd64b8a069c4150c050346203841125ba346a066c2a3077d02fe0908c66810b101c1bd405b8c0e2fcc22b847708f2349468e92c70da6178c78e8f90806f44145f9403380aa03d2018ccdb010a349405f8d2b0dbe00cc066805b006e00c422b80d31802035466680a901a21fac41882c7046208fc65f8063221d03562ff804105260ab410f8c0b04ba112a069ccdb0dbe115c23c89411a3a08c412e85e3081e32fc304862f117e23046dc8863044e00041ec40bf806603340428d2500b600dc88c826b052e37646008407085e155c68e4033993e336c0198d2b04960214692805b0062115c0694033993e336c018803700b603340748cbf0466115c05f8ccd0276300401980d50fd21f944088da71a7e16dc856413b99b603a465f82330dc6184422b84791a3a223420391e881d31b8c30885f30cbe07f41328dd9056606da05fc0cd00b600dc66d803108ae02fc600803301aa1fa440887d1055a302c1538cbf046630d205fc1ff0dc618442f9865f178a11bc23d8de3052a0de41568221017e12ec1368dd8819b02146928cdb1a661b5c02d80370062115c066813b1a560664666865901d211e44a08d1d0462097420785e30b8a32fa0ccc0851a66033409d86fd00b6349466d86d70526297a09dc05b006e00c422b8c4f2232333414b80e98cb2300485680a90402209a066c0851a4a016c66d803108ae327c0668d2b0496034e11c8c0108f2379468e40cd993e02146928cdb1a661b5c0668c0b01d2327465f40cd810a349466d8d330dae016c01b803108ae03a465f823301a6300423c80cd1a3a333444684070851034e0198dbb01a9033614a8aa5055209b405f40a586523452042c05b010a17fc01b8041006211dc60084711a3a00d423a8cdb08ae029469986e70cbe09ec69585e30276333405480d3019a1fa420387d1033232fc3e58c0b023212547b68ee909d5066602081fb00c6097430e809d05621304110413b806e02140528d3304f634ac02d85ff008200c423b8c0108e2347401a8cdb05260ab410f8c0b04ba377c7cd8cbe814b016c04285ff006e01040188477180211c468e803508ea11b466d8457178a04ec6668665189e0a4c695821f0daa08c413380bf06f20a3c05290bc827702a41a580d2810b016c0188477180211c468e803719b6066c0428d3300b600c423b8c0108e2347401a84571bbe034c60580a902e5021602d803108ee327c60084711a3a00d401b8cdb08ae0b7c40688131b721fac6ef80d3181600140548ccd054a32fc11990e480b7336c01884571a62093c69586db0bbe0664692805b18020214699813b05c90b8e08b8c6a810b177c1148085119e000c100c7eb01a1016e0cc8d251a62) (ReplayFast.packedGroup 6 0x2166988cdb1a661b44018800f0dee1bec8828bf3059220bc41687d1114e02bc22b877b029a4d6a025c2a7049e0a446008031001e34c466d8d330da2012c55d82c9105a229c0528d2b04ae08a45f984570a2a145a025cd3119b634cc3688031001e1bdc37d8aef05223004164882f105a1f44453910517e602bc22b81a6808700dc00082a70096010c64f8d3119b600dc0008d330da208c466d8031001e0a8c16283bf105e09844088c3d17e5012e01b8001054e00c40078d3119b62bbc01b80011a661b44025807b8062003c15282a3050634545a283910275012e6988cdb1a661b440218231193e00c400780010dee09945f98de11879010e64f8d3119b600dc00082a71a661b440218aa5054203240258acf006215dc66d8aa50bd60a9c69986510da2003c5e18bc7058a19f4141882f105a2ac440888a7035e1d2c8038d4d04164b8c40191ab0395012e6988cdb0bd60a9c69986d10062003c02540438086327a02ec4331e5d012e37b86fb030e222c68e404380ba336a01bcd3100023334021803719b61b7436d86d11a4a34ac699827b0566039c5f94037808600c40078d310002327c66d829b0db61b445778d2b1a6602645528249006d010e000804b008608c4042825b077e01ec1578c0a810b010c1188d31199a00c40078001193e17ac66d80a9010a34ca04cc263013102a6162882f105620446d382c081330ac41df4085846201ec31b4061905e20448674043999a00c40078d310002336c04280011a6233340308cdb01320a7c021865503ee00c40078bc31a6602a469585df0c0e02c456789390cfa0b14417882b105a230c45d88a30936229c31787491ab606bc971853925e102c666d8bc50002095412b8cfb17e602c4031c0630326067a058c001048e047a054c00100c2010c052c617195d02666ce8aa51a3a0264032d127224a34ac2df825708a9010e66d806100963334018800f1a6200040528085053e336c37b86fb0086019467d83bf17e60abc129807b1815029666d8d310062003c0428d9d1a3a34c437b912701331f3460040618002327c66d829b154a0176124824b00c1012e000805d0462012c12f807b18160acc6988d2b0bbe336c1188031001e34cc3038f6f058901766668031001e34c40008cdb00ba02161598c0b21f643ba03bc82b059101760258031001e2bbc14f804719b633346988bc3178e0004699805d19f632043bf8d3500862dcc5bd85770ed2021407082c916ca20bc41587df1b4e43b48778003000a02cc0588c0b1136045408888ab1a4a2fcc70c84b100ed0216018800f0002012c5778ccd053e017467d89c5008734cc14f8cdb1a622f1437b86fb0c2e17e406a8bf32216010c284800880bb00c40078cdb0002017455d825504a6018601b8d2a80bb34cc0238cdb1a62000437b86fb00ca2fcc1298043040e169c8438c0a809700c4007829b15dd00f60fe82a707360a9401e8099032e1e9c02590930a4214b410b91db0026087a01ec2a71fad00060308231006234c465f800f0002336c02e803d010a34ac36d813d1816029419b8100810b336c6008231010a302c0528269257502966988cdb180200c40078c9f26160ab44078d33105a1b4416240858062003c1188059014e0b0c41587ef01e500f666d8031001e32fc6988231010a34ac36d80a5181600f40728111055a0c9c5f9403d9a5632fc1188c9f04e609c4088803d06ba11ac2038f6c814b00c4007813c810b336c6988231010a1b4436e8d331a4a02941348280814b336c0c38d1d0062003c0df408599b608c40628c0b06962fcc13692ba80bb336c018800f1a6201841188ccd0caa017460080a9218501766668cdb0062003c65f8d3100c208c402e8d2b0c12177c36d8085027a03bc5f9861b1815017602e829b197e336c0008031001e34c4030823104d609a45f983bf00f60b9460582b51a65017666d8031001e32fc69880610462029469586db010a04f402e8bf2814b333466d8001197e34c403080a50d961b4436e8d331a4a032c60580b5022a12547b2831720de02aa065c23100f5029632a8031001e08c416280c5105e20ac4168c0b10221f446d388a703ae02d413f8bf3000a30f41138c9f216a011c22b80ec800300c40078cbf1a62018411880011a56336c36d80cb21762bbc60582a1053e04041338cfb18d6073c0524101a176302c018800f17e603a421140cb800234ac6988cdb0db600c40078cbf00c208c413e80cb02021bfc692825905c60a440eb81f885c734c466d86db0bbe1824666865501de12c42e240cb84fa00046958d3119b61b6c018800f197e01841188271027a302c08880ca84fb00046958d3119b61b6c2ef8cbf00c208c45f98057268102166988cdb0db600c4007832e80f7336c018800f1a62333432a90d4800300c400780610462336c000882f05850006018800f19b632fc6988001180201841188aef054209ac5f982e51a661844014805704d20a7c3ef808500ea362c0be86eb18d6382c0f8400199b600c40078cbf1a62018411880010d961b4436e8d331a4a18440c38d1d0bd20b8c135826917e6362c67d8057005e101c1b08c0b022a0ab44508ccd08ae19541ec886110d221ac6d388cf0fc609f4340807b06520c921b0c02f1e1e3af2171c1871a3a336c018800f00c208c40dfcc9f104207ca000c031001e)))) (q (q (q (ReplayFast.packedGroup 6 0x403d8d330daa187c1658471105e20ac40887ef027a3334042c0ad01e501ee03d8bf318160a9c30e80010cbe015411880370bfe053424480b10d9101ee0108d2b19b62fcc6058055046200c40078cbf00ef18240764021981608c466d800317e600c400780010be60084699806104be00dc33280771a4a1b5c2458b6900f649d43514077800200dc33285f300ee11dc14a86a280ef327c0168cdb00aa00c40078c01014e0b0c0b7882f105a12243ef87e701ca43dc067406199b6302c6998bf300aa00c40078cbf00b7182c076402197e6302c1188021197e097c1538037993e336c018800f199a435416185b700c1008630880010cbe17cc66d8bf31816015411880370086016c0ff80210bba1a846f981251aae12ec04286c880b7033466d403799b6184400085f317e600dc32140218062003c0008295052603b41618c01193e16d493c882e8007000c5f98031001e000466d80210d96016c04c824904ae327c69589410dc61bc46008d331a4a01dc60582a5199a196487d90ac80ef1b2c0078055014e122c07a87ef00ed026602d80210006026460580c5056634cc36583c10dfa046c1528031134a15dc251859f115a21e44028cdb000233348658c01038a11dc4a080eb0aaa3bd44d0409980b600843658cdb17e600c40078001013234cc07482cb105e20ac40887df0fde0354695861f03220a4c6ce40d580aa00042f986f11a4a122c06a80f5080e10440538d1d180211e47bd409980aa1b2c018800f00021b9c3718d25023e34aa02dc00300b600843658bf30272065c695405b846200843658cdb00062fcc018800f0002302c02d8d2b013234cc37e861f08e20b2c41788110fbe040464f802d031e3af460084070511040612d8e728133302c09d805b8462000437181011a65008666d800317e600846958257030e016c1598d330daa2b4a02dc18719b62fcc0108d2b04ae000c018800f0002302c04c8d330daa187c4d382cb105e2044074813d00b611c4093413d8326000204cccdb00aa095c018800f0c3a0a9c1588ccd015a026466d8031001e000403284890279061e001818717e600846958cdb056634cc36a819799b6095c018800f055e0b2c1df882f04b620440c8418799b62fcc0108d2b04ae00c40078c0b030e34cc30386d50c3e0b2c417882b1186228c0cb8d25082e122c23e90ea832f336c12b8031001e1b54165882f1022000423880e903271ebc0c8c205193d061e5f980210276000a0b7c0a70279053666d8031001e3334056813d81ea1fbc6e6413b99b634ac12b8031001e064404ccc9f10420812010c0030002185c2f982430006185c5f98099004204ec91781398272000a09dccdb1a66349436b80010be6185c605848b02022b1c6b286468043185c0108c0b245e04e613182af077d008604c8d33000217cc30b8cdb0062003c08080210c8d040613183bf054603a666d8031001e43846664099800202646fb4003997e2fcc0018cdb027208f4018800f00021b8c3788d3300663492001ccbf17e6000c699860b0202336a073c47701d1000e65f800317e6336c07381399a561824080411f882e0b3486d80d4820308f402b80ef8062003c076cdcf044d039e66d823d00ae00c400780011bb2101c78780d580024ab403c8c01005a250464f4037847a00c400780219e1e0392001c00304622fcc65f80570062003c0008cdb01aa34940198d33004234ac13986df082e00dc1668c0106f620ba010c0010c22197c010810f0d9103560018231197e2fcc06a8d2b19b600c40078dcf1151035666d800101aa34cc91d8db9105600c400780e719b503a608784e881cf08c416140d58cbe125430880210d91000e018800f197e08c46058cdb17e6035469286211a5600cc69980011806000a019c6d701d1000e32f80210c221b243218489080e0b0c417882b0fbe1fbc75e80030065039620384271d7a00bc68e40d59816035465f8cdb17e60004601823100ae00c400780e50c22190c20384271a3a00bc78b40e5981632fc66d8057000234cc15d82bf24763f3c40e8c010fe602ea06accbf19b62fcc11880011a5609cc01b8c01019a0bcc3d78471258d0336018800f06623332065c10f09c9031615783c2816318740fe86c702dd02be36382b5044102a65bc800f153d0216363801903fe0802038cb75001e2a6a010c39b07860efc3638019229e17cc1098ea3126e05c42ec802106ed019632f81fb0bfe0882025c1792595010e1e783d103a500f61a48074806f406c7f089408003000401b82a70086000401e803704b603340218001007a097c6958d331a62194401b86f70bbe336c36d81390062003c4ac895b12ba097c6958d330c0e09741188cdb03fa187c165860504560a8c41790931a2a22ec5be83910e02386c5a2403d800200dc1538001008600dc025803d19b634c469986d1010a01940388ad519b61b4415182831a2a0e445584071800200dc09c803700020a8c6988001006e010c66d8d330da200c4007804b00ca0a4460082c9105a229c41587ef105e20e40548d1d1b6e013c0538085007a34541df834319020c3c18183591a6a30e467585e7066a06f417b92e30722118c5d68a4301e601c42cc406599b600c400782a51b3a302c68e80a91802039405c9127224a019469585c10c3e273464740a98bd21b447d68dbd0591) (ReplayFast.packedGroup 6 0x268a09fc2870ea619cc34d8ea10f52061435582d681b7000c008800f1e0a2e02056ca23015a286c3b884b50769032e007800315dd00862af8e7480230dfc001c0110b2e00841cc816700ba000c3dc8ea920061a544378bd30e4a0c4c1888307205e40a462281ff050e036c71d929f23e61bec30b927b01960afa001c0110042000c4f3805da432059c1cc81e3031e06fa010c0110006003c58887b91fea4c0a001c01100060e5491a816700420d5c984805d0a5248a42ac9220804304fc001805d05fe0e548fd8283002206d48508fdf03a627a409f8e190a76000c02e82ff059e14a43b08011072a06d40cf90a102ce48d445787fd115621044d4834f02da1cf40c4833d11ce008411e927b19a104fe00181b52142260a02ec1cb0007004417585970732059c09f89270f663b2c8ad86bf1c8211443ad875d12ca1d0491782b9233a1a1c67086fb00ba000a09fc01102ce04fc0cb853b0ece0f1c5ad92091156388c39e878b0d5626fc1cc8167068e041480c812503ae0afc65b8224832f04ec00e81251c3222ac711815782ae27a209fca17027e0d0c60a8144824b078c1cc9019024a42820c7c099020a037410a854f025504fe1cc92671305028e3d9839d21610046051813f148200444f1418584560a9c14e40a3827e0e74205818f032e0d44008818506ae08344f380a3137d061609f818f032e00441a889bf027e063c008839d0816386445787fd0a7626a44f3834f02761e640b6818905fa275c0c2802080230e7480c90a12432078c0eb92670a4605ac2af81d50e220d0c0088ee7018e0bf20cbc13f073a064e4d883471d89063e09f839d037a063c4c1813f073a4064850921903c614b40bd856b03aa1ea410a910f188e27e20c7c13f073a069a09fc597027e064c0cb8e19031e22ac711820b038a4bdc0eb89bd1e062792105c399068e278a0e2cec513c5065e2cb819713c506fe1cc90b08327165c09f8193031e075c4f48597027e064c0e2818f03ae15dc0df41938b2e064a075c58301d5018e1ae80628087010c83642078052377a069c25701a50816088844482cf176c0b342038b0a0942100c2450439011690d804481f7059c07d41f9848a08620fbc23f10c906fe97b81be83af0e64850901924ce157c291816b0686235c74f81411caa00720e2c399038a075c1a389e883af3b144f4418f8e221cac0c741c5838a072e0da90a1136107161cc81cb068e07120e5cec50389064e0cb89e9027e0e640c981cb050621148fd87bf077e074e1a18307060a0c0c0b68e9f05320a6c4d1801c839f043c00c8f968397065c0e2c577037f14ec0b789be8327065c09f8e191156388c0078193036a2c443a388ed135a3fd4820419f8ec63f120c9cf05135504fe520819f0aee06fc97b8a4713060e640f190a12032157c291813e8257010c0959060827f041439e8923142e064c0638751072204fc47a41bf8732069e0d381bd868e260a0d3cec51305067e4c181978732078c0c84193894612d409480e1145906463df83c2831f134c00e418d8d560bba0c3c4ef028e06ac4498409030505ce5b58b47170212ac7e6416f9c4a3c0a0b4c69701c213641544109899a3e5408491750256100c04f414d801e29aa09ec4b1106d04ee2998147027335bc90441358a662d7a092c55f0a46031a08fc4b7095e28647428a1c814302840d78e5a81471d2c0d785771c3222ac4568849100a384c79190071e4a1dc40a080c90e22028a080c4d926ad03d6277857b113103ce2bf8cc481df041c311852b03b103b60078b6681d71d2c0d7889a81d335d48fa86fe81cf003c54340e5801e29f206acaa1001e2dfa067c00f058503363a88372818b16547db40b18a1e1202057c0731c1d02b61a08a2281333cac6b64097812e139a03dcf6b06c62d8a03bc3a5020a04d40b480dd0881019600789f280c33a2c95e885680b70d8c53e4037801e2a82019c00f25f22a82018c1d1031900864e88073130500060108cdb00062fcc018800f000200cc65f82b31a6600dc69582570daa2aea01bc001004200cc1e08cbe8067000c018800f00422fcc66d823d133e2ae455d8001006634942578109156d00ce018800f0436267a000c02119b6000c5f98031001e000460580550066016c695825715761b54699865f054e187401b85ff128202c460086c9091205ba02dc033004237dc000403397e6302c02a8cdb0062003c65f823d006601dc695403397e6336c65f823d0042000475180608043008402d8d2519b634ac36f80030151008601082310066097c1318cfb054a327c66d800317e600c40079311104200b400081f30406347c68e82f91a6a11e4111403380b63494010823119b6000c5f98031001e32fc0198d3315de05cc02b8031001e000416180ed105e20ac2da85b91022369c86790ad193e0a5c600405b8042336c0018031001e016c1598d3300ca34ac36a821b13890196010805b054a016c12f80210002000c018800f26220454073405b8462336c5f98cbf00ae016c695860901dd016e5f98cbf00ae000460180210462336c0018031001e019402d8d3280cb197c3088495055a1b2415a80af00ca241408a93108043336c0018bf30062003c00080211a5601ec69286df082e2dcc4e28b61024e10ec23c83e716ca0fec8c7407b804234ac66d8bf3181601541188031001e)) (q (ReplayFast.packedGroup 6 0x8c1ab80c122c60282011c099019202741a1802315b1032600480991565030603180c106ba05c40048a6b13e6458c4238aa2818302644c240118012004205ac53b153502b600180908133018c06f800900c6266404e80a106b226fc1a183b7077627a44c1890d1222055c1c8816d013223ec66b821510863264119833e8143165c048409da2c6018a040c00906862d540118bb080c702844f0402387220512004d2f7015a0e4c0e68567050641dc1be8023015a036c141839306fa02741818299010202b40e680c905b60a6c00480b505b2032c32f81cf021e10048db86c8804707bc72580c1194e018c16c830301f2008c14c829b248e45f432f861d02061b22031c0ad07260a0c83b8e4b03de02dc1be808106ca13dc2a390ab00c616b408a8c21250e46c47a740db8f7a037a065c28304ea467c8db8401045902766ee809c80130af400486911c75002615e82b70c3a197c46f910f0d9212f4004406386b20af415b861d00c6443c9738d731f4103268b180ac81830e5c3da83c2815b02b40da90a113c102b60da90a10143000c4cc409d81020d92044cad10006294a040c1b5010242844cc408180060d5c1a8809080df1364624869725d2083437f8af307be4b3a021c54107be042a00bc6291d65000e0068003001e004444789c68023004400683e08023004400681ec8023000c00b801109be0034007895f0101005e001817503ba00441b5800d0aee003c021808900de005c00c895f16c6418429c838908a605ca037c54303ba05d4007815d12be25840d192cd0101010e006800f026a000c5b1804316ce12c484888ab1c463c0c2298b8080870034007895f000603ec008c00d001e00444e340218e821cfc6aa8753182e32243cd831a8023000c2298011001a000c2bb8597001e1f1c5bc8b810ea20c0482e873d07222c946118b6305ea0082008c003001a165c28c84530f890036008800303be05d4006839d11fa157c8a78ddd16b225544ab8043163218ec0ad801c8087077c8a440118006077c006809d06b24ae447e85690362157c0ce8e30801b003400185b30006377402180a103be05d45ac89551632255c31d801d00220c749b2404380060284037800d03be05d40b393650abe26dc021801d230a004482e89788143000c0ef835905cd00461cc8098801b0e640018ddd001a01bc1aa81df02ea3dc479581d90abe03c4087810d0032459499c9185003a004407e8382813b000c0ef82e6801b01bc00181df02ea0d642bc801d001a48740ef83991e560282006c0c100de000c0ef817506b215e400e83591bba077c0ba8399209e043479580ad034a152404e800d008245b2060c00303be05d41ac8579003a01bc0d08153015b0564050d04f021e03c40e789131212124c483406fa562000a008c9c1137a124c4dd400380de487c0018011136d01be00889828087052c3ff4011808600440018d43117a00441bf404380060fe4008c043243e078c98d801103c601b40508003002206e4021914f167a2cec8a7853b015a2c6459781af00dd02860088003008638640f1839d01de006422b88ad100a2c6409280a0815b2cd45988b170f322caa021c1e3263600440f1806d008501be07985110f31010e00c800300220e748a7804303c63cac1708125003a059439990a702960bc46158c3b0646309a021c00314110046021853b1c3222bc3fe8fe9000600441fc404386fe0046008921f000602b40088e19115e1ff44568633115614ec0f180170032007c2c88399020a486480c931b024a01bc095816b003a137c39e8f05030e2c52008c003015a078c00b801900860e64082921926360494095801d09be13640a580111e8e284200bc4cd018214ac0bc80168183041c71683388087078c001857714164c6c02140ad815a14ec0648e19115e1ff47f4800307f102b606480030b2e003c5018a25143e417450680c10a5602b497b8aee815b003c2bb8a230e8e02b408f8623252228741b488aa819303240f180030732406429180cb08fe0492065d0a7077903261d881be80df2d0458d8953024a04ec00e40438e7a078c90c8399020a04ac2518917140204941c8875125fa0072008ca05145641745074003819601bc97b80cb00de0d440088e19115e1ff429d806f0196000c2cb800f008607c4064839f0182059c19d8529050645ac91a852302d605ec04c85010ec2043c10a831f0b7a1a1c14c822b0c2e0814845843d07d213945f78bcd03122f2c12a8ab48193165c001804303e21f14635404380de032c001859700860e7c060810502ce0cec2948283246a05ec3b082bd22fa1dcc71d404380de06d406580030b2e0e7c060931b020a0a0c8fd92350a4e05ec92382bd221e08ac8c68d8101ba0484021406f8006003c5a3800303da036c09c87530022386445888d90a7606bc06580030b2e003c4af896100de1cac2c682411d7632245bc8b67096a0614064820d031d03260078367157a240c79a406f801e05b44b0895f0ea6386445888d9115e1ff44568633100a14ec0e884d3028e06ac0e08e9f0e22141c0c180c90686322455e806f237a03b4106869508c209bc14c8b79054604fa09cc0030022032c06a8e19115a384c45588490a7606bc2bb874b244a04e479280c90ee205043888673237a0d9c11b418f85320e94142833b209204fa0c2c0c911aa) (ReplayFast.packedGroup 6 0x2dac29a83f709de4d540628b468067008c059858713d2392c5c040238166003c5518065004600ca032c0d901ca003c03290ab1331019606c806501cb02cc0118277144103660f3900a818f03945b140bd951a003c0048b6a81670ba429087b11c81003600680fc813f03ec074409583da2662037c057102e48ea02fca7300062dd2020c00f14a5009e15681288037039c5b34013801e2662006c00900161f042c7800d1ed61f1a006c00d00161f1c0658124801b002c6d492730f8d002e0fd84d9020a0024076810d017a032402081e5024e006c005801304d6031c00686ff0f3e1f0a005c01b020a13640648127017a07740f281030082043400481fb1b6e009c0058da9018e01bc1d287c2804f03b4064807301e2041426c80c902060f7c08380ed00e6010408681fb0556031a00dc4d901da032416f8105024e010408181fb0b1e009c1b680b30ac2113400d8db71d761e140838da9016a186402f401b821a07ec08284d9008203b401380c70192049c13582dd055601ca009c4d903f6004c00d80d901fe027c093858b012901060238041024d025604a8da8804b178c20a8200803323ec4218024801b003400c41258906006208fc845003101be03780188043008400c4115a37a0062086c1690031040608080188217053c00c40bd817a006201fc03f003104262948018820f25dc00c4103a5d2006207ecc49003103ee107801881f30a4400c40f5850e0062078c285003103be106801881db1a5c00c40e985420062070c69b0031037e108801881af035c00c40dd81ba006206dcc890031032e34e80188193038400c408ba5ee0062012c38f1dfd007e0ba835b0116069400f8153039e4c3c012407fa22a0822010c07f0041031e03f819880a301fc02840c180fe031a05bc07f209102d603f91f2816701fc30a40b180fe3c22057c07f1d4d02b603f8ea0815701fc72f40a380fe1772012c07f004902867118080813f01fc058409d8d2a006204dc53b06a6322a04cc05d0012257a046c29b003102265928087801e2992040ca6b1e062a8a03fc07f0012258203fc00f12610026004801880ef14e441b4073853e006200ec38b05a20eb442a885b10923934039859c8033007400c8a61001e2bbc0489163161500760018a608033298400c8003161500667438a61001e2bbc4a489471296006400e8ff5098601dc57689b118d61ed4589839100fe317c4ff83b711d501fe0a3874b035e14d427785830b2a3c0c18a839111f20b5442586331c2603d40668f250ee2194c059871702be031203bc00f15de0e540c940199d0e29840078aef0b0a01fc576808113fe01dc2d784c30032026c5898b0f0e8e0d8c0878b048103003c6ee8aee80ff003c5778e87254a388c781807719262c4a03bc1e715dd01ce2a6854b06e1007600e8aef001e296a02fc425085a14ba02ec00f125d01160a68b46804f0364227836c801b13642a84009801a00241e5402389aa14fc8fe401f810e05da006c01f133200344f0401f83ce002417340198f7a0722008c67b0f5100260048023015602dc008800312e60492008c009004602ac49881248013008c00880b7003a07bc00483430032294c5598027215e16243dd801f038627e4326905915a62b14560883b1591009e0d784ef03de02dc62a8045158a01740d487bd09c24c144fc80e918c62b040a380271ec501765628ad715a619e463392c518ca1b7c0798c6309962b22022c04509ae133c3258ad318c61b7c63240198046004405b801d00ba026400c80db1ad601fc1ac81ef00ee017c8b19303028e0edc044808117662e2c039828a8103219c0404077828e06bc0f789630c9a133c1db87b50ab63d4c0448081176e01dc5cd4081828e06bc2778081176a03cc5ce408997262e54040c74b072207a41878c2e80ff0d640f780b700fe1ef40ca84e1260a28b40748a291a2e0424518407f86b207bc5208081148a16243dd81c3229e193482c8a2d148e28a451887510d5a01fa040c359148207bc05b80810c9628a402f8629145a19e41ea8d2723ea3462040c1ef12c6133c3da8a2d11e6291a02fc4d701c204a4096805f013e085420082a5188d01de3a883e4803302641ac805d0046004405b801d03de27cc0b680190b121eec0e1914f0c9a41645438aa314fa2a3439e841c803327cc0b680b7003a07bc00c87bd032a4c141e18a8714fa0e6c551873d083a0424546401995421d2c05b801d0a6e13bc0f78a9f00322a8c06283f526a6192c53e862906c62a342658f311e922a1c7a88d3880bb008c00880b7003a07bc004834301320d645358a17028e05b40408b5700ba2d642c481c30c9a01da040c1ef032a4c1403bcb4d015e2d2a02ec009068607bc8b183c716b605b40a39353169602bc1b18b4d169e135c07091a4803307bc82a401180220064040401180222a6c011805d003e006404c83590012078c53589f3016a2a8c1cc8a9f1e0623fc726908d126224bc54390610d3a128202ec0190046017403b80ad00330224011808d073a078c03692192142406400c81490ad614b410a80dd0f520a641538c46811b008c229836480ef008c04c807700bb078c02e40779536294c011809906b227cc0f180a3126224bc54f814900da049403b8a8d003a02342578a7d1fb221cc1af409986ca4ac4011405d873201740c8402380c6))) (q (q (ReplayFast.packedGroup 6 0xa600a802701f600a2015c3a10c620d346034029802a34b466c8005181203e48718cc8804f002c05240158016005465d8027014a349c66c80151976009c633802917e2095c004800b054e0ac40398d110242348436f802b075233dc12d828e8057349c00a8cbb18ce00a45f882a700e60484690841719b21b7c12b80090016012c55d4029823a04a2013c015016632ea00acc67005604845ff812317e200a466c823d000a3024053807301d2005402c800b005e3af403a840702fa08e413480ef013e33dc0bf8c33004e0b0c41585bb025e0582017c7dd0fc21f9c41880cf040d00ae00a8005001600ac09380e904d6066a015cd21002a00146048cd9023a2fc411e80c901a200bc64d80f90bf2332445c87db105601f475e82c3005630cc438834d19ed00be11e8059005a01e43ed87dd1b72203c61a4015800a302466c8d270f9608fc6dc882b002a01cc6338121005d00566338d27002a2fc466c800518121f2c6dc882b047e048c017cd210dbe0b1a013c3a90556344200accd9000a30243e5881d0fe601646338015004b02ec5ff4015800a30243e5881f114a08fc30481211a4207e436f8417186604cc3178c9b0bc240b46974005802a319c0898073022e2fc45ff802901d2348466c8027004a36ac22b82a5197608f41568d2d0dae0012012cbff1a42346c240841108c2009453a402798ce045c5f8811317fe00a40398cd9080e0a941568cbb1a5a08f40374025801e00245ae400b99b2009c5f8800b1a3600e46908411005e009401d8c09024e011c01e8d30808f2fc402a8d1b1a4210440178d270df2095c75e82a70fb633243f78084807b01543748d2d0916011c75e87db0fde03da01dc039004e009407e803c8073002c68d802717e202e46988d270dda336469680d31812005608d8c668017009c5f880150072009401d800b009201ac034805300ae326c083808c80af36ac7c78103092d014e05f803880930124887822f0df216fc26f83ee802b009401d910b017200e40248d3119b21ba46968d21004e2fc401281fd007600540298067046a30242458ac9008f092464d80f925be332201cc027004a00e401ec0f100e500e600584df1b5603a2013c027006b048c6334027804e445c0124027804a0a9c17d8072804b002c65d802517e2009c68d89cb1a4e336411f86090d9644b40444027997600d4693802517e2336401c8c090222045c08c802700e500e62f186cb03ed00d665d86cb006a326c66c823321e207ca01ac0b9197600945f8803b0016336401a82fb17fd001e17583c906060c3c01e8ce7186604c401c87d5000e20c43fb82c9001e054201ac009256e34841e986cb08c200d469886e91a5a001411d8cf718fa00f45c78c1f06cd001685e82c7000a483c417403d98fa0c3c0c08d2e804b009411e8cd8804b00ec0058047007a101c0128d1b1b56015c69384171a4201fe05f80e880af002c6d592dd01d1009636580250822349c05c8d20808f00bc016802b1a36326c61986051b6e473c18492a6807b015c01d86cb00f21f8c452803d1a4e00946e382011a36326c2f0804f1b6e34bc188830b254d00f666c806f008d00ee005823119b200f464d80e901ae349c31e864101723dec6908d1b0be200ec06f8bf10822319c0898c0900aa3af403f87db0fba36e443183db09f2038c1318cbb2476011a071c2eb19ee45347f5816281bf00f409640d7807a03a417d8bf1007a326c0168cd904621b2c8788f3881731bd4698403d99b21b2c01e8bf104ba09ac65d8d2721760226604811718cd00f6077808901be027c66c823100161b2c01e82cd105e230c0718d27025634c201ec03d17fe037c04f8cd90016035c67b826904b6349c65d80b906e9035e077808901be08c436583531a6204ac69380b9074100f666c82310d9603bc01e808905f62fc406b8cf706a6319c6988121025634841468d2681af08c4134825b1a4e32ec30480571b5d02de17d8bf08097349c66c823105964d1441740479a5a1ba4698403d8016012c66c82310d960b34077882f01121f7c023864104d6097c13492dd17e232ec67b8d1b00ae00bc01e404799b21b2c11882cd105e230c02580d701be011c0058d27016e2fc4071c6310173101c20a83ef1a3502de1998c6680973364071823100161b2c64d808d01d202e409a8d270bca3cec0168bf1016e0444199804a826b03a464d8cd90462002c365863d0c823dec68d85f1111503f60898c668017002c07e4107805a34843658d270df2105c2f28201020d04b617d80e882571ba4134825f1a5a33dc65d83451dd904a61538072821b02946934107854e32ea081c5211f5103fe26e84d707dd03ee66c8d270daa34b2013c0270df103c6152812681db14ec4f940e789a200fe2a0803f07be18d421b40a584be029206ec2ed1525027e06e809e81cb02a406386290081038e0fd81ff0119007e0f08547003d02b63d691a08083010455e40ab815619c405687a081b32a8c0018bb0818b021c531408980120222059c2a7011901962fd8050807f0f7c7298c4307c61c8c22680a2806f15cc9834025805e0092018c0310376004a018c031001e038c4cc4031801e00c44f940338a7e161401184e10de6136c126803e80634be43db80368047008c01880d9138d00c62c38e4b0066008c032817d1ed649cc43380c70062) (ReplayFast.packedGroup 6 0x9400d800101aa15d4001803b001e0e2c0068aa30f86020463888f91096018c1808105035a06c40d98c0b019a02bc0618bf2801b000c22980628007002402f80090002035400d8007008a003c7e989f28003006c0018009001a02a400d8007008a0094539801500021f1c01783a5151a12bc00e80371a8a168400c80dd01da37ec008815500410076031800914e6001c022838b0012003400087c708a627cc45b885d1c7a29ca000c009002a00340128001021600bc71f805101c23fe45ed91a117aa10e2000c009002a0074539800d0036001c5518001003e142c04080dd1c4614cc0148062803f002400d8007008a03b40b74001801229cc0228aa3071a006c043809b0002266404989f2803b002400d85710ae6037400c801d1ca50056004800d003600fc3e38aa3002a15c42b980dd0032032c3bf801d8e56007200ac009000e0114054802b096e29cc3a88076801b002400d8007008a00543d5805f01b21d4400f80dd0ae214cc0068019004e04f40154027804e006a006c0150f56003200fc02d003e00aa016c009002a1eac00d802501ce0064013c5730006131454684a7250a001c050401f8012001c02280150f5603643a8805f003614e400680190ae604f2006c00d00c50056004809d004a1dfc00a86b50d7602d400ec01b000e000c9598c8719d500560048025002a027437d84a301b20074015801f00320404031401f8012006c29c8007008a1d4402f8573106d007626f80628037002403840198012006a00ac09d0d7e39c4058904d002a1d042ad8ff9014603d405540078012001c01e89c6802f42ac54381eb0a8e3b7c2d6802b099633b45464007873e003c01a8aa3000e3b544f9808b023e2a841678018800f0024007803515460e3c1cf808b0f863452002c009006629cc004800700662dfc0048039035e0104019801d0056160c00282fd09de14d400b92c3015228845928147003e1c444e3886716d60c842c984ad0b0e135c618802711d223c4075880910fa110c0e38fdb0355009e004874b0ee219cc0648125022a36a402683670631007e27f8f24802f0024015801d0082001417e853500724b0c0f0803301522c9400f8017004d007e0048025003d00160048033138e0024021803316ce00740f280470086161429f8041000e19e40028203245a1a7c2ea802c808f002402080a88087002400e803324e6271a020c033003a00ac3d884c900122dac004802316ce00242528d0f1a4900fe004803314e500b600e81c90b0a14fc00383a5018200b200ec0090066017a003c009000e1d9c00e805e800f4a8c00385fb0f5a0264028403da6aa00ee004805e8073002401d402f821e00ba019c0330072018a01dc035008900e6004800f00662a6c00e876708a627cc7e99183008900ce0198012806b1d7c0844033801200cc9aa80448067114c004800f13e600744338a8d00560e2c1a684490f6202a42568d0d09ae0184543401d8012003c00e8025154200cc54d401d8012003c015801d008a2a840da87d90012165c1d1803501523104455818b096e06d43af8a8d07ee00e42c7803b0ada110c2468083091d00ee00485270a4a076c39c85d080730024546803501521d7c5438143083637c454940359c4225f454386ab0d7a06da00ec00f1542002401585971e0e02a462088af004a0e9429c800f07160074062801100c60024543802b015212dc2cb83a50a721644229810513e600bc0b68a8d09c60fdc09b8bc9031a225200ec345003900ce95185890f5a0194056402f979e1f643638bba805b002429f86a900661f04036809703a900ae00480c68033387c1a6816d003100a600488ab005202a426f800f153600949048d450b3a035406e8573007e2a1a014c00f153600248468a870b4235142ce84af01ba15bc0218a8c804f00240204021801203141708afa80231d4c06d87250e520084008402580ba257a00ac75b011d002e0048094800f162405640058012025400a8d2d19b2001c07480050dae009a002c00701d2023400a8d2d19b20014604800b004a04b45f8802900fe34842458009005a00ac5b491e124ea03445b0402d804a08c400a8d2d19b200146048cbb0c1644b2015c2a304c61082014c007193600940968bf1005a08c407480151a5a33640028c091a4e17943008417004f02fc6904025800e03a464d80151a5a33640028c0900160094693824b00fe34842458ac723c2127c24e9275157e147c2ad8ac3082e12c45f88bab023a16b2012c00701d2005401282fb17e202fc69680051812002c690848b158e478493a80d1157d009600380e91936336412480b6800f00146048cd9002a34b4005802719760aec0fa8059004a08c411e823b047e2fc467b8d27256e03e45ff80a70052001c1698d1a80531b5c8e58d20804b00146048059002a34b4874881d0fe603e400280251811009e0058029005e00d40138029005e01cc1518d11000a302466c80151a5a002c5df8bc104b6097c12e8cf71a4e2fc409380d309460cb4195802b1a361064206804f0c0a03fc4498eaf175500d6004828e805f0054005802e805300540058029005f029407d40298462002c01484911a4e00240724029802a3364002800b23c200a401a8bf104ae0432014c0151a5a0014604800b1a42122c0048b69001e2a2a013ccd9004e349c0148257016d)) (q (ReplayFast.packedGroup 3 0x1d44005800d015200040018589002a02f47b5805a802b002c433800080230024005800d0152000400185890b2e001c0228a73170206bc04887510022288400a886701790056004875100f500460048589215607ac285801904f2482c06e84cb09de0c3405e400d80060004777800a800700240008007008a03543a5800314e62e040d7800d0f82008c00c89c710ce3bac5b583e501b90036004800d0032000c06a8a73000e01140008bc3002202a40dd89c6802300240d780f316d6219c4e3400d8012000c00091af138d000e0078001133200240078aa301aa219c0188a8d01521f0449e91af003100060048007008a) (ReplayFast.packedGroup 2 0x12001c4e38001000600141d281e5020a13748b440078006000400980070abe0e940f283d6800f000c0008f6b0065000e0048001000e01140018589001a02a40058011001e2a8c1c68015002e27ca00ac009000e0114008800f1546))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29194 : (runProg 6 (evenMask 217) (s29194,get4 s29194 0) p29194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h60 h64 h78 h79 h87 h88 h91 h94 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29194 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4980,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1827 107),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2556 113)⟩,⟨⟨Z172,Z3683,Z172,Z172⟩,⟨(R Z1068 u23 23),(R Z5166 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1992,(R Z7424 u88 88),Z1992,Z1992⟩,(R Z2759 u22 22)⟩,⟨⟨(R u87 Z332 87),Z3886,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1330 u30 30),(R Z5489 u22 22),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2197,Z7756,Z2197,Z2197⟩,Z2893⟩,⟨⟨(R Z586 u16 16),(R Z4745 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1515 u94 94),(R (R Z5787 u60 60) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 Z2338 45),(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R (R Z5018 u60 60) u124 124),Z933,Z933⟩,⟨Z1863,(R Z7236 u88 88),Z1863,Z1863⟩,(R u113 Z2617 113)⟩,⟨⟨Z192,Z3735,Z192,Z192⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (R Z5190 u60 60) u78 78) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2048 u111 111),(R Z7482 u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2782⟩,⟨⟨Z394,(R (R Z4111 u60 60) u124 124),Z394,Z394⟩,⟨(R Z1359 u94 94),Z5611,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z7783 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2972 u60 60)⟩,⟨⟨Z612,(R Z4791 u8 8),Z612,Z612⟩,⟨(R u87 Z1613 87),(R (R Z5854 u60 60) u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R (R Z2460 u16 16) u64 64),(R Z3258 u111 111)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R (R Z5051 u60 60) u124 124),Z997,Z997⟩,⟨Z1889,(R Z7277 u64 64),Z1889,Z1889⟩,Z2673⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1219,(R (R Z5387 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2079,(R Z7560 u64 64),Z2079,Z2079⟩,(R u87 Z2823 87)⟩,⟨⟨Z459,(R Z4326 u22 22),Z459,Z459⟩,⟨(R u27 Z1386 27),Z5652,(R u27 Z1386 27),(R u27 Z1386 27)⟩,(R u107 Z2270 107),(R u107 Z3042 107)⟩,⟨⟨(R Z693 u16 16),(R Z4858 u8 8),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1674 u94 94),(R (R Z6587 u30 30) u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u113 Z2507 113),(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),Z1023,Z1023⟩,⟨Z1956,(R (R (R Z7363 u16 16) u30 30) u94 94),Z1956,Z1956⟩,(R u113 Z2712 113)⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R Z1301 u91 91),(R Z5437 u22 22),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2095,Z7695,Z2095,Z2095⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z506 u78 78),(R (R Z4580 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5757,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u109 Z2322 109),(R u109 Z3150 109)⟩,⟨⟨(R u79 Z810 79),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1770,(R Z6819 u88 88),Z1770,Z1770⟩,(R u49 Z2524 49),Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,(R (R Z4988 u60 60) u124 124),Z907,Z907⟩,⟨Z1841,(R (R Z7141 u30 30) u94 94),Z1841,Z1841⟩,(R u49 Z2579 49)⟩,⟨⟨Z178,Z3708,Z178,Z178⟩,⟨Z1077,(R Z5173 u78 78),Z1077,Z1077⟩,⟨Z1996,(R (R Z7435 u30 30) u94 94),Z1996,Z1996⟩,Z2768⟩,⟨⟨(R u87 Z336 87),(R Z4034 u8 8),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1341,(R Z5498 u22 22),Z1341,Z1341⟩,⟨Z2203,(R Z7768 u64 64),Z2203,Z2203⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z590 u16 16),(R (R Z4755 u8 8) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1572,(R (R Z5811 u60 60) u124 124),Z1572,Z1572⟩,(R u109 Z2358 109),Z3211⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z968 87),(R (R Z5026 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1876,(R (R Z7248 u30 30) u94 94),Z1876,Z1876⟩,Z2647⟩,⟨⟨(R u1 Z200 1),Z3756,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1188 87),Z5343,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2052,(R (R (R Z7503 u30 30) u88 88) u94 94),Z2052,Z2052⟩,Z2786⟩,⟨⟨(R Z403 u88 88),(R Z4170 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u27 Z1365 27),(R (R Z5622 u60 60) u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2238 107),(R (R Z7788 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2990⟩,⟨⟨Z616,(R (R (R Z4796 u8 8) u60 60) u124 124),Z616,Z616⟩,⟨Z1630,Z5862,Z1630,Z1630⟩,Z2481,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,(R Z5078 u78 78),Z1001,Z1001⟩,⟨Z1913,(R Z7300 u16 16),Z1913,Z1913⟩,(R Z2678 u124 124)⟩,⟨⟨Z247,Z3810,Z247,Z247⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R Z5400 u60 60) u124 124),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2083,(R (R Z7601 u30 30) u94 94),Z2083,Z2083⟩,Z2834⟩,⟨⟨Z475,(R (R (R Z4358 u22 22) u60 60) u124 124),Z475,Z475⟩,⟨(R u27 Z1416 27),Z5715,(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u107 Z2277 107),(R u45 Z3111 45)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4868 u8 8),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6605,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2511 113),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1030,(R Z5143 u78 78),Z1030,Z1030⟩,⟨Z1965,(R (R (R Z7368 u16 16) u30 30) u94 94),Z1965,Z1965⟩,(R u113 Z2719 113)⟩,⟨⟨Z296,Z3873,Z296,Z296⟩,⟨(R Z1306 u91 91),(R Z5442 u22 22),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2099,(R (R Z7703 u30 30) u94 94),Z2099,Z2099⟩,Z2871⟩,⟨⟨(R Z511 u78 78),(R (R Z4682 u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1465 u124 124),Z5770,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u109 Z2326 109),Z3163⟩,⟨⟨Z820,(R (R (R Z4902 u8 8) u60 60) u124 124),Z820,Z820⟩,⟨Z1777,Z6843,Z1777,Z1777⟩,(R u49 Z2528 49),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z5004,Z922,Z922⟩,⟨Z1850,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1850,Z1850⟩,(R u113 Z2602 113)⟩,⟨⟨Z184,Z3715,Z184,Z184⟩,⟨Z1127,(R Z5179 u78 78),Z1127,Z1127⟩,⟨Z2020,Z7447,Z2020,Z2020⟩,Z2773⟩,⟨⟨Z380,(R (R (R Z4040 u8 8) u60 60) u124 124),Z380,Z380⟩,⟨Z1348,(R (R (R Z5506 u22 22) u60 60) u124 124),Z1348,Z1348⟩,⟨(R u43 Z2210 43),(R (R Z7772 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2946⟩,⟨⟨Z596,(R (R Z4760 u8 8) u78 78),Z596,Z596⟩,⟨(R u27 Z1585 27),(R (R Z5829 u60 60) u124 124),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u45 (R u43 Z2383 43) 45),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R (R Z5039 u60 60) u124 124),Z989,Z989⟩,⟨Z1881,(R (R Z7259 u30 30) u94 94),Z1881,Z1881⟩,(R Z2653 u60 60)⟩,⟨⟨(R u1 Z211 1),Z3761,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1192 87),Z5369,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2060,Z7525,Z2060,Z2060⟩,(R Z2810 u23 23)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1369 27),Z5634,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2242,(R (R (R Z7793 u30 30) u64 64) u94 94),Z2242,Z2242⟩,(R Z2994 u124 124)⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (R (R (R Z4810 u8 8) u22 22) u60 60) u124 124),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5867 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R Z2485 u111 111),Z3298⟩⟩,⟨⟨⟨Z87,Z3596,Z87,Z87⟩,⟨Z1005,(R Z5084 u78 78),Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R (R Z7319 u16 16) u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2682 49)⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3817,(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R u27 Z1255 27),(R (R Z5409 u60 60) u124 124),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2087,(R Z7647 u88 88),Z2087,Z2087⟩,Z2844⟩,⟨⟨Z484,(R (R Z4460 u60 60) u124 124),Z484,Z484⟩,⟨Z1424,Z5739,Z1424,Z1424⟩,(R u45 Z2307 45),(R u45 Z3121 45)⟩,⟨⟨(R u79 Z762 79),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u79 Z762 79),(R u79 Z762 79)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6778 u16 16) u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2515 113),Z3322⟩⟩,⟨⟨⟨Z149,Z3654,Z149,Z149⟩,⟨(R Z1037 u88 88),(R Z5152 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1981,(R Z7384 u16 16),Z1981,Z1981⟩,Z2731⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨Z1311,(R Z5473 u22 22),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7733 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2878⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4698 u60 60) u124 124),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1489 u30 30),Z5778,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 Z2330 45),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z829 u78 78),(R Z4916 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1781,(R (R Z6852 u30 30) u94 94),Z1781,Z1781⟩,(R u49 Z2532 49),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z5012,Z928,Z928⟩,⟨Z1857,Z7191,Z1857,Z1857⟩,(R u113 Z2612 113)⟩,⟨⟨Z188,Z3721,Z188,Z188⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5183 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R Z2043 u111 111),(R (R Z7453 u30 30) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2777⟩,⟨⟨Z386,Z4098,Z386,Z386⟩,⟨(R Z1355 u94 94),(R (R Z5605 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2224 43),(R (R Z7777 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2965⟩,⟨⟨Z605,(R (R (R (R Z4765 u8 8) u60 60) u78 78) u124 124),Z605,Z605⟩,⟨(R u87 (R u79 Z1606 79) 87),(R (R Z5844 u60 60) u124 124),(R u87 (R u79 Z1606 79) 87),(R u87 (R u79 Z1606 79) 87)⟩,(R Z2456 u64 64),Z3241⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z5045,Z993,Z993⟩,⟨Z1885,(R (R (R Z7264 u30 30) u64 64) u94 94),Z1885,Z1885⟩,Z2664⟩,⟨⟨(R u65 Z226 65),Z3765,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5377,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R Z2075 u8 8),(R (R Z7532 u30 30) u94 94),(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2819⟩,⟨⟨(R u65 Z440 65),Z4299,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1382 27),(R (R Z5644 u60 60) u124 124),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u43 Z2247 43),Z7818,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u109 Z664 109),(R Z4837 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1661,(R (R (R Z6257 u16 16) u30 30) u94 94),Z1661,Z1661⟩,(R u49 Z2495 49),Z3305⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1009,(R (R Z5094 u22 22) u78 78),Z1009,Z1009⟩,⟨Z1946,(R (R (R Z7344 u16 16) u30 30) u94 94),Z1946,Z1946⟩,(R u49 Z2694 49)⟩,⟨⟨Z277,Z3829,Z277,Z277⟩,⟨Z1286,(R (R Z5416 u60 60) u124 124),Z1286,Z1286⟩,⟨Z2091,(R (R (R Z7656 u30 30) u88 88) u94 94),Z2091,Z2091⟩,Z2852⟩,⟨⟨Z499,Z4573,Z499,Z499⟩,⟨Z1451,(R (R Z5750 u60 60) u124 124),Z1451,Z1451⟩,(R u45 Z2312 45),(R u109 Z3141 109)⟩,⟨⟨(R (R u79 Z775 79) u111 111),(R Z4885 u8 8),(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨Z1754,(R Z6792 u64 64),Z1754,Z1754⟩,(R u113 Z2519 113),Z3339⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3672,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1042,(R Z5160 u78 78),Z1042,Z1042⟩,⟨Z1988,(R Z7399 u88 88),Z1988,Z1988⟩,Z2748⟩,⟨⟨(R u79 Z328 79),Z3882,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1321,(R Z5481 u22 22),Z1321,Z1321⟩,⟨Z2155,(R (R Z7739 u30 30) u94 94),Z2155,Z2155⟩,(R Z2889 u88 88)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R Z4726 u60 60) u124 124),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1506,(R (R Z5783 u60 60) u124 124),Z1506,Z1506⟩,(R u45 Z2334 45),Z3198⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4949 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1792 43),(R Z6880 u64 64),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2552 113),Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z904 u22 22),Z4981,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u107 Z1828 107),(R (R Z7128 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2557 113)⟩,⟨⟨Z173,Z3684,Z173,Z173⟩,⟨(R u87 Z1070 87),(R Z5167 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1993,(R Z7429 u88 88),Z1993,Z1993⟩,Z2762⟩,⟨⟨Z333,(R (R Z3962 u60 60) u124 124),Z333,Z333⟩,⟨Z1335,(R Z5490 u22 22),Z1335,Z1335⟩,⟨Z2198,Z7759,Z2198,Z2198⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4748 u8 8) u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1516 u94 94),(R (R Z5793 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u45 Z2339 45),(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z5019,Z934,Z934⟩,⟨Z1866,Z7238,Z1866,Z1866⟩,Z2626⟩,⟨⟨Z193,Z3737,Z193,Z193⟩,⟨(R u87 Z1185 87),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,(R Z7488 u64 64),Z2049,Z2049⟩,Z2783⟩,⟨⟨Z397,(R (R Z4112 u60 60) u124 124),Z397,Z397⟩,⟨(R u27 Z1361 27),Z5612,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2230 107),(R (R Z7784 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2978⟩,⟨⟨Z613,(R Z4793 u8 8),Z613,Z613⟩,⟨(R u79 Z1614 79),(R (R Z5857 u60 60) u124 124),(R u79 Z1614 79),(R u79 Z1614 79)⟩,Z2475,(R Z3260 u111 111)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,Z5053,Z998,Z998⟩,⟨Z1890,Z7281,Z1890,Z1890⟩,(R Z2675 u124 124)⟩,⟨⟨(R u65 Z237 65),Z3795,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z5393,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2080,(R Z7596 u64 64),Z2080,Z2080⟩,(R u87 Z2828 87)⟩,⟨⟨Z460,(R Z4340 u22 22),Z460,Z460⟩,⟨Z1413,Z5712,Z1413,Z1413⟩,(R u107 Z2272 107),(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4859 u8 8),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1675 u88 88) u94 94),(R (R (R Z6597 u30 30) u64 64) u94 94),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,(R u113 Z2508 113),(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1024,(R Z5117 u78 78),Z1024,Z1024⟩,⟨Z1959,(R (R (R Z7364 u16 16) u30 30) u94 94),Z1959,Z1959⟩,(R u113 Z2713 113)⟩,⟨⟨Z292,Z3861,Z292,Z292⟩,⟨(R Z1302 u91 91),(R Z5438 u22 22),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2096,(R Z7696 u64 64),Z2096,Z2096⟩,Z2867⟩,⟨⟨(R Z507 u78 78),(R (R Z4612 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5758 u60 60) u124 124),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u109 Z2323 109),(R u109 Z3151 109)⟩,⟨⟨(R u79 Z811 79),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1771,(R Z6824 u88 88),Z1771,Z1771⟩,(R u49 Z2525 49),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z908 u22 22),Z4990,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1844,(R (R (R Z7144 u30 30) u64 64) u94 94),Z1844,Z1844⟩,(R u49 Z2588 49)⟩,⟨⟨Z179,Z3710,Z179,Z179⟩,⟨(R u87 Z1082 87),(R Z5174 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2006,Z7442,Z2006,Z2006⟩,Z2769⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R (R Z4037 u8 8) u60 60) u124 124),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1342,(R (R (R Z5500 u22 22) u60 60) u124 124),Z1342,Z1342⟩,⟨Z2204,(R (R Z7769 u30 30) u94 94),Z2204,Z2204⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z591 u16 16),(R (R Z4757 u8 8) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1573 27),(R (R Z5814 u60 60) u124 124),(R u27 Z1573 27),(R u27 Z1573 27)⟩,(R u109 Z2360 109),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z969 87),Z5028,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1877,Z7255,Z1877,Z1877⟩,(R Z2649 u60 60)⟩,⟨⟨(R u1 Z201 1),Z3758,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1189 87),Z5344,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2054,(R Z7507 u88 88),Z2054,Z2054⟩,Z2787⟩,⟨⟨(R Z404 u88 88),(R Z4172 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u27 Z1366 27),Z5625,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2239 107),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2991⟩,⟨⟨Z617,(R (R Z4802 u8 8) u22 22),Z617,Z617⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5863 u60 60) u124 124),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R Z2482 u111 111),Z3292⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,(R Z5080 u78 78),Z1002,Z1002⟩,⟨(R u109 Z1918 109),(R Z7305 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2679 u124 124)⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3811,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R Z5405 u60 60) u124 124),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2084,(R (R Z7603 u30 30) u94 94),Z2084,Z2084⟩,Z2840⟩,⟨⟨Z478,(R (R (R Z4360 u22 22) u60 60) u124 124),Z478,Z478⟩,⟨(R u27 Z1418 27),(R (R Z5722 u60 60) u124 124),(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u45 Z2300 45),(R u45 Z3115 45)⟩,⟨⟨(R u79 Z755 79),(R Z4869 u8 8),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6767 u16 16) u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2512 113),Z3317⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1031,Z1031⟩,⟨Z1967,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z1967,Z1967⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z297 u78 78),Z3874,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1307,(R Z5459 u22 22),Z1307,Z1307⟩,⟨Z2100,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2100,Z2100⟩,Z2872⟩,⟨⟨Z512,(R (R Z4684 u60 60) u124 124),Z512,Z512⟩,⟨Z1466,(R (R Z5771 u60 60) u124 124),Z1466,Z1466⟩,(R u109 Z2327 109),(R Z3179 u64 64)⟩,⟨⟨Z821,(R Z4905 u78 78),Z821,Z821⟩,⟨Z1778,(R Z6847 u64 64),Z1778,Z1778⟩,(R u49 Z2529 49),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z923,Z5006,Z923,Z923⟩,⟨Z1852,(R Z7182 u16 16),Z1852,Z1852⟩,(R u113 Z2603 113)⟩,⟨⟨Z185,Z3716,Z185,Z185⟩,⟨Z1128,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1128,Z1128⟩,⟨Z2021,Z7448,Z2021,Z2021⟩,Z2774⟩,⟨⟨Z381,(R Z4046 u8 8),Z381,Z381⟩,⟨Z1349,(R (R (R Z5507 u22 22) u60 60) u124 124),Z1349,Z1349⟩,⟨(R u43 Z2213 43),(R (R Z7774 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2952⟩,⟨⟨Z599,(R (R Z4761 u8 8) u78 78),Z599,Z599⟩,⟨(R u87 Z1600 87),(R (R Z5835 u60 60) u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3237⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3551,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z5042,Z990,Z990⟩,⟨Z1882,(R (R Z7261 u30 30) u94 94),Z1882,Z1882⟩,(R Z2654 u60 60)⟩,⟨⟨(R u1 Z213 1),Z3762,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1193 87),(R (R Z5370 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2061,Z7526,Z2061,Z2061⟩,Z2815⟩,⟨⟨(R u1 Z423 1),(R Z4183 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u27 Z1371 27),(R (R Z5635 u60 60) u124 124),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2243 43),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z4831 u8 8),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5869 u60 60) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R Z2486 u111 111),Z3299⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z1006,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1006,Z1006⟩,⟨(R u109 Z1931 109),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2687 49)⟩,⟨⟨(R Z272 u22 22),Z3818,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u27 Z1257 27),(R (R Z5412 u60 60) u124 124),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2088,(R Z7648 u88 88),Z2088,Z2088⟩,Z2846⟩,⟨⟨Z488,Z4468,Z488,Z488⟩,⟨Z1425,(R (R Z5740 u60 60) u124 124),Z1425,Z1425⟩,(R u45 Z2309 45),(R u109 Z3134 109)⟩,⟨⟨(R (R u79 Z772 79) u111 111),(R Z4876 u8 8),(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨Z1731,Z6779,Z1731,Z1731⟩,(R u113 Z2516 113),Z3323⟩⟩,⟨⟨⟨Z161,Z3656,Z161,Z161⟩,⟨(R Z1038 u88 88),(R (R (R Z5154 u60 60) u78 78) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1982,(R Z7389 u16 16),Z1982,Z1982⟩,Z2734⟩,⟨⟨(R (R (R Z321 u8 8) u15 15) u23 23),Z3879,(R (R (R Z321 u8 8) u15 15) u23 23),(R (R (R Z321 u8 8) u15 15) u23 23)⟩,⟨Z1315,(R Z5474 u22 22),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7734 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2880⟩,⟨⟨(R u107 Z542 107),(R (R Z4700 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1490 u30 30),Z5779,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u45 Z2331 45),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,(R (R (R Z6855 u30 30) u64 64) u94 94),Z1782,Z1782⟩,(R u113 Z2549 113),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z929,Z5013,Z929,Z929⟩,⟨Z1858,Z7192,Z1858,Z1858⟩,(R u113 Z2613 113)⟩,⟨⟨Z189,Z3722,Z189,Z189⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z5184 u60 60) u78 78) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z2044 u111 111),(R (R Z7457 u30 30) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2778⟩,⟨⟨Z388,Z4100,Z388,Z388⟩,⟨(R Z1356 u94 94),Z5607,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2225 43),(R (R Z7778 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2966⟩,⟨⟨Z608,(R (R Z4766 u8 8) u78 78),Z608,Z608⟩,⟨(R u87 Z1607 87),(R (R Z5850 u60 60) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R Z2457 u16 16),Z3242⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z994,Z5046,Z994,Z994⟩,⟨Z1886,Z7270,Z1886,Z1886⟩,Z2666⟩,⟨⟨(R u65 Z227 65),Z3769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5378,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2076,(R (R Z7535 u30 30) u94 94),Z2076,Z2076⟩,(R u87 Z2820 87)⟩,⟨⟨(R u65 Z446 65),(R (R Z4302 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1383 27),(R (R Z5647 u60 60) u124 124),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2249 43),(R Z7826 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2999⟩,⟨⟨Z676,(R Z4852 u8 8),Z676,Z676⟩,⟨Z1670,(R (R Z6573 u30 30) u94 94),Z1670,Z1670⟩,(R u49 Z2497 49),Z3306⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1017,(R (R Z5096 u22 22) u78 78),Z1017,Z1017⟩,⟨Z1950,(R (R (R Z7353 u16 16) u30 30) u94 94),Z1950,Z1950⟩,(R u49 Z2699 49)⟩,⟨⟨Z283,Z3830,Z283,Z283⟩,⟨Z1287,(R Z5434 u22 22),Z1287,Z1287⟩,⟨Z2092,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),Z2092,Z2092⟩,Z2853⟩,⟨⟨Z500,Z4575,Z500,Z500⟩,⟨Z1453,(R (R Z5751 u60 60) u124 124),Z1453,Z1453⟩,(R u109 Z2315 109),(R u109 Z3143 109)⟩,⟨⟨(R (R u79 Z776 79) u111 111),(R (R (R Z4886 u8 8) u60 60) u124 124),(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨Z1755,(R Z6794 u88 88),Z1755,Z1755⟩,(R u113 Z2520 113),Z3351⟩⟩,⟨⟨⟨Z165,Z3675,Z165,Z165⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5161 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1989,Z7401,Z1989,Z1989⟩,Z2755⟩,⟨⟨(R u87 Z329 87),Z3883,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1322,(R Z5483 u22 22),Z1322,Z1322⟩,⟨Z2175,(R (R (R Z7740 u30 30) u64 64) u94 94),Z2175,Z2175⟩,(R Z2890 u88 88)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z4728 u60 60) u124 124),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1507,Z5784,Z1507,Z1507⟩,(R u45 Z2335 45),Z3201⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4953 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),(R Z6882 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2553 113),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z905 u22 22),Z4982,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1833,Z7131,Z1833,Z1833⟩,(R u113 Z2558 113)⟩,⟨⟨Z174,Z3690,Z174,Z174⟩,⟨(R u87 Z1071 87),(R Z5168 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1994,(R (R Z7433 u64 64) u88 88),Z1994,Z1994⟩,Z2763⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z4010 u8 8),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1336,(R (R (R Z5491 u22 22) u60 60) u124 124),Z1336,Z1336⟩,⟨Z2201,(R Z7762 u64 64),Z2201,Z2201⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z588 u16 16),(R (R Z4752 u8 8) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1517 u94 94),(R (R Z5804 u60 60) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2356 109),(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,Z5020,Z936,Z936⟩,⟨Z1867,(R (R Z7239 u30 30) u94 94),Z1867,Z1867⟩,Z2628⟩,⟨⟨Z194,Z3739,Z194,Z194⟩,⟨(R u87 Z1186 87),(R (R (R Z5324 u22 22) u60 60) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,(R (R Z7492 u30 30) u94 94),Z2050,Z2050⟩,Z2784⟩,⟨⟨(R Z400 u88 88),(R (R Z4130 u22 22) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1362 27),(R (R Z5614 u60 60) u124 124),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2233 107),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2979⟩,⟨⟨Z614,(R Z4794 u8 8),Z614,Z614⟩,⟨(R u87 (R u79 Z1618 79) 87),(R (R Z5860 u60 60) u124 124),(R u87 (R u79 Z1618 79) 87),(R u87 (R u79 Z1618 79) 87)⟩,Z2479,(R Z3261 u111 111)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R (R Z5054 u60 60) u124 124),Z999,Z999⟩,⟨(R u45 Z1892 45),Z7285,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2676 u124 124)⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5394 u60 60) u124 124),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2081,(R (R Z7599 u30 30) u94 94),Z2081,Z2081⟩,(R u87 Z2831 87)⟩,⟨⟨Z471,(R Z4350 u22 22),Z471,Z471⟩,⟨(R u27 Z1414 27),Z5713,(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u107 Z2273 107),Z3105⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4864 u8 8),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1677 u88 88) u94 94),(R (R (R Z6598 u30 30) u64 64) u94 94),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,(R u113 Z2509 113),Z3314⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1025,Z1025⟩,⟨Z1962,(R (R (R Z7365 u16 16) u30 30) u94 94),Z1962,Z1962⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z294 u78 78),Z3866,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1304 u91 91),(R Z5439 u22 22),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2097,(R (R Z7697 u30 30) u94 94),Z2097,Z2097⟩,Z2868⟩,⟨⟨(R Z508 u78 78),(R (R Z4640 u60 60) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1463 u91 91) u124 124),Z5764,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u109 Z2324 109),Z3153⟩,⟨⟨(R u79 Z812 79),(R Z4900 u8 8),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1772,(R (R Z6828 u64 64) u88 88),Z1772,Z1772⟩,(R u49 Z2526 49),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,Z5002,Z920,Z920⟩,⟨Z1847,(R Z7173 u16 16),Z1847,Z1847⟩,(R u49 Z2590 49)⟩,⟨⟨Z180,Z3712,Z180,Z180⟩,⟨(R u87 Z1083 87),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2017,(R Z7443 u64 64),Z2017,Z2017⟩,Z2771⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R (R Z4038 u8 8) u60 60) u124 124),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1343,(R Z5502 u22 22),Z1343,Z1343⟩,⟨Z2205,(R (R Z7770 u30 30) u94 94),Z2205,Z2205⟩,(R u113 Z2937 113)⟩,⟨⟨Z593,(R (R Z4758 u8 8) u78 78),Z593,Z593⟩,⟨Z1576,(R (R Z5815 u60 60) u124 124),Z1576,Z1576⟩,(R u109 Z2361 109),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z981 87),(R (R Z5033 u60 60) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1878,(R Z7256 u64 64),Z1878,Z1878⟩,(R Z2650 u60 60)⟩,⟨⟨(R u1 Z206 1),Z3759,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1190 87),Z5347,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2055,(R (R Z7511 u64 64) u88 88),Z2055,Z2055⟩,Z2795⟩,⟨⟨(R Z405 u88 88),(R Z4176 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 Z1367 27),Z5626,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u107 Z2240 107),(R (R Z7791 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2992⟩,⟨⟨Z618,(R (R Z4806 u8 8) u22 22),Z618,Z618⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5865,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R Z2483 u111 111),Z3293⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,(R Z5081 u78 78),Z1003,Z1003⟩,⟨(R u109 Z1924 109),(R (R Z7306 u16 16) u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2680 u124 124)⟩,⟨⟨(R Z269 u8 8),Z3813,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5407,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2085,(R (R (R Z7604 u30 30) u64 64) u94 94),Z2085,Z2085⟩,Z2841⟩,⟨⟨Z480,(R Z4366 u22 22),Z480,Z480⟩,⟨(R u27 Z1419 27),(R (R Z5729 u60 60) u124 124),(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u45 Z2301 45),(R u45 Z3117 45)⟩,⟨⟨(R u79 Z756 79),(R Z4870 u8 8),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6774 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2513 113),Z3318⟩⟩,⟨⟨⟨Z139,Z3652,Z139,Z139⟩,⟨Z1035,(R Z5149 u78 78),Z1035,Z1035⟩,⟨Z1972,(R (R Z7376 u16 16) u64 64),Z1972,Z1972⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z298 u78 78),Z3875,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1309,(R (R (R Z5461 u22 22) u60 60) u124 124),Z1309,Z1309⟩,⟨Z2101,(R Z7722 u64 64),Z2101,Z2101⟩,Z2874⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4690,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1477,(R (R Z5776 u60 60) u124 124),Z1477,Z1477⟩,(R (R u109 Z2328 109) u111 111),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z822,(R Z4910 u78 78),Z822,Z822⟩,⟨Z1779,(R (R Z6848 u30 30) u94 94),Z1779,Z1779⟩,(R u49 Z2530 49),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z5007,Z926,Z926⟩,⟨Z1853,(R Z7186 u16 16),Z1853,Z1853⟩,(R u113 Z2604 113)⟩,⟨⟨Z186,Z3718,Z186,Z186⟩,⟨Z1131,(R Z5181 u78 78),Z1131,Z1131⟩,⟨Z2032,Z7451,Z2032,Z2032⟩,Z2775⟩,⟨⟨Z383,(R Z4062 u22 22),Z383,Z383⟩,⟨Z1353,Z5599,Z1353,Z1353⟩,⟨(R u43 Z2214 43),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2956⟩,⟨⟨Z602,(R (R Z4763 u8 8) u78 78),Z602,Z602⟩,⟨(R u79 Z1601 79),(R (R Z5836 u60 60) u124 124),(R u79 Z1601 79),(R u79 Z1601 79)⟩,(R u45 (R u43 Z2394 43) 45),Z3238⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,Z5043,Z991,Z991⟩,⟨Z1883,(R (R Z7262 u30 30) u94 94),Z1883,Z1883⟩,Z2660⟩,⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1194 87),Z5374,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2063,(R Z7530 u64 64),Z2063,Z2063⟩,(R u87 Z2817 87)⟩,⟨⟨(R u65 Z434 65),Z4262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1372 27),Z5636,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u43 Z2244 43),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u109 (R u79 Z660 79) 109),(R Z4834 u8 8),(R u109 (R u79 Z660 79) 109),(R u109 (R u79 Z660 79) 109)⟩,⟨Z1657,(R (R Z5870 u60 60) u124 124),Z1657,Z1657⟩,(R u49 Z2490 49),Z3300⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1007,(R (R Z5089 u22 22) u78 78),Z1007,Z1007⟩,⟨Z1939,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z1939,Z1939⟩,(R u49 Z2688 49)⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3823,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R u27 Z1267 27),Z5414,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2089,(R (R Z7651 u64 64) u88 88),Z2089,Z2089⟩,Z2847⟩,⟨⟨Z489,(R (R Z4542 u60 60) u124 124),Z489,Z489⟩,⟨Z1430,(R (R Z5744 u60 60) u124 124),Z1430,Z1430⟩,(R u45 Z2310 45),(R u109 Z3137 109)⟩,⟨⟨(R (R u79 Z773 79) u111 111),(R Z4879 u8 8),(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨Z1742,(R Z6781 u88 88),Z1742,Z1742⟩,(R u113 Z2517 113),Z3325⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3665,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1040 u88 88),(R Z5157 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1983,(R (R Z7391 u16 16) u64 64),Z1983,Z1983⟩,Z2736⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3880,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1316,(R Z5476 u22 22),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7736 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2883⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R (R Z4712 u60 60) u124 124),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R Z1491 u30 30),(R (R Z5780 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 Z2332 45),Z3189⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4939,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R Z6868 u64 64),Z1784,Z1784⟩,(R u113 Z2550 113),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,Z5014,Z931,Z931⟩,⟨Z1859,(R (R Z7193 u30 30) u94 94),Z1859,Z1859⟩,(R u113 Z2614 113)⟩,⟨⟨Z190,Z3724,Z190,Z190⟩,⟨(R Z1144 u88 88),(R Z5186 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2046 u111 111),(R (R Z7459 u30 30) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2780⟩,⟨⟨Z390,(R (R Z4109 u60 60) u124 124),Z390,Z390⟩,⟨Z1357,Z5608,Z1357,Z1357⟩,⟨(R u107 Z2226 107),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2968 u60 60)⟩,⟨⟨Z610,(R (R Z4767 u8 8) u78 78),Z610,Z610⟩,⟨(R u79 Z1608 79),(R (R Z5851 u60 60) u124 124),(R u79 Z1608 79),(R u79 Z1608 79)⟩,(R (R Z2458 u16 16) u64 64),Z3244⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,(R (R Z5048 u60 60) u124 124),Z995,Z995⟩,⟨Z1887,Z7272,Z1887,Z1887⟩,Z2667⟩,⟨⟨(R u65 Z231 65),Z3773,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5379 u60 60) u124 124),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2077,(R (R Z7537 u30 30) u94 94),Z2077,Z2077⟩,Z2821⟩,⟨⟨(R u65 Z449 65),(R (R Z4304 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1384 27),(R (R Z5650 u60 60) u124 124),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u43 Z2251 43),(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z689,(R Z4855 u8 8),Z689,Z689⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z6577 u30 30) u94 94),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R u49 Z2505 49),Z3310⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1018,(R (R Z5097 u22 22) u78 78),Z1018,Z1018⟩,⟨Z1953,(R Z7354 u16 16),Z1953,Z1953⟩,(R u49 Z2700 49)⟩,⟨⟨Z285,Z3842,Z285,Z285⟩,⟨Z1290,(R Z5435 u22 22),Z1290,Z1290⟩,⟨Z2093,(R (R Z7681 u64 64) u88 88),Z2093,Z2093⟩,Z2856⟩,⟨⟨Z501,Z4576,Z501,Z501⟩,⟨Z1456,Z5753,Z1456,Z1456⟩,(R u109 Z2316 109),(R u109 Z3145 109)⟩,⟨⟨(R u79 Z808 79),(R Z4887 u8 8),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1756,Z6796,Z1756,Z1756⟩,(R u113 Z2521 113),Z3352⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3680,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z5162 u60 60) u78 78) u124 124),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1990,Z7406,Z1990,Z1990⟩,(R Z2756 u22 22)⟩,⟨⟨Z330,Z3884,Z330,Z330⟩,⟨Z1323,(R Z5484 u22 22),Z1323,Z1323⟩,⟨Z2177,(R Z7747 u64 64),Z2177,Z2177⟩,(R Z2891 u88 88)⟩,⟨⟨Z565,Z4732,Z565,Z565⟩,⟨(R Z1513 u94 94),Z5785,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 Z2336 45),Z3205⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4961 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1818 107),(R (R Z6992 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2554 113),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z906 u22 22),Z4986,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1837,(R Z7136 u64 64),Z1837,Z1837⟩,(R u49 Z2576 49)⟩,⟨⟨Z175,Z3707,Z175,Z175⟩,⟨(R u87 Z1072 87),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1995,Z7434,Z1995,Z1995⟩,Z2764⟩,⟨⟨(R u79 Z335 79),(R Z4022 u8 8),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1337,(R (R (R Z5496 u22 22) u60 60) u124 124),Z1337,Z1337⟩,⟨Z2202,Z7763,Z2202,Z2202⟩,(R u113 Z2924 113)⟩,⟨⟨Z589,(R (R (R Z4753 u8 8) u22 22) u78 78),Z589,Z589⟩,⟨Z1518,Z5806,Z1518,Z1518⟩,(R u109 Z2357 109),(R Z3210 u94 94)⟩⟩,⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨(R Z959 u23 23),Z5023,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1875,Z7246,Z1875,Z1875⟩,Z2634⟩,⟨⟨(R u1 Z195 1),Z3741,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1187 87),Z5342,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,(R Z7502 u88 88),Z2051,Z2051⟩,Z2785⟩,⟨⟨(R Z402 u88 88),(R (R Z4132 u22 22) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1363 27),Z5619,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u107 Z2234 107),(R (R Z7787 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2989⟩,⟨⟨Z615,(R Z4795 u8 8),Z615,Z615⟩,⟨Z1625,(R (R Z5861 u60 60) u124 124),Z1625,Z1625⟩,Z2480,(R Z3262 u111 111)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,(R (R Z5055 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u45 Z1899 45),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2677⟩,⟨⟨Z244,Z3800,Z244,Z244⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z5399,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2082,(R (R Z7600 u30 30) u94 94),Z2082,Z2082⟩,(R u87 Z2833 87)⟩,⟨⟨Z472,(R (R (R Z4357 u22 22) u60 60) u124 124),Z472,Z472⟩,⟨(R u27 Z1415 27),(R (R Z5714 u60 60) u124 124),(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u107 Z2275 107),(R u45 Z3108 45)⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4865 u8 8) u60 60) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1678,(R (R (R Z6599 u30 30) u64 64) u94 94),Z1678,Z1678⟩,(R u113 Z2510 113),(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,(R Z5142 u78 78),Z1029,Z1029⟩,⟨Z1964,(R (R (R Z7366 u16 16) u30 30) u94 94),Z1964,Z1964⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z295 u78 78),Z3868,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1305,(R (R (R Z5440 u22 22) u60 60) u124 124),Z1305,Z1305⟩,⟨Z2098,(R (R Z7701 u30 30) u94 94),Z2098,Z2098⟩,Z2869⟩,⟨⟨(R Z510 u78 78),(R (R Z4664 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z5765 u60 60) u124 124),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u109 Z2325 109),Z3158⟩,⟨⟨(R u79 Z813 79),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1775,(R (R Z6839 u30 30) u94 94),Z1775,Z1775⟩,(R u49 Z2527 49),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,Z5003,Z921,Z921⟩,⟨Z1849,(R Z7178 u16 16),Z1849,Z1849⟩,(R u49 Z2591 49)⟩,⟨⟨Z181,Z3713,Z181,Z181⟩,⟨Z1093,(R Z5178 u78 78),Z1093,Z1093⟩,⟨Z2018,(R (R Z7444 u30 30) u94 94),Z2018,Z2018⟩,Z2772⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R (R Z4039 u8 8) u60 60) u124 124),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1347,(R (R (R Z5503 u22 22) u60 60) u124 124),Z1347,Z1347⟩,⟨Z2206,(R (R Z7771 u30 30) u94 94),Z2206,Z2206⟩,Z2942⟩,⟨⟨Z594,(R (R Z4759 u8 8) u78 78),Z594,Z594⟩,⟨(R u27 Z1579 27),(R (R Z5825 u60 60) u124 124),(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u109 Z2363 109),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z986 u91 91),Z5035,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1879,(R (R Z7257 u30 30) u94 94),Z1879,Z1879⟩,Z2651⟩,⟨⟨(R u1 Z207 1),Z3760,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1191 87),(R (R Z5349 u60 60) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2057,(R (R Z7522 u30 30) u94 94),Z2057,Z2057⟩,(R Z2809 u23 23)⟩,⟨⟨Z406,(R (R (R Z4178 u60 60) u78 78) u124 124),Z406,Z406⟩,⟨(R u27 Z1368 27),(R (R Z5629 u60 60) u124 124),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7792 u30 30) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u45 Z628 45),(R (R Z4808 u8 8) u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5866 u60 60) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R Z2484 u111 111),Z3294⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,(R Z5083 u78 78),Z1004,Z1004⟩,⟨(R u109 Z1925 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2681⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3816,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1254,Z5408,Z1254,Z1254⟩,⟨Z2086,(R (R (R Z7643 u30 30) u88 88) u94 94),Z2086,Z2086⟩,Z2843⟩,⟨⟨Z483,(R (R Z4458 u60 60) u124 124),Z483,Z483⟩,⟨(R u27 Z1421 27),(R (R Z5735 u60 60) u124 124),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u45 Z2306 45),(R u45 Z3119 45)⟩,⟨⟨(R u79 Z758 79),(R Z4872 u8 8),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6776 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2514 113),Z3321⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨(R Z1036 u88 88),(R Z5151 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1979,(R Z7380 u16 16),Z1979,Z1979⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z299 u78 78),Z3876,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1310,(R (R (R Z5470 u22 22) u60 60) u124 124),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7732 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2877⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4692,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1480,Z5777,Z1480,Z1480⟩,Z2329,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z823,(R Z4913 u78 78),Z823,Z823⟩,⟨Z1780,(R (R Z6850 u30 30) u94 94),Z1780,Z1780⟩,(R u49 Z2531 49),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,(R (R Z5009 u60 60) u124 124),Z927,Z927⟩,⟨Z1856,(R (R Z7187 u16 16) u64 64),Z1856,Z1856⟩,(R u113 Z2605 113)⟩,⟨⟨Z187,Z3719,Z187,Z187⟩,⟨Z1140,(R Z5182 u78 78),Z1140,Z1140⟩,⟨Z2038,(R Z7452 u64 64),Z2038,Z2038⟩,Z2776⟩,⟨⟨Z384,Z4072,Z384,Z384⟩,⟨(R Z1354 u94 94),Z5601,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z7776 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2963⟩,⟨⟨Z603,(R (R Z4764 u8 8) u78 78),Z603,Z603⟩,⟨Z1602,(R (R Z5840 u60 60) u124 124),Z1602,Z1602⟩,Z2435,Z3239⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3555,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R (R Z5044 u60 60) u124 124),Z992,Z992⟩,⟨Z1884,(R (R Z7263 u30 30) u94 94),Z1884,Z1884⟩,Z2661⟩,⟨⟨(R u65 Z225 65),Z3764,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5375,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2066,(R (R Z7531 u30 30) u94 94),Z2066,Z2066⟩,Z2818⟩,⟨⟨(R u65 Z437 65),Z4292,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1377 27),(R (R Z5640 u60 60) u124 124),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u43 Z2246 43),(R Z7807 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2997⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1658,(R (R Z5872 u60 60) u124 124),Z1658,Z1658⟩,(R u49 Z2491 49),Z3304⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1008,(R (R Z5093 u22 22) u78 78),Z1008,Z1008⟩,⟨Z1943,(R (R (R Z7342 u16 16) u64 64) u88 88),Z1943,Z1943⟩,(R u49 Z2693 49)⟩,⟨⟨Z276,Z3825,Z276,Z276⟩,⟨Z1279,(R (R Z5415 u60 60) u124 124),Z1279,Z1279⟩,⟨Z2090,(R (R (R Z7652 u30 30) u88 88) u94 94),Z2090,Z2090⟩,Z2850⟩,⟨⟨Z495,(R (R Z4544 u60 60) u124 124),Z495,Z495⟩,⟨Z1450,(R (R Z5747 u60 60) u124 124),Z1450,Z1450⟩,(R u45 Z2311 45),(R u109 Z3139 109)⟩,⟨⟨(R (R u79 Z774 79) u111 111),(R (R (R Z4880 u8 8) u60 60) u124 124),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨Z1746,Z6788,Z1746,Z1746⟩,(R u113 Z2518 113),Z3328⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3671,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1041 u88 88),(R Z5158 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1985,(R (R Z7394 u16 16) u64 64),Z1985,Z1985⟩,Z2745⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u23 23),Z3881,(R (R (R Z325 u8 8) u15 15) u23 23),(R (R (R Z325 u8 8) u15 15) u23 23)⟩,⟨Z1317,(R (R (R Z5478 u22 22) u60 60) u124 124),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7737 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u107 Z547 107),(R (R Z4724 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1504,Z5782,Z1504,Z1504⟩,(R u45 Z2333 45),Z3195⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4942,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6877 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2551 113),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,Z5017,Z932,Z932⟩,⟨Z1862,Z7200,Z1862,Z1862⟩,(R u113 Z2616 113)⟩,⟨⟨Z191,Z3733,Z191,Z191⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R (R Z5187 u60 60) u78 78) u124 124),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2047 u111 111),(R (R (R Z7460 u30 30) u64 64) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2781⟩,⟨⟨Z392,(R (R Z4110 u60 60) u124 124),Z392,Z392⟩,⟨(R Z1358 u94 94),Z5609,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z7782 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2970 u60 60)⟩,⟨⟨Z611,(R Z4789 u8 8),Z611,Z611⟩,⟨(R u87 (R u79 Z1612 79) 87),Z5853,(R u87 (R u79 Z1612 79) 87),(R u87 (R u79 Z1612 79) 87)⟩,(R (R Z2459 u16 16) u64 64),Z3246⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,Z5050,Z996,Z996⟩,⟨Z1888,Z7276,Z1888,Z1888⟩,Z2670⟩,⟨⟨(R u65 Z232 65),Z3793,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5386,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2078,(R (R (R Z7538 u30 30) u64 64) u94 94),Z2078,Z2078⟩,(R u87 Z2822 87)⟩,⟨⟨Z455,(R Z4318 u22 22),Z455,Z455⟩,⟨(R u27 Z1385 27),(R (R Z5651 u60 60) u124 124),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u107 Z2269 107),(R u107 Z3037 107)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4856 u8 8) u60 60) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z6585 u30 30) u94 94),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,(R u113 Z2506 113),(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,(R (R Z5098 u22 22) u78 78),Z1019,Z1019⟩,⟨Z1955,(R (R (R Z7362 u16 16) u30 30) u94 94),Z1955,Z1955⟩,(R u113 Z2708 113)⟩,⟨⟨Z286,Z3849,Z286,Z286⟩,⟨Z1299,(R Z5436 u22 22),Z1299,Z1299⟩,⟨Z2094,(R (R Z7688 u30 30) u94 94),Z2094,Z2094⟩,Z2859⟩,⟨⟨Z505,(R (R Z4578 u60 60) u124 124),Z505,Z505⟩,⟨(R Z1460 u91 91),Z5755,(R Z1460 u91 91),(R Z1460 u91 91)⟩,(R u109 Z2317 109),(R u109 Z3147 109)⟩,⟨⟨(R u79 Z809 79),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1768,Z6801,Z1768,Z1768⟩,(R u49 Z2523 49),Z3353⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3682,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5165 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1991,(R Z7410 u64 64),Z1991,Z1991⟩,(R Z2757 u22 22)⟩,⟨⟨(R u79 Z331 79),Z3885,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1327,(R (R (R Z5485 u22 22) u60 60) u124 124),Z1327,Z1327⟩,⟨Z2178,Z7754,Z2178,Z2178⟩,(R Z2892 u88 88)⟩,⟨⟨Z579,(R (R Z4733 u8 8) u78 78),Z579,Z579⟩,⟨(R Z1514 u94 94),(R (R Z5786 u60 60) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 Z2337 45),(R Z3206 u94 94)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4963 u22 22) u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z7005 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2555 113),Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29194 ok29194)
