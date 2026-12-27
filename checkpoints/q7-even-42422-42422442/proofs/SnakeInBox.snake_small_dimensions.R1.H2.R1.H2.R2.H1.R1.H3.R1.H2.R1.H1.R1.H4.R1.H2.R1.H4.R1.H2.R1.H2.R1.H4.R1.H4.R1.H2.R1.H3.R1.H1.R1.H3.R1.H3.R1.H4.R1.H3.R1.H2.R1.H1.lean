import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s34692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326271) (lf 57349) (lf 57349)) (node (lf 1008911880453079192) (lf 8855355984270085161004) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893214411) (lf 9002866868873060663308) (lf 13893214411) (lf 13893214411)) (node (lf 15906709733) (lf 7674701319752812838968) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268778631) (lf 3457393) (lf 10268778631) (lf 10268778631)) (node (lf 1062944631225090188) (lf 122606553661476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 828743699055116308) (lf 53331750395977) (lf 53331750395977)) (lf 132507057823949)) (node (node (lf 13892837519) (lf 918828892922937388) (lf 13892837519) (lf 13892837519)) (node (lf 12953526425) (lf 140753059438696) (lf 12953526425) (lf 12953526425)) (node (lf 778263) (lf 882809991307231294) (lf 778263) (lf 778263)) (lf 8121131123)) (node (node (lf 31337759301641) (lf 139648580960286) (lf 31337759301641) (lf 31337759301641)) (node (lf 581699) (lf 1153035862943596552) (lf 581699) (lf 581699)) (node (lf 6510321749) (lf 936842186350526506) (lf 6510321749) (lf 6510321749)) (lf 17249067249))) (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 8265069192104676802624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 1153052355886694412) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927719) (lf 1153035866970128452) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3408255) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446929) (lf 130856850292846) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085573321) (lf 8781587009179482718228) (lf 123709085573321) (lf 123709085573321)) (lf 16175194347)) (node (node (lf 79724190736521) (lf 113259361976336) (lf 79724190736521) (lf 79724190736521)) (node (lf 855786745484361882) (lf 7674485120582419595272) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023623) (lf 1071984265401319528) (lf 2023623) (lf 2023623)) (lf 13872496543863466164280)) (node (node (lf 119307280490633) (lf 123157785346106) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111747289221) (lf 738678309214519308) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826975) (lf 1153049059365027882) (lf 1826975) (lf 1826975)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 116009215262728) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898083468) (lf 936826793187737614) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257865) (lf 1153055660595642472) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797121270329483268) (lf 10940039198) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7852204083) (lf 17181696038) (lf 7852204083) (lf 7852204083)) (node (lf 8855446076609906966728) (lf 140748495519780) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129856946225)) (node (node (lf 10134659219) (lf 8265060158517142978576) (lf 10134659219) (lf 10134659219)) (node (lf 1432213955031851066) (lf 1098966279136378888) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 14564368537) (lf 1044925280483147812) (lf 14564368537) (lf 14564368537)) (lf 16846315707)) (node (node (lf 12550627475) (lf 131954818023496) (lf 12550627475) (lf 12550627475)) (node (lf 8486430125394151096454) (lf 7674584201973245181964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397715736690848) (lf 936853181466918960) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3473689))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 3020251149) (lf 1062965519932293132) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092566125297862) (lf 87970862727188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846250155)) (node (node (lf 43432789794827) (lf 13691805772) (lf 43432789794827) (lf 43432789794827)) (node (lf 16577405107) (lf 114354779979824) (lf 16577405107) (lf 16577405107)) (node (lf 102762089264516544363790356) (lf 107762877497392) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192074449)) (node (node (lf 954846693886673028) (lf 139648178307096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2089151) (lf 936823494652854280) (lf 2089151) (lf 2089151)) (node (lf 1827037) (lf 8707800041680603316260) (lf 1827037) (lf 1827037)) (lf 69827243663423)) (node (node (lf 8191210140627843104918) (lf 14228062292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035271) (lf 9002776796880513089548) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990891) (lf 1099008059235991600) (lf 1990891) (lf 1990891)) (lf 3227943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 8265006138411358617658) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 9002893890470824935436) (lf 13893197963) (lf 13893197963)) (node (lf 16443613413) (lf 7674728341350577111096) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731907717) (lf 3375481) (lf 9731907717) (lf 9731907717)) (node (lf 12819193999) (lf 14161281072) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395921) (lf 1071938082557001748) (lf 53331750395921) (lf 53331750395921)) (lf 132507057627309)) (node (node (lf 26939175854093) (lf 918844288233209928) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228341811) (lf 5460866824533992112136) (lf 4228341811) (lf 4228341811)) (node (lf 103367511432038938879508502) (lf 140750240350270) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443547861)) (node (node (lf 10330573028832560988180) (lf 112161729380396) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1613893) (lf 1153052355618258952) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 140748897255466) (lf 15101305037) (lf 15101305037)) (lf 17248952545))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 1324114368157466630) (lf 8265060189303468556360) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912724033677) (lf 738678309348737038) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577847527) (lf 8707908152260916215888) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667154960) (lf 950352990869733412) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 123709085573265) (lf 8781713109969049321492) (lf 123709085573265) (lf 123709085573265)) (lf 140203907735759)) (node (node (lf 114908697059465) (lf 9664659472) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126002723126591642) (lf 738678308946083848) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288981) (lf 140753327358060) (lf 6510288981) (lf 6510288981)) (lf 13872496542763149099064)) (node (node (lf 6789122479188201341064) (lf 109964048269376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8412634141899923931268) (lf 828750301762093068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 936846584397054000) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227913))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 116007603929096) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 140747018207246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1080992019110461640)) (node (node (lf 95117487743109) (lf 12482723875) (lf 95117487743109) (lf 95117487743109)) (node (lf 3422855189) (lf 950360687853895722) (lf 3422855189) (lf 3422855189)) (node (lf 8855446076609906933904) (lf 114359947362342) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 62129722695761)) (node (node (lf 12013756563) (lf 8855446040869469945872) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117051) (lf 7231862342004387381256) (lf 140200686117051) (lf 140200686117051)) (node (lf 1008925627771322520) (lf 140748494602276) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 16846332141)) (node (node (lf 10551960965571011592206) (lf 116561923440716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259986953) (lf 9002749775282748817420) (lf 57729259986953) (lf 57729259986953)) (node (lf 942187) (lf 1098986069003108400) (lf 942187) (lf 942187)) (lf 3408159))) (node (node (node (lf 891795199122014343) (lf 3342697) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 3288702989) (lf 936826793389326350) (lf 3288702989) (lf 3288702989)) (node (lf 8781650092016033906830) (lf 1044923084413141012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722466349)) (node (node (lf 113809185431691) (lf 14228414548) (lf 113809185431691) (lf 113809185431691)) (node (lf 104465954128022) (lf 127558314950704) (lf 104465954128022) (lf 104465954128022)) (node (lf 134704738771093) (lf 130852622024752) (lf 134704738771093) (lf 134704738771093)) (lf 141303419347153)) (node (node (lf 2080579607) (lf 7822320290746845429784) (lf 2080579607) (lf 2080579607)) (node (lf 4362592313) (lf 140746615554056) (lf 4362592313) (lf 4362592313)) (node (lf 1810587) (lf 1153052357497307172) (lf 1810587) (lf 1810587)) (lf 14093884494345342271550)) (node (node (lf 88521357598865) (lf 139653010145376) (lf 88521357598865) (lf 88521357598865)) (node (lf 114912455598217) (lf 882782497342357516) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 7674674294856513683506) (lf 1990819) (lf 1990819)) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 9371954898024021098554) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 8781587004781436207116) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547813) (lf 8707908139066776682552) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004101) (lf 3473785) (lf 13490004101) (lf 13490004101)) (node (lf 12752076942) (lf 116011631378500) (lf 12752076942) (lf 12752076942)) (node (lf 62127843385361) (lf 7674647256766074994708) (lf 62127843385361) (lf 62127843385361)) (lf 15906480301)) (node (node (lf 44533509398543) (lf 1144046259834699888) (lf 44533509398543) (lf 44533509398543)) (node (lf 3959840811) (lf 630578717843881992) (lf 3959840811) (lf 3959840811)) (node (lf 2023641) (lf 1071964474192019524) (lf 2023641) (lf 2023641)) (lf 17114783987)) (node (node (lf 88520954929301) (lf 131952938975276) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926681079912863791333380) (lf 6789041407241773760524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810637) (lf 1153025969620500522) (lf 1810637) (lf 1810637)) (lf 1157564758318907584))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 15637880969) (lf 9371900862525073948744) (lf 15637880969) (lf 15637880969)) (node (lf 130306960629957) (lf 6272631653468280750094) (lf 130306960629957) (lf 130306960629957)) (node (lf 66527500755017) (lf 8781713142954398154832) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476885643) (lf 1008913528579162128) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 950357388916310052) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 90170691289124) (lf 114912724066449) (lf 114912724066449)) (lf 16040943823)) (node (node (lf 114909770817677) (lf 7600833256674315042832) (lf 114909770817677) (lf 114909770817677)) (node (lf 483373) (lf 801728703729385480) (lf 483373) (lf 483373)) (node (lf 6510288969) (lf 765702099828031524) (lf 6510288969) (lf 6510288969)) (lf 8523833403)) (node (node (lf 7969822190145161576584) (lf 123158187999296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5302198343) (lf 1062937482385784844) (lf 5302198343) (lf 5302198343)) (node (lf 141302345441489) (lf 140749434142768) (lf 141302345441489) (lf 141302345441489)) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 15772115115) (lf 116009215295500) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644899552838074382) (lf 8560226076996030562318) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7449960491)) (node (node (lf 774698310208405636) (lf 12885426211) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 958521) (lf 1044951123436044330) (lf 958521) (lf 958521)) (node (lf 1745107) (lf 801734202898137130) (lf 1745107) (lf 1745107)) (lf 13577312605488510992464)) (node (node (lf 46730922074131) (lf 105563317338136) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953575583) (lf 1153011673687425032) (lf 12953575583) (lf 12953575583)) (node (lf 761883) (lf 1153019372147982372) (lf 761883) (lf 761883)) (lf 16443613405)) (node (node (lf 86441664369572064459407374) (lf 139651667968076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874249) (lf 140746883907596) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925349) (lf 1071971067906097200) (lf 1925349) (lf 1925349)) (lf 3522847))) (node (node (node (lf 9739988966106397196292) (lf 3309933) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315234853) (lf 950349691261059092) (lf 7315234853) (lf 7315234853)) (node (lf 62127843434573) (lf 6567779561946705330196) (lf 62127843434573) (lf 62127843434573)) (lf 13429720636300764741676)) (node (node (lf 10671497359) (lf 15033983072) (lf 10671497359) (lf 10671497359)) (node (lf 135252682408086) (lf 17181597744) (lf 135252682408086) (lf 135252682408086)) (node (lf 9003002018649834406036) (lf 855781796473192498) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153054011731804368)) (node (node (lf 10268893319) (lf 105563719991326) (lf 10268893319) (lf 10268893319)) (node (lf 141300197744825) (lf 7674674271766769500168) (lf 141300197744825) (lf 141300197744825)) (node (lf 1728715) (lf 129749620228134) (lf 1728715) (lf 1728715)) (lf 141304358953199)) (node (node (lf 123705863954577) (lf 7379562407478526738462) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560262142083443769540) (lf 1071933684510490636) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852597349) (lf 1153025970157371442) (lf 7852597349) (lf 7852597349)) (lf 3211569)))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 7600977398250670227520) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114897932) (lf 1153049057351761932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449944167) (lf 1153051259327840312) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490135177) (lf 3219847) (lf 13490135177) (lf 13490135177)) (node (lf 15973466254) (lf 127557510103144) (lf 15973466254) (lf 15973466254)) (node (lf 114912858317001) (lf 8560117993903508357140) (lf 114912858317001) (lf 114912858317001)) (lf 13503584177088541573222)) (node (node (lf 44533509398537) (lf 102264245534736) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015911211163) (lf 8707493781512778776584) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728663) (lf 1071971071261786192) (lf 1728663) (lf 1728663)) (lf 2023655)) (node (node (lf 88520954912905) (lf 109963645616186) (lf 88520954912905) (lf 88520954912905)) (node (lf 125907840344261) (lf 666609713886167052) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 8560226092389193351210) (lf 778271) (lf 778271)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 15570763912) (lf 8855365009061525962828) (lf 15570763912) (lf 15570763912)) (node (lf 8707854109071898132676) (lf 140747018125326) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196226605860044872) (lf 1153052360450097232) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9887652990688889487364) (lf 13087473688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089973376418857106) (lf 1062972118612672548) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353737) (lf 936838893184614436) (lf 132506252353737) (lf 132506252353737)) (lf 9372026984762366017742)) (node (node (lf 936836693155233932) (lf 7600959357463881646096) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35738356244511) (lf 936836692550746120) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973286937) (lf 1153014974101405732) (lf 5973286937) (lf 5973286937)) (lf 2056379)) (node (node (lf 3959676955) (lf 112163608428616) (lf 3959676955) (lf 3959676955)) (node (lf 13490512007) (lf 6272631652368769122316) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397716005191888) (lf 1062950674377408560) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522833))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 3288703019) (lf 950352989259120652) (lf 3288703019) (lf 3288703019)) (node (lf 131405532717255) (lf 1153051256509267982) (lf 131405532717255) (lf 131405532717255)) (lf 15906726059)) (node (node (lf 918828891447050372) (lf 13422362659) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 958485) (lf 140751649718314) (lf 958485) (lf 958485)) (node (lf 1744981) (lf 140748898172970) (lf 1744981) (lf 1744981)) (lf 132507192107241)) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325087) (lf 7231889363602151653384) (lf 12819325087) (lf 12819325087)) (node (lf 1007691) (lf 7674728330355460833316) (lf 1007691) (lf 1007691)) (lf 140754267504860)) (node (node (lf 88521357582479) (lf 13825409102) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135754527527676485861384) (lf 7231889365801174908940) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 1071984262045827120) (lf 1925351) (lf 1925351)) (lf 3309861))) (node (node (node (lf 9740205143287027277828) (lf 3342703) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130303739125901) (lf 1044951121959649300) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 1153011674492731412) (lf 44535523123217) (lf 44535523123217)) (lf 15906726093)) (node (node (lf 113810124955787) (lf 1597560) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120705081) (lf 140752455336016) (lf 8120705081) (lf 8120705081)) (node (lf 974937) (lf 855785095008075832) (lf 974937) (lf 974937)) (lf 16443662515)) (node (node (lf 10671546503) (lf 116558836432926) (lf 10671546503) (lf 10671546503)) (node (lf 140750441922744) (lf 8560226073697495678984) (lf 140750441922744) (lf 140750441922744)) (node (lf 1663131) (lf 140753058463782) (lf 1663131) (lf 1663131)) (lf 9445881521099733975230)) (node (node (lf 123708011454617) (lf 8265006123018195828766) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560262142083443769480) (lf 7231952416195958210572) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 1153049059901898802) (lf 7315693605) (lf 7315693605)) (lf 3195197))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 1008911880453079184) (lf 8265069181109560524844) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15772262603) (lf 7674728317161321299980) (lf 15772262603) (lf 15772262603)) (node (lf 16443580645) (lf 8707718987882426777656) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (node (lf 129753983303820) (lf 14966587430) (lf 129753983303820) (lf 129753983303820)) (node (lf 62127843418185) (lf 936830091722620948) (lf 62127843418185) (lf 62127843418185)) (lf 132507057823917)) (node (node (lf 7600770206283894702214) (lf 1008913530458210348) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1515673) (lf 1071986467847127148) (lf 1515673) (lf 1515673)) (node (lf 974919) (lf 936853186835775550) (lf 974919) (lf 974919)) (lf 8121131109)) (node (node (lf 31337759285257) (lf 102266124582956) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 8707908112678497615880) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 1044928579018031146) (lf 6510321741) (lf 6510321741)) (lf 17249067233))) (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 161630826807302) (lf 8855365002464456196160) (lf 161630826807302) (lf 161630826807302)) (node (lf 112713566560397) (lf 1153055654421626892) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040927463) (lf 9003056050843736145988) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474381414416) (lf 134154579869812) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 132505178595529) (lf 8707908119275567382548) (lf 132505178595529) (lf 132505178595529)) (lf 140203907735783)) (node (node (lf 88520417992845) (lf 116557896908816) (lf 88520417992845) (lf 88520417992845)) (node (lf 1126004372998078634) (lf 1152999579059339272) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1630359) (lf 1099005863165591656) (lf 1630359) (lf 1630359)) (lf 13872496543863466033208)) (node (node (lf 119309428007061) (lf 131953878499386) (lf 119309428007061) (lf 119309428007061)) (node (lf 125907840311429) (lf 87970325774348) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 9003074050948594499626) (lf 1843297) (lf 1843297)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380117200906) (lf 122606285029384) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 1044913185855242254) (lf 1695823) (lf 1695823)) (node (lf 16175145189) (lf 1153052362329145452) (lf 16175145189) (lf 16175145189))) (node (node (lf 95117487743115) (lf 13087522846) (lf 95117487743115) (lf 95117487743115)) (node (lf 417829) (lf 116009885630506) (lf 417829) (lf 417829)) (node (lf 8265082710607389065360) (lf 10737811494) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 62129856913489)) (node (node (lf 10403094675) (lf 8855355968876922372112) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 140748226887688) (lf 12953575611) (lf 12953575611)) (node (lf 15101272265) (lf 1062939679261065252) (lf 15101272265) (lf 15101272265)) (lf 16846250171)) (node (node (lf 12550627467) (lf 13422755912) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 8560027917512914272268) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 936856480001851440) (lf 843877) (lf 843877)) (lf 3490073))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 7315234859) (lf 140752454778892) (lf 7315234859) (lf 7315234859)) (node (lf 8191291231262545068174) (lf 801728704534691860) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 15772246187)) (node (node (lf 43432789794823) (lf 13825761358) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819308695) (lf 116012436029488) (lf 12819308695) (lf 12819308695)) (node (lf 102762974726248130400632852) (lf 114359947362352) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419363537)) (node (node (lf 116558232961156) (lf 7822194189957278826520) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325151) (lf 1044909887320358920) (lf 17114325151) (lf 17114325151)) (node (lf 1810643) (lf 1153035864822644772) (lf 1810643) (lf 1810643)) (lf 14093884496544902529118)) (node (node (lf 8191210140627843104910) (lf 139652204838996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614601) (lf 1153014972490792972) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 140753326932016) (lf 1925315) (lf 1925315)) (lf 3309863)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 7822320309438543102010) (lf 319523) (lf 319523)) (node (lf 8634004080183119200394) (lf 1153029266142167052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676933) (lf 8560226100085774745656) (lf 15906676933) (lf 15906676933))) (node (node (lf 110510650499205) (lf 3408249) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040583339) (lf 14966587440) (lf 16040583339) (lf 16040583339)) (node (lf 62127843418129) (lf 1098959680723877908) (lf 62127843418129) (lf 62127843418129)) (lf 15906676941)) (node (node (lf 44531361898509) (lf 1144030866671910996) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228341803) (lf 720652915320127496) (lf 4228341803) (lf 4228341803)) (node (lf 1777875) (lf 936856485370658884) (lf 1777875) (lf 1777875)) (lf 134706416615636)) (node (node (lf 84628054252196339615170568) (lf 113261241024556) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 46734412161093) (lf 720654015100207116) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843421) (lf 1153019372550635562) (lf 1843421) (lf 1843421)) (lf 17248952513))) (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 8855355999663247949896) (lf 12416491657) (lf 12416491657)) (node (lf 130306960662733) (lf 87970460073998) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911047) (lf 8781695128555888640080) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 10939924496) (lf 10403045515) (lf 10403045515)) (node (lf 11216124835161333661712) (lf 1004396186398179364) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132505178595473) (lf 1153055654958497812) (lf 132505178595473) (lf 132505178595473)) (lf 17114734831)) (node (node (lf 114909770817679) (lf 139647641436176) (lf 114909770817679) (lf 114909770817679)) (node (lf 9224227823600260169882) (lf 87970057338888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385289) (lf 140753461575790) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 7969714099905612644488) (lf 112163071557696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412670170696942895236) (lf 855771899526365196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348688) (lf 1044932977064558640) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431499) (lf 950373879711924232) (lf 102815948431499) (lf 102815948431499)) (node (lf 100948774286038799349235726) (lf 9002812826777043746830) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449976939)) (node (node (lf 112709673787525) (lf 12483584058) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852154901) (lf 950363986388828202) (lf 7852154901) (lf 7852154901)) (node (lf 8855446076609772716176) (lf 129753110380582) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 62129722695729)) (node (node (lf 7748434236364146507923) (lf 86871619387416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 7674584199774221926408) (lf 1581247) (lf 1581247)) (node (lf 778333) (lf 6789203550022498926628) (lf 778333) (lf 778333)) (lf 17248985325)) (node (node (lf 10551960982613777399830) (lf 123158993305676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874309) (lf 1153011673955860492) (lf 57729796874309) (lf 57729796874309)) (node (lf 876611) (lf 140750642249776) (lf 876611) (lf 876611)) (lf 3440927))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 140752454795278) (lf 7315267629) (lf 7315267629)) (node (lf 1712209) (lf 1098966279941685268) (lf 1712209) (lf 1712209)) (lf 13429734148749317144620)) (node (node (lf 87420906365063) (lf 14227767363) (lf 87420906365063) (lf 87420906365063)) (node (lf 135252682408114) (lf 129756532932656) (lf 135252682408114) (lf 135252682408114)) (node (lf 134704470204565) (lf 134151156957232) (lf 134704470204565) (lf 134704470204565)) (lf 141303419314385)) (node (node (lf 1677910023) (lf 8265042148516679974936) (lf 1677910023) (lf 1677910023)) (node (lf 4362592305) (lf 6789203534629336137736) (lf 4362592305) (lf 4362592305)) (node (lf 1827019) (lf 1153055656032239652) (lf 1827019) (lf 1827019)) (lf 115457101795695841518534718)) (node (node (lf 106113677910169) (lf 16107110512) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107668906181) (lf 936825693676109836) (lf 128107668906181) (lf 128107668906181)) (node (lf 1597603) (lf 8560118010396182773810) (lf 1597603) (lf 1597603)) (lf 3260715)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 7527172407557188288576) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 9002947933666353479692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15369543845) (lf 8781695115361749106744) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268844169) (lf 3506553) (lf 10268844169) (lf 10268844169)) (node (lf 15973466282) (lf 114359947386960) (lf 15973466282) (lf 15973466282)) (node (lf 62128917192721) (lf 9002812830075578630164) (lf 62128917192721) (lf 62128917192721)) (lf 8855504637150434525356)) (node (node (lf 26939175837705) (lf 83572547584016) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015911276715) (lf 6789032397843495747592) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777815) (lf 140750643003460) (lf 1777815) (lf 1777815)) (lf 2023667)) (node (node (lf 84122774184073) (lf 11543707692) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115941660810297348) (lf 7674485122781442850828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 7674728333653995716650) (lf 794719) (lf 794719)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 12349374600) (lf 8855446071655795523656) (lf 12349374600) (lf 12349374600)) (node (lf 121509793800333) (lf 7674584203072756809742) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642313) (lf 9003074071839315427408) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624500363) (lf 1080971122617221136) (lf 13624500363) (lf 13624500363)) (node (lf 16308986035) (lf 1004417077119418404) (lf 16308986035) (lf 16308986035)) (node (lf 132506252353741) (lf 801730904363253796) (lf 132506252353741) (lf 132506252353741)) (lf 17114718439)) (node (node (lf 114909770817673) (lf 8264916043329066860560) (lf 114909770817673) (lf 114909770817673)) (node (lf 532525) (lf 828750301493657608) (lf 532525) (lf 532525)) (node (lf 8120967257) (lf 6789167521225479897124) (lf 8120967257) (lf 8120967257)) (lf 2089211)) (node (node (lf 7969822190145161560200) (lf 131954281152576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 6912860231) (lf 1071944681640542220) (lf 6912860231) (lf 6912860231)) (node (lf 123709622460577) (lf 855785088431358000) (lf 123709622460577) (lf 123709622460577)) (lf 3244301))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913990596238000266) (lf 122606285062156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858300615) (lf 9002947934765865107470) (lf 114912858300615) (lf 114912858300615)) (lf 16040960235)) (node (node (lf 918813498284261508) (lf 12886237248) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852204053) (lf 1062965521945559082) (lf 7852204053) (lf 7852204053)) (node (lf 1728707) (lf 855777398426681386) (lf 1728707) (lf 1728707)) (lf 13577312605488510795824)) (node (node (lf 1677893637) (lf 109961363914776) (lf 1677893637) (lf 1677893637)) (node (lf 1564859) (lf 936823494652772360) (lf 1564859) (lf 1564859)) (node (lf 680011) (lf 8707691955289546227748) (lf 680011) (lf 680011)) (lf 1153058959936815324)) (node (node (lf 88521357615255) (lf 116562057658446) (lf 88521357615255) (lf 88521357615255)) (node (lf 99135754527527676485877828) (lf 765688905688498188) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990885) (lf 1098992666072973360) (lf 1990885) (lf 1990885)) (lf 3178789))) (node (node (node (lf 9740205138888510980100) (lf 3342701) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234829) (lf 950352989795991572) (lf 7315234829) (lf 7315234829)) (node (lf 44535523155985) (lf 6789140490831622602772) (lf 44535523155985) (lf 44535523155985)) (lf 13429734148748914294828)) (node (node (lf 113810124972175) (lf 16107462768) (lf 113810124972175) (lf 113810124972175)) (node (lf 135252682358934) (lf 17181696048) (lf 135252682358934) (lf 135252682358934)) (node (lf 9003002017000365523092) (lf 936846589766008882) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153054011597586640)) (node (node (lf 1253527) (lf 109961766567966) (lf 1253527) (lf 1253527)) (node (lf 141300197744801) (lf 7674701293364533772296) (lf 141300197744801) (lf 141300197744801)) (node (lf 2056403) (lf 17180262438) (lf 2056403) (lf 2056403)) (lf 141304358953151)) (node (node (lf 123708011454623) (lf 7527136360068471586846) (lf 123708011454623) (lf 123708011454623)) (node (lf 7969930299079227113608) (lf 1098955282677366796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258181) (lf 1153035865762168882) (lf 7047258181) (lf 7047258181)) (lf 3244337)))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 8265060184905422045248) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 8781713105571002810380) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986815079) (lf 1153029269497610302) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416605713) (lf 127558315409512) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573325) (lf 9002839851673342902292) (lf 123709085573325) (lf 123709085573325)) (lf 13503521126143666995278)) (node (node (lf 10035389073414974177288) (lf 105562780467216) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 138001528610987) (lf 1152998479547695112) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827015) (lf 1098992669026058320) (lf 1827015) (lf 1827015)) (lf 66528440295481)) (node (node (lf 101715631349909) (lf 112162668904506) (lf 101715631349909) (lf 101715631349909)) (node (lf 112713432342661) (lf 6567707499954620760076) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 8707800044979138199594) (lf 1843423) (lf 1843423)) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 127555698196616) (lf 8855446073854818779212) (lf 127555698196616) (lf 127555698196616)) (node (lf 8117504253868195217548) (lf 765690005200125966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282196226605860028488) (lf 8781713156148537688168) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 81000834017446539126980612) (lf 900827138058944536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 466995) (lf 140751649669156) (lf 466995) (lf 466995)) (node (lf 123709085524113) (lf 1044925284241702948) (lf 123709085524113) (lf 123709085524113)) (lf 1974385)) (node (node (lf 936836693155233928) (lf 8265042144118633463824) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 69823350956091) (lf 1044923083607834632) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901657) (lf 828752495148138532) (lf 8120901657) (lf 8120901657)) (lf 17114816755)) (node (node (lf 10671579283) (lf 113263120072776) (lf 10671579283) (lf 10671579283)) (node (lf 15503843527) (lf 738667307924226060) (lf 15503843527) (lf 15503843527)) (node (lf 8302034753247350751392) (lf 1071957873766367280) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375385))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131661) (lf 1004396184787566604) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813078204559) (lf 1153052356020912142) (lf 113813078204559) (lf 113813078204559)) (lf 16846282987)) (node (node (lf 918828891648401540) (lf 13423108168) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7852040213) (lf 140752455024682) (lf 7852040213) (lf 7852040213)) (node (lf 51132995510293) (lf 97867272699952) (lf 51132995510293) (lf 51132995510293)) (lf 141303419363565)) (node (node (lf 83572884127876) (lf 123155503644696) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114325179) (lf 7674611221371986198536) (lf 17114325179) (lf 17114325179)) (node (lf 614427) (lf 8560172045895129923620) (lf 614427) (lf 614427)) (lf 137455329968348)) (node (node (lf 105014166282383) (lf 139651802185806) (lf 105014166282383) (lf 105014166282383)) (node (lf 114912455614661) (lf 8560054939110678544396) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990887) (lf 1099005860212703280) (lf 1990887) (lf 1990887)) (lf 3326245))) (node (node (node (lf 84122371432583) (lf 3375473) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739076749) (lf 1098994317488193556) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 140747420778516) (lf 62128917192783) (lf 62128917192783)) (lf 15906726061)) (node (node (lf 13892706443) (lf 17046986878) (lf 13892706443) (lf 13892706443)) (node (lf 8120639513) (lf 1062977069569114216) (lf 8120639513) (lf 8120639513)) (node (lf 729111) (lf 936849888300892216) (lf 729111) (lf 729111)) (lf 16846315699)) (node (node (lf 1302679) (lf 123155906297886) (lf 1302679) (lf 1302679)) (node (lf 140750441922720) (lf 8707800026287440527368) (lf 140750441922720) (lf 140750441922720)) (node (lf 2056347) (lf 828755793683021866) (lf 2056347) (lf 2056347)) (lf 9445881521099197104318)) (node (node (lf 123708011454609) (lf 8855301933377975222302) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262142083443753096) (lf 7674674273965792755724) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 8781713126461723738162) (lf 7852564549) (lf 7852564549)) (lf 3244349))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 90119) (lf 90119)) (node (lf 8265006124671624741008) (lf 8265096202707324796972) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13758980235) (lf 8560172032700990390284) (lf 13758980235) (lf 13758980235)) (node (lf 15638241477) (lf 9002866893062316474424) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004103) (lf 3506545) (lf 13490004103) (lf 13490004103)) (node (lf 1062944631225090188) (lf 116009886548010) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388905489) (lf 1044916484390125588) (lf 44535388905489) (lf 44535388905489)) (lf 16175177933)) (node (node (lf 1187857) (lf 1080971125838446656) (lf 1187857) (lf 1187857)) (node (lf 12953526425) (lf 140753462091886) (lf 12953526425) (lf 12953526425)) (node (lf 581655) (lf 1044939577892864062) (lf 581655) (lf 581655)) (lf 8121131093)) (node (node (lf 10330428896601853558792) (lf 105564659515436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630403) (lf 8781695088973470040072) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 1062942977795948586) (lf 6241820749) (lf 6241820749)) (lf 17249067201))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 161635054706722) (lf 9371954901322555981888) (lf 161635054706722) (lf 161635054706722)) (node (lf 130305886871693) (lf 720657313769357326) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577798375) (lf 1153049061109858372) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 1369155863667154988) (lf 17181179987) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 114912858284177) (lf 8781695095570539806740) (lf 114912858284177) (lf 114912858284177)) (lf 132507192058063)) (node (node (lf 114908697059469) (lf 123154966773776) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126004372998078618) (lf 7674512142180183867400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023575) (lf 140753058922600) (lf 2023575) (lf 2023575)) (lf 113643491687329514818043960)) (node (node (lf 101715631349897) (lf 12483231802) (lf 101715631349897) (lf 101715631349897)) (node (lf 8412670172896167502018) (lf 765699906978791436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 1153051258388316202) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3473751) (lf 13221568645) (lf 13221568645)) (node (lf 12550774955) (lf 950352988990685192) (lf 12550774955) (lf 12550774955)) (node (lf 61028331806735) (lf 1062927584633159694) (lf 61028331806735) (lf 61028331806735)) (lf 15638241481)) (node (node (lf 112709673787531) (lf 11544059948) (lf 112709673787531) (lf 112709673787531)) (node (lf 417813) (lf 122606955397162) (lf 417813) (lf 417813)) (node (lf 8855378520966094717072) (lf 104464342564902) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 62129856913457)) (node (node (lf 12013707411) (lf 8265069165716397735952) (lf 12013707411) (lf 12013707411)) (node (lf 12953575611) (lf 6272631650169745866760) (lf 12953575611) (lf 12953575611)) (node (lf 15101272217) (lf 1071946878650023972) (lf 15101272217) (lf 15101272217)) (lf 17249034485)) (node (node (lf 837756402512576650) (lf 139651399532616) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729259987013) (lf 8707601870102859120652) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 1044942872669356080) (lf 876645) (lf 876645)) (lf 3522841))) (node (node (node (lf 10134610055) (lf 3211625) (lf 10134610055) (lf 10134610055)) (node (lf 3288703013) (lf 116009215311886) (lf 3288703013) (lf 3288703013)) (node (lf 8781650092566125297806) (lf 828750302298963988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9224444023324234301610)) (node (node (lf 87420906365067) (lf 13826023502) (lf 87420906365067) (lf 87420906365067)) (node (lf 16577454265) (lf 122609505796144) (lf 16577454265) (lf 16577454265)) (node (lf 102762974708232082422267924) (lf 127554087092272) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 141303419347177)) (node (node (lf 116558434312324) (lf 8264916047727113371672) (lf 116558434312324) (lf 116558434312324)) (node (lf 17114325151) (lf 1062924286098276360) (lf 17114325151) (lf 17114325151)) (node (lf 1810635) (lf 8707908128071660404772) (lf 1810635) (lf 1810635)) (lf 14093884496544902398014)) (node (node (lf 8191210140627843072142) (lf 131956428636256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119311039013061) (lf 828739301008605196) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 140753461166128) (lf 1925283) (lf 1925283)) (lf 3326247)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 8265042167208377647162) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 8560226075896518934540) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 8707800052675719594040) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778629) (lf 3424633) (lf 10268778629) (lf 10268778629)) (node (lf 16040419471) (lf 122607493185586) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192777) (lf 140747420860436) (lf 62128917192777) (lf 62128917192777)) (lf 15906676909)) (node (node (lf 26939175854089) (lf 1080987068958376032) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341787) (lf 6051162634893771505672) (lf 4228341787) (lf 4228341787)) (node (lf 1827033) (lf 1044942876427747396) (lf 1827033) (lf 1827033)) (lf 2023543)) (node (node (lf 10330573028832560988168) (lf 116559775957036) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 55530505183301) (lf 6272532573176966791180) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832804045) (lf 8707691958588081111082) (lf 14832804045) (lf 14832804045)) (lf 17248821441))) (node (node (node (lf 1409359877) (lf 3408207) (lf 1409359877) (lf 1409359877)) (node (lf 15637880997) (lf 8265069196502723313736) (lf 15637880997) (lf 15637880997)) (node (lf 121510062301325) (lf 936836692953399310) (lf 121510062301325) (lf 121510062301325)) (node (lf 1108016365787996358) (lf 9003056057440805912656) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 11476787339) (lf 13087408144) (lf 11476787339) (lf 11476787339)) (node (lf 7718002739) (lf 116009482977316) (lf 7718002739) (lf 7718002739)) (node (lf 123709085556937) (lf 90170691207204) (lf 123709085556937) (lf 123709085556937)) (lf 16175194319)) (node (node (lf 88520417976457) (lf 7379472327789397770256) (lf 88520417976457) (lf 88520417976457)) (node (lf 532539) (lf 765699906710355976) (lf 532539) (lf 532539)) (node (lf 8120901717) (lf 936838887815561252) (lf 8120901717) (lf 8120901717)) (lf 8523833459)) (node (node (lf 7969822190145161576596) (lf 113262583201856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412670172895966150788) (lf 936836692819181580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457315920) (lf 1062947375842476080) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 1004417075240370184) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465358) (lf 7674674275065304383502) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7315742763)) (node (node (lf 112711552868493) (lf 12482797626) (lf 112711552868493) (lf 112711552868493)) (node (lf 466981) (lf 950367284923760682) (lf 466981) (lf 466981)) (node (lf 1728595) (lf 17181179942) (lf 1728595) (lf 1728595)) (lf 62129722499121)) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 8560027915313891016712) (lf 12953575583) (lf 12953575583)) (node (lf 761931) (lf 7674647265562168016932) (lf 761931) (lf 761931)) (lf 17248985309)) (node (node (lf 10551960982613777399822) (lf 131955086458956) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120437257) (lf 76969035481100) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 1044949469739221040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695))) (node (node (node (lf 40133852209157) (lf 3195245) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926672416781) (lf 116009215361044) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 140748226986004) (lf 44535523156041) (lf 44535523156041)) (lf 110016382146554406048989228)) (node (node (lf 9731956871) (lf 14228676692) (lf 9731956871) (lf 9731956871)) (node (lf 1107989974287270038) (lf 129757338239024) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9003002018649834406084) (lf 17181179952) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153054011731837160)) (node (node (lf 10268893331) (lf 94568603549726) (lf 10268893331) (lf 10268893331)) (node (lf 4362543153) (lf 7674647250169005228040) (lf 4362543153) (lf 4362543153)) (node (lf 2056415) (lf 114354578391078) (lf 2056415) (lf 2056415)) (lf 141304358985975)) (node (node (lf 123705863954585) (lf 139654083887216) (lf 123705863954585) (lf 123705863954585)) (node (lf 128106595131529) (lf 1044912086343614476) (lf 128106595131529) (lf 128106595131529)) (node (lf 8929278100447367282850) (lf 9002839868166017318962) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326251)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 7600959383852160712768) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 1153035863212032012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9003074085041038983332) (lf 1153049060304551992) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187435657) (lf 3539321) (lf 110511187435657) (lf 110511187435657)) (node (lf 15973302414) (lf 116012436684880) (lf 15973302414) (lf 15973302414)) (node (lf 101553901350691461298454544) (lf 1153019371074240532) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1957999)) (node (node (lf 44531361882121) (lf 86871082516496) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015911276699) (lf 7674476113383164837896) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728711) (lf 1044949473497514064) (lf 1728711) (lf 1728711)) (lf 17114783975)) (node (node (lf 101715094462613) (lf 139649520484396) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681115943859833552900) (lf 1152999579327774732) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 8707746001783609655338) (lf 778319) (lf 778319)) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 15570763940) (lf 9371954905720602493000) (lf 15570763940) (lf 15570763940)) (node (lf 130305886822541) (lf 8707601871202370748430) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160193960349040712) (lf 1153051260938453072) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155085) (lf 1144021517400522768) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 1044951123033391140) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556881) (lf 855774099891798052) (lf 123709085556881) (lf 123709085556881)) (lf 16040911055)) (node (node (lf 720655664502898824) (lf 8265006115321614434320) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 173727132631084) (lf 855771899257929736) (lf 173727132631084) (lf 173727132631084)) (node (lf 6510288921) (lf 7674611236765148987428) (lf 6510288921) (lf 6510288921)) (lf 2056435)) (node (node (lf 1269787) (lf 12885884992) (lf 1269787) (lf 1269787)) (node (lf 13893181639) (lf 1098966279404814348) (lf 13893181639) (lf 13893181639)) (node (lf 141302345441441) (lf 936849882931986480) (lf 141302345441441) (lf 141302345441441)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 950349690724188172) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 1153035863346249742) (lf 114912858300559) (lf 114912858300559)) (lf 16846266603)) (node (node (lf 7527046280383705464964) (lf 12885450816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 303125) (lf 1071972721200316458) (lf 303125) (lf 303125)) (node (lf 1990867) (lf 936842191719497770) (lf 1990867) (lf 1990867)) (lf 13577312605488242360368)) (node (node (lf 5704458261) (lf 112160387203096) (lf 5704458261) (lf 5704458261)) (node (lf 12819325087) (lf 140746615472136) (lf 12819325087) (lf 12819325087)) (node (lf 1007699) (lf 9002839860469435924516) (lf 1007699) (lf 1007699)) (lf 140754267570412)) (node (node (lf 88521357615247) (lf 123159127523406) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135164195684672269221896) (lf 6789167508031340363788) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876163) (lf 140751447654448) (lf 1876163) (lf 1876163)) (lf 3195173))) (node (node (node (lf 9740205143286557491204) (lf 3162479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 950357387842568212) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 7674584206371291693076) (lf 53331750412361) (lf 53331750412361)) (lf 16175177963)) (node (node (lf 13892722831) (lf 16107724912) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 1098994319904112696) (lf 1515577) (lf 1515577)) (node (lf 778329) (lf 1098976176351641650) (lf 778329) (lf 778329)) (lf 16577896691)) (node (node (lf 10671546515) (lf 112160789856286) (lf 10671546515) (lf 10671546515)) (node (lf 141300197695649) (lf 7674728314962298044424) (lf 141300197695649) (lf 141300197695649)) (node (lf 1728667) (lf 140749836845094) (lf 1728667) (lf 1728667)) (lf 141304358887615)) (node (node (lf 106113677861009) (lf 7600923336363444011038) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560226109437932765320) (lf 140746883989516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258149) (lf 8707908135768241799218) (lf 7047258149) (lf 7047258149)) (lf 3326257)))) (node (node (node (node (lf 1204363) (lf 3408201) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 8855355995265201438784) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323595) (lf 9003074034455920082956) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047274567) (lf 1153052359242137662) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446957) (lf 129756533358700) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595533) (lf 1153022669609173012) (lf 132505178595533) (lf 132505178595533)) (lf 13503584176538450182222)) (node (node (lf 10035389090457605750796) (lf 109960827043856) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816351084699) (lf 720654014831771656) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023647) (lf 140751448309840) (lf 2023647) (lf 2023647)) (lf 66528306077753)) (node (node (lf 119307817394325) (lf 113262180548666) (lf 119307817394325) (lf 119307817394325)) (node (lf 125908377215173) (lf 7674512144379207122956) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827023) (lf 1153035865225297962) (lf 1827023) (lf 1827023)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 10994520700901422022666) (lf 8855446074954330406990) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898132620) (lf 8707628892800135020558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789404873) (lf 1153051262549065832) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797121270329483274) (lf 954870333587488792) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825623077) (lf 140752454975524) (lf 3825623077) (lf 3825623077)) (node (lf 132505178546321) (lf 1062939682751217700) (lf 132505178546321) (lf 132505178546321)) (lf 62129856946281)) (node (node (lf 936836693155217544) (lf 8855337954478412857360) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 69823350956063) (lf 1062937482117349384) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272277) (lf 882795691481890852) (lf 15101272277) (lf 15101272277)) (lf 17114816747)) (node (node (lf 10671579275) (lf 116561655005256) (lf 10671579275) (lf 10671579275)) (node (lf 13893165191) (lf 6789140486433576091660) (lf 13893165191) (lf 13893165191)) (node (lf 9445746397716005191840) (lf 1098979471933243440) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3408153))) (node (node (node (lf 4764852231) (lf 3195235) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416811) (lf 116007872364556) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532717199) (lf 738678309751390228) (lf 131405532717199) (lf 131405532717199)) (lf 16040943819)) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 12819308723) (lf 116010825220144) (lf 12819308723) (lf 12819308723)) (node (lf 64327135043605) (lf 101165807632432) (lf 64327135043605) (lf 64327135043605)) (lf 132507192107217)) (node (node (lf 954846693886673028) (lf 131951596797976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551866527) (lf 8707628889501600137224) (lf 140200551866527) (lf 140200551866527)) (node (lf 1007643) (lf 8707745998485074772004) (lf 1007643) (lf 1007643)) (lf 140753864851676)) (node (node (lf 87421577519247) (lf 123159530176596) (lf 87421577519247) (lf 87421577519247)) (node (lf 128106595147973) (lf 8707628891700623392780) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 140753058463792) (lf 1892547) (lf 1892547)) (lf 3162407))) (node (node (node (lf 9731907719) (lf 3408241) (lf 9731907719) (lf 9731907719)) (node (lf 95119165653132) (lf 140752454844436) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750412305) (lf 765693303735009300) (lf 53331750412305) (lf 53331750412305)) (lf 130307900154029)) (node (node (lf 10671480967) (lf 17047249022) (lf 10671480967) (lf 10671480967)) (node (lf 66524816023577) (lf 1071984262045827155) (lf 66524816023577) (lf 66524816023577)) (node (lf 680007) (lf 1044936279357980728) (lf 680007) (lf 680007)) (lf 9224480056519836713138)) (node (node (lf 1237127) (lf 131951999451166) (lf 1237127) (lf 1237127)) (node (lf 140750441873568) (lf 8781587002582412951560) (lf 140750441873568) (lf 140750441873568)) (node (lf 9224371956932425629850) (lf 855777391849898026) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881518900173848766)) (node (node (lf 864779649745617040) (lf 7600959372857044434988) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1663051) (lf 9002839847275296391180) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 1153051258925187122) (lf 7852564517) (lf 7852564517)) (lf 3244351))))) (node (node (node (node (node (lf 548871) (lf 3440961) (lf 548871) (lf 548871)) (node (lf 1008911880453030032) (lf 7527136375461634375738) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15772278987) (lf 8707745985290935238668) (lf 15772278987) (lf 15772278987)) (node (lf 15638241445) (lf 1153025970560024632) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (node (lf 129753983254668) (lf 122606956314666) (lf 129753983254668) (lf 129753983254668)) (node (lf 62128917192781) (lf 1062930883168043028) (lf 62128917192781) (lf 62128917192781)) (lf 16175177901)) (node (node (lf 9346855575561) (lf 1144021520621748288) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 5239505895649074839560) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 1062953976402378814) (lf 974871) (lf 974871)) (lf 16443662549)) (node (node (lf 10330573011789929414664) (lf 109962706092076) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1663171) (lf 1153049057083326472) (lf 1663171) (lf 1663171)) (node (lf 15101305045) (lf 1098971775351783466) (lf 15101305045) (lf 15101305045)) (lf 141304358904033))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1324114368157466630) (lf 7600977402648716738632) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323589) (lf 9002677718788222386190) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257863) (lf 1153052359644790852) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 1369155862660481040) (lf 17181696160) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 132506252353743) (lf 1153049057888632852) (lf 132506252353743) (lf 132506252353743)) (lf 16175194343)) (node (node (lf 88520417992841) (lf 131951059927056) (lf 88520417992841) (lf 88520417992841)) (node (lf 1126004372998013082) (lf 1153002877594271752) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076798002143725928598) (lf 1071986464424575084) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496543862660726840)) (node (node (lf 119309428072601) (lf 139650460008506) (lf 119309428072601) (lf 119309428072601)) (node (lf 7822338331541218279556) (lf 87970325856268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 828760191729549360) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 74772361117704) (lf 11611234443) (lf 11611234443)) (node (lf 61028197556295) (lf 1071934784022118414) (lf 61028197556295) (lf 61028197556295)) (lf 16175145161)) (node (node (lf 112711552835723) (lf 13087637548) (lf 112711552835723) (lf 112711552835723)) (node (lf 958515) (lf 950357389318963242) (lf 958515) (lf 958515)) (node (lf 8855446076609906966672) (lf 107762877497382) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856716849)) (node (node (lf 12013723795) (lf 8855364976076177129488) (lf 12013723795) (lf 12013723795)) (node (lf 106115691405471) (lf 738665108900970504) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564270233) (lf 1098968476816900132) (lf 14564270233) (lf 14564270233)) (lf 17249034477)) (node (node (lf 1302559) (lf 113263388508236) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 8781388846397831544844) (lf 40136939708425) (lf 40136939708425)) (node (lf 876647) (lf 1062957271447273520) (lf 876647) (lf 876647)) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 950352989393338382) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125265038) (lf 936836693356052500) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1941613)) (node (node (lf 9731956875) (lf 14227767331) (lf 9731956875) (lf 9731956875)) (node (lf 16577454259) (lf 127557509644336) (lf 16577454259) (lf 16577454259)) (node (lf 134704738771141) (lf 129753110380592) (lf 134704738771141) (lf 134704738771141)) (lf 132507057856721)) (node (node (lf 1237015) (lf 8264979098121896673304) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1071931485487235080) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 1153051257985663012) (lf 2056413) (lf 2056413)) (lf 14093884496544365527102)) (node (node (lf 8191210140077751713934) (lf 15033368672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035269) (lf 855760899175481356) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 140753863868464) (lf 1990851) (lf 1990851)) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 9371864826031473524794) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 8707800028486463782924) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547845) (lf 8781587028970692018232) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040583311) (lf 122607895838776) (lf 16040583311) (lf 16040583311)) (node (lf 53331750363153) (lf 6789203541226405904404) (lf 53331750363153) (lf 53331750363153)) (lf 130307497500845)) (node (node (lf 44531361898505) (lf 1144037463741677664) (lf 44531361898505) (lf 44531361898505)) (node (lf 8254906427) (lf 6272523563778688778248) (lf 8254906427) (lf 8254906427)) (node (lf 1777863) (lf 1062957274937262148) (lf 1777863) (lf 1777863)) (lf 8523817079)) (node (node (lf 10330573028832560971784) (lf 123156845821996) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 42336097181701) (lf 639588116121894924) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810645) (lf 1153022671085568042) (lf 1810645) (lf 1810645)) (lf 141303419248833))) (node (node (node (lf 2483101701) (lf 3440975) (lf 2483101701) (lf 2483101701)) (node (lf 15637717129) (lf 8855365006862502707272) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323533) (lf 140748226936846) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 1153049061915164752) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 900827137522073616) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 122606552743972) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132505178579145) (lf 765702107344224292) (lf 132505178579145) (lf 132505178579145)) (lf 17114718443)) (node (node (lf 114908697043081) (lf 7527046280379342618640) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362559533) (lf 87970057420808) (lf 4362559533) (lf 4362559533)) (node (lf 5973385241) (lf 140748494520356) (lf 5973385241) (lf 5973385241)) (lf 8523833451)) (node (node (lf 7969822186296669536392) (lf 116561118134336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630279) (lf 1044923083876270092) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 1071954575231434800) (lf 123709890896033) (lf 123709890896033)) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 12550758539) (lf 140752454746120) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929432590) (lf 9002839848374808018958) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8255299691)) (node (node (lf 112711552835717) (lf 13087752250) (lf 112711552835717) (lf 112711552835717)) (node (lf 466965) (lf 950373881993625642) (lf 466965) (lf 466965)) (node (lf 696403) (lf 93469226172458) (lf 696403) (lf 696403)) (lf 62129454063665)) (node (node (lf 1677893651) (lf 102264782405656) (lf 1677893651) (lf 1677893651)) (node (lf 17114341567) (lf 8707601867903835865096) (lf 17114341567) (lf 17114341567)) (node (lf 1007709) (lf 9002812838871671652388) (lf 1007709) (lf 1007709)) (lf 17248919773)) (node (node (lf 10551960982613777367054) (lf 13691191372) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259970569) (lf 1062926485121449996) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 1062963868517138480) (lf 1892581) (lf 1892581)) (lf 3490079))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020201997) (lf 122606285127700) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412365) (lf 738671705970737172) (lf 53331750412365) (lf 53331750412365)) (lf 13429734148749316948012)) (node (node (lf 113809185431687) (lf 15033720928) (lf 113809185431687) (lf 113809185431687)) (node (lf 135252279705750) (lf 130856044576816) (lf 135252279705750) (lf 135252279705750)) (node (lf 8117540287063797563540) (lf 828760198708920370) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1085498367919587536)) (node (node (lf 10671562903) (lf 102265185058846) (lf 10671562903) (lf 10671562903)) (node (lf 1441187619047669808) (lf 1153019370268934152) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826971) (lf 127550328537126) (lf 1826971) (lf 1826971)) (lf 141304358985967)) (node (node (lf 106113677910161) (lf 17046683768) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107668971721) (lf 1062926485121531916) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315726437) (lf 1153022671622438962) (lf 7315726437) (lf 7315726437)) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 8265042170506912530496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114947084) (lf 8707908114877520871436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892455) (lf 8781713129760258621496) (lf 1892455) (lf 1892455))) (node (node (lf 13490069641) (lf 3187075) (lf 13490069641) (lf 13490069641)) (node (lf 130854635782286) (lf 122609506451536) (lf 130854635782286) (lf 130854635782286)) (node (lf 101553901350691461164236816) (lf 7010591491709087449108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 69826572574799)) (node (node (lf 44533509398541) (lf 94567664025616) (lf 44533509398541) (lf 44533509398541)) (node (lf 138001528610995) (lf 8559919828922833928200) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023635) (lf 1062963872007028816) (lf 2023635) (lf 2023635)) (lf 2089207)) (node (node (lf 101715631349911) (lf 105565599039546) (lf 101715631349911) (lf 101715631349911)) (node (lf 117111747322053) (lf 6272559594774731063308) (lf 117111747322053) (lf 117111747322053)) (node (lf 1040479) (lf 1153029268155433002) (lf 1040479) (lf 1040479)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3293521) (lf 4630618117) (lf 4630618117)) (node (lf 15570600072) (lf 8265069198701746569292) (lf 15570600072) (lf 15570600072)) (node (lf 130306960629901) (lf 1044913185855160334) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282196222757368004680) (lf 9003083079038570184784) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42334217707533) (lf 10939990040) (lf 42334217707533) (lf 42334217707533)) (node (lf 133603213598867) (lf 1062965521542905892) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178579089) (lf 882795697656070180) (lf 132505178579089) (lf 132505178579089)) (lf 17114718415)) (node (node (lf 936828446616682632) (lf 7527172381168909221904) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564735) (lf 882793497022201864) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 8707628904894762926116) (lf 8120901705) (lf 8120901705)) (lf 2056427)) (node (node (lf 2080595979) (lf 139650862661696) (lf 2080595979) (lf 2080595979)) (node (lf 15503794375) (lf 140748226920460) (lf 15503794375) (lf 15503794375)) (node (lf 141302345375905) (lf 1044936275599491120) (lf 141302345375905) (lf 141302345375905)) (lf 3375377))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 1004392886252634124) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967695) (lf 1153049057485979662) (lf 131405666967695) (lf 131405666967695)) (lf 15906726091)) (node (node (lf 918828891648401546) (lf 13087801408) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 958501) (lf 1098994318964588586) (lf 958501) (lf 958501)) (node (lf 1728659) (lf 1062942981286101034) (lf 1728659) (lf 1728659)) (lf 13577312604388730732592)) (node (node (lf 117108257235091) (lf 113259898847256) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325179) (lf 765686706665242632) (lf 17114325179) (lf 17114325179)) (node (lf 679963) (lf 1153025969217847332) (lf 679963) (lf 679963)) (lf 140754267570396)) (node (node (lf 105014166282395) (lf 131955220676686) (lf 105014166282395) (lf 105014166282395)) (node (lf 99135754527527676485877768) (lf 7010528436916257636364) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876131) (lf 1062977062656868400) (lf 1876131) (lf 1876131)) (lf 3227941))) (node (node (node (lf 9740205143287027277830) (lf 3285391) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739125925) (lf 950360686377500692) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 9002749779680795328532) (lf 62127843434569) (lf 62127843434569)) (lf 132507057873069)) (node (node (lf 10671480971) (lf 1335416) (lf 10671480971) (lf 10671480971)) (node (lf 4362543129) (lf 140752455237700) (lf 4362543129) (lf 4362543129)) (node (lf 729159) (lf 140749435043890) (lf 729159) (lf 729159)) (lf 16846332147)) (node (node (lf 1237139) (lf 113260301500446) (lf 1237139) (lf 1237139)) (node (lf 106115624272032) (lf 8707745983091911983112) (lf 106115624272032) (lf 106115624272032)) (node (lf 2056395) (lf 140750642249766) (lf 2056395) (lf 2056395)) (lf 9445881521099734106334)) (node (node (lf 123705863905425) (lf 7822284265248361283614) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262138234951729288) (lf 9002812825677532119052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 8781695112063214223410) (lf 7315693637) (lf 7315693637)) (lf 3195187)))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 9371864829330008408128) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 1153051256375050252) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274535) (lf 8781587035567761784900) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672337) (lf 129757338665068) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858316945) (lf 9002866873271107174420) (lf 114912858316945) (lf 114912858316945)) (lf 140203907735787)) (node (node (lf 10035389090457605750792) (lf 112159850332176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 138001260109995) (lf 639585917098639368) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826967) (lf 1062977066146562152) (lf 1826967) (lf 1826967)) (lf 13872496543863466164312)) (node (node (lf 101715094446217) (lf 116560715481146) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111478853765) (lf 8707529812508821061644) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 8707908131370195288106) (lf 2089183) (lf 2089183)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380184383522) (lf 116009886015530) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8707854107422429315212) (lf 828740400520232974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145191) (lf 1153052362060709992) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797121270128132100) (lf 10603487262) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825623061) (lf 116009885581350) (lf 3825623061) (lf 3825623061)) (node (lf 132506252353681) (lf 1098968479770247204) (lf 132506252353681) (lf 132506252353681)) (lf 62129856946257)) (node (node (lf 1204243) (lf 7600977371862391160848) (lf 1204243) (lf 1204243)) (node (lf 69823216705567) (lf 1071944681372106760) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564368585) (lf 936838887815643172) (lf 14564368585) (lf 14564368585)) (lf 17114816699)) (node (node (lf 12550660251) (lf 123158724870216) (lf 12550660251) (lf 12550660251)) (node (lf 15503777927) (lf 7231862344203410636812) (lf 15503777927) (lf 15503777927)) (node (lf 9445746397716005126304) (lf 140749836845104) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424537))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 3020251173) (lf 122604942131212) (lf 3020251173) (lf 3020251173)) (node (lf 131405532684431) (lf 87970862645268) (lf 131405532684431) (lf 131405532684431)) (lf 16040943787)) (node (node (lf 43432789811215) (lf 13691543628) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416606359) (lf 116011630624816) (lf 12416606359) (lf 12416606359)) (node (lf 102762974726248130400632900) (lf 104464342564912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419363561)) (node (node (lf 116558434312338) (lf 10201530392) (lf 116558434312338) (lf 116558434312338)) (node (lf 1564831) (lf 882780298319101960) (lf 1564831) (lf 1564831)) (node (lf 104576584825608356753915930) (lf 8560226089090658467876) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 131955623329876) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 110514274869385) (lf 8781415867995595816972) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892515) (lf 1071986461069115440) (lf 1892515) (lf 1892515)) (lf 3211559))) (node (node (node (lf 110510650499207) (lf 3441009) (lf 110510650499207) (lf 110510650499207)) (node (lf 129753983303844) (lf 116009483894820) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843434513) (lf 801722100888240148) (lf 62127843434513) (lf 62127843434513)) (lf 16175177957)) (node (node (lf 13892706439) (lf 954870333990141982) (lf 13892706439) (lf 13892706439)) (node (lf 1581241) (lf 1071984268823871592) (lf 1581241) (lf 1581241)) (node (lf 778311) (lf 140749837697080) (lf 778311) (lf 778311)) (lf 2007157)) (node (node (lf 1253401) (lf 10604183582) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 9002947931467330224136) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 882798990016774186) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054)) (node (node (lf 1008894837821472912) (lf 8265042159511796252716) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302231115) (lf 1153022669072302092) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 1153055656971763762) (lf 6778560549) (lf 6778560549)) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p34692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xab61c183ac84b71ec409fc8990fe1001e09f8007060e083c12d82ad16e20b045b6865516fe0b4c2e44655841e2802156c25b027e001c183820f055a1844110800f009a3ae459282c516d90ab61168b7904b604fc0038b7f055a2db43ce82d916b6195459242ad845a2de42f88b530c3e096c09f8007041e0ab41658b25009a0884306861316f62dd41bf865516b6193411285cd0fbe226442e46559c92013409f8007060e083c12980a70caa24022e4cb25009a051411085d30571096e09f800704b62d6c2e48b6d0f2e2dc43cec30b05ba2dca3cbc5c916da04fc0038307041e0b3c1688b2516fe172e0a28eb88b93096c5ad813f0622001a12dc21904aa04fc5b0827704ea2dec58a825b16da0b1415d82c7164a2dc45bf822d0f5e2d4c5bc861f044a17bc36587e50ce6117e3ce887284b704fc003832d16c2117c0a28b25059e096a22fc13f000e0cb41838b61041e3ae45bf82d104b72dc41168b5316f2187c36587e10549089e44b87dc827f082c5a9400784b62db400382bb16e1001e12d8b6d16c208b45a98b790c3e1fa43f98219125e09dc13a8b7b058a0b1c2f786cb164a2dfc22f813f000e0dfc2e5822716ea1f747428793081a21ac336445f8b920894157c7dd0f2621ac335413f96c208b45bc8b7b0d9617bc58a8b530c3e292c52682250fba1f7c3c987970fde1fdc42e82a5054e0c0c15785cd06d6042409f864b16e62c840b08b7d05c60b9422f492f9da21fce12d8b6d0fe601341628b248fe7096c5b6820f044218441638b7e8fc31fcc11287998f321f82480c20f0442184c5ba860d16f62d8458a84410822240449747e984aa2d841078ed3044218341358b7a8cab09545b0820f001a029c1108b150c1a09b45bd42c1841e0afc1608b250caa2dfa3d7c40d08223a145ba4655809a1844110445f89d213ac29383f5070a019c22f862b0781096e10787af164a013412d82210c222dfc0a28eda847f193411f425b9dba096c7688b7084b7096c1688eca8b87195432b857c84b73b745ad825b0fd21e5c3ef87e70f2620443f787af164a2dec10d825516c20b441b68b7f054a1aec3658e4f16f2188c5a98e591d4e088c11283c309b213ac00080070b860e4c5ba425b84aa096c5b04ed196b609547688b609dbb1ebc5928145009a083c1228eb916fe3b6e1688b710606056a76cc2a51daf1f7444b87ee9d6b17b401387190ff305f417847af96c21ebc5ad8eb504aa09dc5bd82cf16e208b45bc86cb1dae0c4c5b9836b054a1fc43cb87f906693b5e5b082dd05fe2dcc1b589969dab007412582b89d6b3ad41078221001a003c76a82b90bc2094a76ac20f04423b4c1678b7116c20c4c5b9836b05fe2612769c049162a09a45b047af96c21ebc12a82cf16e23b461168b5316f2187c11287df0f2e1fa412dc25b047e2c54326827b16f51ebe7688b7105a61ebc5bf4ed196c2083c1168b5316f2187c11287df0f2e1fa412d8b15009208843068b7b0c9a097411f425b813e096c11e47af96c2083c30886f90442004c014804900a22c545ba809f04b608f43f387e90f261e5c3ef8b53044a185c31087af0bda2df4208865316f53b3e3ef8ecd91321fa2765cb7f0e962e02758c7e90f2e1f7c7584ec98706014430983a88eeb1dd43c84ec78706014430983aa9d8b082c1124ec3912e1f9a760c51305e111062c884409d7f19c475ec0bf10e21ed642587b49d771ecc44388149d731be415c47d7910e1f5a75bc6630166094a75ac61105b22dfa500c6110df20ae40078220920318bc48082210c1a2dec14686cb0dde28023d7c7af017d217e3cc885f0b9924be58a8b21026e04244974eb38b0e14f42dd4eb1841a016c1134eaf913e1f1a756c6231cb13aae31186489d5318143244ea78df21c2a752cb4b05aa2c9249cc9391d4e3a94241846d128d24e67548ea5127a11c449c4ea99d5228ac2398a2e9d53122c23f8a269d4f1244242847914713a9649f894308ee24da1fdc05907f53a8e11c82330c0e1922750c0b30af93a7e38787271d3b0dbc446888f100d1e862cd85b50b661ddc2bb84608f3f2244449879f0f4220843e183d70a0a062a74dc88310413a662cd8543097616ea74bc01b0016183c1d54e958b36134429e85269d27166c24d840108c539b62ce8e6c9d230fac1ee85269d1f3a3c36786cd1c213a3e6db86c91b713a3632e86b89d171d0c3a085ec9d13396c0f38e87837a009a1fdc61f04510fd61fd850f07e93a161c184eb0c1e0eb23b9c7730f21197632e865b0af93a0e2a381ae9d03151c0d84e7f909e18ee44d883a8c7318ec2e186389cfb0ffc20a4e7b881211a273cc59f0a4e1db42be48338f4220ca73bc1f912e1140628385010ec939d62ce83b5080212642314e73848a0a5a738c7391cdf09141934e6d876a119a735c73f0ef539a62cd84ad0b1216e2733c7390eb5399620084389cc7167c38b873f0efe398614683269cbf1f1c44f87ba9cbb16640dc8731039a0c8e3b287cf10ae229a0d9c7190bd906a60d9851303510c86191857b0641396e0ba81bb03cd396630186489caf19e434585ec9cab19ec34685ec9ca706fc0f0454b812606aa27ac4cf09ea152c2714e518b2614a42c085a89c9f2df45bd86c116c139362c984930a6a16b2725c0a5015215f2724c5e50ba201341104e478412085a722c04701a5) (ReplayFast.packedGroup 6 0x162c7ac4fe18cea17b27d9c7331f653f7e3c087331e153e9e39983651f4d3f762cd858b0f1216f27edc7271112227644f8597113a1d927a9c59b1ea53c2e2cf8f0a9dcb3b947ecc4fb09f20c8a7acc59b03e23d627ebc7170b3e1a541b0877e9e331b4422486671e313c962d083b5094a3c92742c5a106c63a127eac0b5082d3f4e415881a9fa3032c01344e1899e13827e7c5a10b1615140f685bc9dcf1c147734fcd8b3616f42dc8fcb897e07f276ec5991db93f2628387269f8f0e2c7124fc587620f5a7e1c6d71f832234447887e9f7f07dc74c479b8dfe13c2004c00910961e6a7dbc7391f6d3bce2cc8ef29f7b18042f64fbb82d20622278c4d10b1e13c27dcc1c3080a15f27dbc35b1f4d3a962cf8ea49f233e443914fb58dfe1d6a7d9c3371f4d3ec60b985269f4b32340cd8dbe901f1c9c34b8fa511211ee640787b89057227c4154faf8c461ae20c7c03f01a106160c784fb03093d963c48f649da7166c0f68ed29f4f167c7d34fad895e110278fc4d11e3d3b462688ed09f57012c0684fa9873211027d3c7810d561dea7d2c6d51103220c4404fa38b221a143a944ed873a13b27d0c35502f606fc2d08e531e7a079a7cfc80506dd3e762c887589f371a147ccc5910eb53e5e1ab81bf1cc63e3a7cac33f0647165c19142eb8a760baa7c9cf750e453e4637f87569f1f16840bd81bf03cd3e360378f8b8c660f5a7c4c78b06f13e1e200857c9f0b055c0134f838e460b640c44f818a6639443828ee09eff13ec38f42eb83122dec39142e985d214941754f459e8a1c7a191c32303953d7e38b8f5e9efb05cc2a081ac9ebf167c3c28f5e9def168477b4f7b81da04ea752c3571d493b760e58edd06dd3c8e355859f0e2e1ccc3bf4f058a823c8a2b0c5690ac23c127bcc0951d013dde2cd878f1eb13dd631d888a80f7021c03d80269ee70be47b8c7050e453dbe01f80d49edb1abc7b44eef899e160472887051ddd3dae77e88889083227c42085089ed31c4438a85ec9ecf3c041b744f18a8213c27b2c59b0972150c2dc4cfd8c6633f2406c80f10193d8e4528831910620c27b0c685096e10f27afc7330ef13d76037818c9eb7163c3ab4f59897e16fa730ce611e4d3d5e3c68f529eab1e0c7a9c58b0b793d4629b8f4f8c661c9a77cce8b1df11696298848d0b493d360798e749e9713542be4ef986a60c9419382b31df13d2672580269e8f12ac2334f458a060f5a7a1c589096616e27a0c5a1068e394a79fc0f51ce93cf607882069e7715a42bd875a96e713445b94ef39de605a442c81cb0fa3203c3e84f398b1212d42dd4f378af61d5a79ac2d71aa11efe44787be9e67162c798c7390ead3cbe28487bb113e210276dcedb11393cb62d083591ca53c1e2d08ed386b23b4a3e3cf070f8d3cae39e873b0bd93ca626a873b0df93c9e2cf873f06ba1dfa792c0f308c53c8e268858d09e13c8626884f09e3f0e5c2764f1d893e100421d4f1b99f20db466f4f1987fa10fa78bc4d109d9215642b885490ef194c36c88769e2b397c0c44f1382d23bb2788c59f06ca1de2787c58b0ead3c3635786b30bd93c2e35587769e130374731844f036a14140e446a38d3e1a8c2f64ee58b2e3b92783c89f10993c160bd81e09dcb16a4426889f0f8e22747724f03837a03940ef4ee78a5e133c7734f0190aa215c4054eff909a3bf644f889c9df7164434287589deb168477a4ef984a217b277bc3551deb05ec7294ef38a6a16a2778c3b507f13bbe73f84e29ddb166419c81b9039520ee41d881d91362072775c4cf0a52138c774ce7f1ca13b9e27181890f7b20ec44d87bc9dcb072c28387649dc705cc0d647cf90ae1f3a770c7231dbf215442b88929dbb1f1c76dc89f10093b4e0b78e529d67166c7594217807a085a768c58d072e13ba765c2fd0a760632752c73f1d0b1c5c3bc4e498bc217940a482b896ff011c06c4b7b91262db642b87c29003029c06847e9868220644018800844b08943f48b6c90ef180434947ff8cb2029c13c8252827f04fc3ea4225844a2d2a06dc0b10af9035e06b800d01b51fae3ff88770fd52d2e5b88007059a2d2a2e5c2130b952de603285268f43143c28887a096eb02841204b738b0e13c25a9c37f08220e52590c57d1c96108c06c48179096205a526c2270fa5292e06c8a01884a10dc2be492f876e0fe2480c14510e7011c0ad485d8c9a19c23f9c6250bd917e635e885c8b931af42e443ad8772009a112cb61044a225c3e980071696082413282d716fe0eb45bd85f9042e3a94014803d028a1fcc5ba43ad85be001c5a582091496293430483ad042e3a942ff85f516ea2de41708383009e13ac74883aa875b18240038b4b005200f401c803516ea2c9458a838309d60eb2112cb53044a2d8242ec64b0cd51f9e04e810901711f763008236844b1f9c3ee80071696082411282230b8e1884002805b16fa2c84439824110b921ce0038b4b04ae21761468b5a844b001c5a58209044a2d4a42dc53f0a4d1fde02787f389d6058a3f4c00705862d2a3f0c5f51c8d1f160278e848f63070c0e080268f5f22643d847a38b221d5a3cec1c106491e563ca80088f271e4c3ee8ec48f2f221c43742a99dae0aa23aec383075b10d41d64431886210842be47558f461f122e4c64b0c3219ac2e6886b112e216a169c7550ace1d72160c0670a4d)) (q (ReplayFast.packedGroup 6 0x411e24e8401208d43b6854875a9ccb127473250eb86ae1dfa874c6ad10d9439e0758068a1cb024c0d450e3889e043436a50e185661bf286fc613055943764188852a1b7141422550d988de3baa86bc173036143560b98e82a1a7145c2be50d18d2e113c2268505219f156c0e450cd8ca61a4a865c3890dfe3c5a864c7831fed431e29084689deb0d7477a50798e661e0483c50c586c60782861c5770eb5430641888a50ed142fe7c984e2a17b1a543b150bb80960ea285cc6ad08c142de2248f630ec542d63df9066a16718ec27150b182f60d7c0f050af8762037c833881f07ad42b61c4814d09dd419629c86ff09e60e241ec906507a942ae282818ca15315dc21f50a78e3218b2852c0450135428e38b83630efd3c463998f10a143017c04d50938e1e424a84fc09b213b005c0ad509b90621f3284ccfe50af9425e29a8155205d425617d81890a0e1c8a849c6970ec542462bb843d0872012c1d5508f88723eae0518faaa11b1914156508b808e03423dec7bd030942263879076a10f395c842c4030871420e72b875aa10315643b1507f8aba1d9283ec24f064d41ee3c1873320f31c5c1b08778a0ef0bec382815505d5227e29e889ea0eb218443250738e1e1d8a838c31f0af941be0df81e6a0db010404d506b803a056a834c6b708c920ee41d84dea0cf1f2c417888ca0cb141438e818ca0c7005404d50618e62417e387876488bb197422e840aa0bb0ed4231505b880a10ea82cc3b10895415e02283a6a0ab017c5ba809a9e8b18cc7a250538a26079a828c4030af9413e04b8647027a04ec1fa804b209b028c06c489b82fa226a825c0f508c9412607a813aa08f1ab42324e7f9cfe137a822c84d1d5e0722821ceff0b514106414883ca05f1604382902e910b213c2d3483388921b444198884903b0f4c40e8412a07f05d4013503d8af211a281dc5350b2540e630783a8a06f100423050358d2a03741d8844e827f391c09f82aaa0670ffc22550318ab6112a817c5a71cfe138a816c175029540ae34a902986be0a622e6c66705a5002600485cca04f1e0c75250258c0a0ea2811c53f1e41408605380d8a01f403c38f501f8c660f6280ec62f04713c664258f19201a406e1c486ff09e5406632f8252a017402c0c6501780a2184c110500b8f7e402a80ac71720271ccc3bc50119dbe164a807c50307a540363198728a01721442c94fff9d5e3d1e42685929e33207c425863307a6140c3934f098e661dda351c6a30eed3bae1ff84489dab013c1d44e8981e23e3a73bc33705d1398e20e857c9cbb1a5c22447958c0a0e920a8c02d02a201cc3ca87a696eb010402284ee96a7018c293489f8b0e16e244dc177004d226620984491056209244bc3531e11223e2ca8f18911b16547ff479f8a721e7a443c5a11d11220e2c08eea90f30d4c7314875867e3972436c59d1e8d085e2ff82168bf317bc2fc486984162dd242bc5f716a508fe00f8ed4841b083411f45ad83da39da0e6c5990399088e10582228b27164c2d64241841a090211ec20d0479090e106824287230dfc1c8439386fe0e4a1cac37f0729139626784e48897165422544e3899e138a26fc4cf09bd16ae2c985aa8ecb165c3b241d18b3207420e4c5990391073e2cc81ce8ecf165c3b347638b2e1d8a3b5c5970ed511462ca8450889f165422744498b2a1122226c5950899208e42b88228f53221c3d4479591321e52409c89910251f5644c87d490c322644364829910620a2421c88f1085212e447888c908b226c42248279136209a2afc89f0abd200e40188789093200c43448199006206241bc84b106d1eae42587aa908f225c43a45cd90c217322afc8470abd2116424855e8a132114284484390861422804c70f1f2b1cc40dc8f94a00f187c114c20b045116962c985a4839716640e545a78b26169a78fc53f0b1a3c7a3b4c5970ed113b62c784ec9e73166c79c4f598f123d627bbc1fb1eed3d562cf8f549eaf166c7ab4ea78c223a9a75cc2131d7139ae2cf8e6a9cf7167473d4221841e08821d2c38307490eae1c183aa8dfb135437e414b89ae052a2dfc59b0b7d16f62cd85bc8b77166c2dd45b98b3616e2279c4d109e513be26884ee88170e1c20543a787060e9a1d4c3830751118e2ce84628b83166c2e043c1870a0f02129c21104a511962ce846488c3167423044678b3a119a234c59d08d11dfe2cf877e8eef167c3bb477b8b3e1dea15cc213057107962d081e483bf16840ef4e538b42394a0f0c5a103c1078e2d081e28ef3167c3bc477d8b3e1df240ac54310293e3e1aa8f8e869f0d3c7af4f298e223ca23ffc2110ffd3ade1088eb69cd3150c7344e5b8b42396a802c16d0355400e0bd835f03cf16840f35001876e149a7ffc1c90ab6112a7fec3b5094a0fe27fdc40108793fe625883f289db134438484ec8d471c2438386a29fef1ccc7424ee782aa3b9a7fac6751ed13c0e2d08f029fe70d540bd82ec902b166c2c484ad0b751e5e3cb88149e87166c7a14ff1876239f41ea881d903a209a410c8830a0620841eb40e581ca03ac0134fef812a0fca2d4c5930b513fb60c68b7b0e4d3fae2008589093610e27f4c59902d2072a7f3c48d0da93b6e76d836e9fcb1cdc39a85ec903f223c40f4fe18cfe3f827f1c7810e663bea3e1c8570f8606127b2c58b1ec93cde2b48f369eb3) (q (ReplayFast.packedGroup 6 0x497647a863311b93dae3878f6aa42714cc9098592a4b722044295213a426214a92cc58f0b220ab292bc3c30c914956305860f05a52216240888497972f2c6a4826f17e9494e6a3826f17e52f2e13282691795494600780d2978749445f682651785494613782691a81493e2c8868b0eb149369268d3904de2f8a926c26104be2f2a925d24b04c209bc69b524b97ba097c5e2524983ce07fa923c533090e4602922c42f098d36461888d90a4871ee442c524183d6078291fc49b0b7107e60fc8f56a47b392c845517fa2fe1c9a91dce4b23da034291cc04702c548de00880131ed148d62c3853d0b7948ce1f8823107e548c629985a8a45f0534768522d8b06169a915c7450af948a62c184870b4d489e2c784f2a44b012c911c0a301a5488639c857ca43f029c069521d809a13ca90dc04d00a213ba90cc58f1e41485e1cb8cb29edb12747b646a38eb21a8c3ab5215895e1a1437950119baa04c45fa4f4f8a6612348088f4ea42722043695211a2f2213a907c63f0d4e1bc2906c7cd10621f2c2cc80df0762210c2a9844a831314ec0c4520b8ab21122904c53d0b0e480e78b92031e41481e0df81fea40b3c8478b81452407013c0ad52018ace15a419351ff848a09fa7b5c7231ed61d8a8fece5b23f6079c4438579077a118a8fdc52302f2118c8fcc409004d47de23384650a4647d62bc81e69da314fc76851f38cae102a8f8c53f07f147be2ec8648a3db011c02584ee81cb475c07246a38e663fd435140e581ca3a1e8eb81e503c605e474351eb9ed21df28f4c0e701da009a8bdc08900fa009a89cc04922f53db635484010de2118431f86430a4244e23bcc7791eda1dea8f3d017046d474e29a85a886f71e2c1bd504fa3a6413a442c38b0b0239f44138884a3cb191c37851e38e62459266dccdb0622333a8f0c5770871477e0df81e2a3bb0ef40778462a3b7025c1f951a58bea391c5268228a33b17843854cb3812e4672631cc63058a4692631cc6305aa32ca8ecc78b1df53e0e2d4885110961efc7c151d7837605d40f051d5a24e0e42816c1bb2059474e34386f2a3a3091414151cf8b2247363488758a39706ec2be4ee18dfe3b828e4c457098d471e01f80d2a38b11bc8e1c3ff0899470639c81bf22e90bae37f82eaa37f1a1c3ac51bd848a0c828ddc739064946e62bb877aa36f1a5c3b4503f82f240fa72ec48307fe0ec472e51a98b1246a21bdc34506f546d67a085131ead46ce2a18f56a36303c40f251af8a8612ec1fc51ad8d561bb28d5c4bb012e150c1fc51a9896a16fa8d3c58b0b7d3e4e7c984dea2a7178434941d1a2a6074220cc585071610628d2c2c318b9062e382818aa347094c146873d0efd468614f8cec8faf1f5c3d9519f851a1dfa8cec647097a0fd28cdc687050d465e8cb826504be09bc5e951998e6a1c2a8cbd19717760984698519784b209a45dc5195a2b219248c9c5db0e153c565f982611b0d2106026883f8c2208821e2c09707e9062e26783c5107220fc31d88410eaa222c0c583c90e4913d60b48f151fd10f1626784f509ca464c0c587bb0eaa210444a83c4a3270f1c1e7884111121c928c8c54f0b51463e3b48eff0b4d0f861f783e10a4d463631386250a4d462e231828f08c146261698735230f18443855179904e105a8acc60322b13cd612f82651b1137fe6ff82c71e6937fe6ff8d6a99eb45e467a5165a2ca169a8bcc2c722f145ee306827b044133d68bd8cf4a30b14b48c1c7050b0a42fa270c38b09c14606391917f9dbe169a8bec53b10961efc3938507031145ee1618cbea2f30b5c6595177894e16fa6ffc2c31bfd45d61a28e6ea2e709342f651718a8616f28b7c3cf1a2545b65c58b1d022630aa8b5c099060605cc740514ba2960fc2848cf650b1612cc34290911df545a63428e64a2cf0bfc8a65165913a21320b2c5910d0a10e20afc165001e057a8b1c1011ce945861a191468b9b1bfc2e6515f809203428aec1010531456e0568026a2b318041695157820211a28aac4a70d5a1bc28a9d09b089d45462b285b8a29f0bec7c0514d86963e228a5c045055945261c3857ca28f0bfc1bc51458d561df21e2c3c50e4939ae3558e6aa28721643dc811ea2830d141bc513f8b02169a4b1c98512c607cc4b6894d131a05a44c9834f2112265289ec52503cd44e6795877692c7263c4b1898d0b023944427863b227144ee3878992a27326344a6913902aa138a89cc98d0e0a264a89bc1b9067e1cc4772513580920882899c70f0e4544c611c80850122009a897c6410c8a17b2896c6530bd944ae39f8324a19f037c867844ca25309441934a0581be07224b2c34b06f1258e4b289630a6a28124b2c52f0a522592893c8190fb5449630583a8a11b0fcc84683f8a083037c82c441989be410420c512389be44867ba871ea217212c40f88430e4e0f5c0b382f52215447e42188a2a1b7436c0e4511d877a03fc749511b8c1e0e9288cc405087d445e44988550b51445606f8c2ca2271a1433f83a8a223028c068510f8e7e1dfa886c52107f1442e03581b0a2131ccc3ad5107876a1182882c08102e206aa86ac099060643527fac67f1fe9440e1ff855ea2031a1425b86f2a1ff012c1d350fd8a4a06b287dc579087943e6025860f075543de06f81cca1eb0ec477550f38756182c21e50f183ce43be07b80fd004d) (ReplayFast.packedGroup 6 0x1d629aac46f1445425629985a910a2212c3df9094a6a70ed40744e7f89020e2c73f85a6a6a3119423483b509954d3e2cf873f1d420c9a99fc2fb267d46762e8919c927b120449e534d8e0a138a9a5c2ff04714d2629d818d0e4e01ac80e4eb584a2093c75a513184220944127912f22614d1e2c191d29f6b199c7da53458a22144c779534396ea06aa9a0c1691f294cfe8c185071dcd38062a184a11de133e667c85b71c013a7e19e889d09f63a7a99ec3ff01be072484d844a9f873f0c393533ba65a3372999c1690e1e4ccc998ceaf1dfa4cc299cc1b906723b7299bcce70b6e373a99ac2b905e53b9e2c28ee69d2b1c641dd8e94a6670bf429d88890f761c8c16c92c2913b1c3c19e836f1dba20142ae889ca6630cf4997d05f0aba3fa276dc33b1db64bc2996cdb50b6e36fa72fc33902d24abc72f8ecaa6573abc77e81cd0aba417a994c53b05fa1c9a7f6c53b1fd9448e29b858507161c1489150138f06404a61ec5bb0a1e119a581cd4304be361257dcaeb15f61b145814c35986a097c61e4da39b1a1c746d1532784a6174411053258cd21b4a991c59f09a2163c3998e4aa643030c0648026a00b15040ab9004a63f11b424089d4a63b0ef4260454b8a2214942a5531b97e613745cc531982da052a98bcd3d04e2371a87ec51121f94c560b88068a62703b4986531189564122987c17325ca06c2986c3b900d14c2e30282ac9be736741888df29ee314b47b849458916121c2388944a613133c2c28844907723a44768026901f1c3c407407990760f4a03bc077000201e2390c72109f21ca2983c6970ed23d8c8e1530582e6024c981c30303614c061b0871702e60c0c17852ff81f639ea7c9c5370b0a0e2c3828f92a5fb0d648ef4f119ea6144478852fb81ea4176252905ca5f31ab473652f78e1e1cc434b90b6a5eb0ec441951838a7605548c152f382f649c61af81e4a4cb143c2dd44e18b0a1382747ce8f24c9468e05691a2a1231e24848445d8aca1172817c533205d4036298900c93fb0c144fe4a2f944e28ba92fc47b24e1280e3078a02a47f162491f524182de4902862c0a724bd085e0bd90c48413082410b4857806e215a7a0c16f1e814afe29e92be83f315140fc44ed8a7e13b2978c7310676417a977c69724161d9a8fcc46708ca0ef48fc4f4183d63d0242dc4d110b54bb623a83b108914bae2be845d815e117244cc3ff11314ba60df85a10e7216442be5269837e077a78dc73124d10da678d836906d633728edc383070a14fc8ed52e79b3609646e752e58a220bba971c34506ed4b8629e85871e2d4b7e1c38385095203d423152dd87060e142a184bb23b5106645688ed11c2237405b84188327064c29352d581324b52714ce291b9a1b0471552db8af61d62923c583248d4b661c1838709a6163c9158f16a5af0d140e252d587060e142a383f6a5a70cfc3b292d18a0e072a967c4b702c94b3610a827124954b2e18c857ca5931ce43ac4fb18e2e3ec287bc33f21ed4b1e24e816587060e1c0b252118b0611bc1ff9211227d4b160bd82f0a5870bf40c4514f8e1e453a074c0e90812118a960c6950c5e1bb295fc58709dd3bce1a982f0940713ac1d5465b8c46196c2f649ff8a8a3d524fec51f0a1a025c0fa81b092670bfc1bb49318b3616840ff492d8b3a166c4968931140611e44ff493188fa123c4fe492d8b3a166c499893108ea24b2557c54f0aba3bca555caaf04b209945554aaf955e097c5625245868a1ffa576c59d0b3604bc9224ab9957209941388aec95732abc1358ab895cb11d44d4475d8096182c3ae4935926a286c2428a1695672b945594a8b8d4e1a842f64a53951609a452952bd84be2b6a1fdca8b04ca2a02105c20b07f52b961328ae4a5772bcc1328abca573084412985e3004d4ade00880d8a56b160c89b52b3825a080a52bd2b314be099452b52b384de09a455752b1949a088a957c1b91fd14ab60498238910b14dc44252ab80e64aa63d587d8a54f176434952a58ade15b47375285833608024fbc757250a1d6a4f8c9f7071627c2951c81f1f893fb60b48feca543117c335466d8c9619b294fc6c505491f5e1e184c081731f5c05c529d95160db4547528780b24a1a050c0a104814a6e02c8228a533167c2cd8790a52b16742d080a325294a5e3288240a52b048493c52938d8a4a4630c8634a51f0414069528d80b64a1a945c05b04514a26311859d0b3e194c36c86b8a50f1884114467d8cfa17b2942c6870f214a0e02d9006a27f14a489f52818b361684101527f8b063b9293ec63524f721243f2527980be040a5c2c5450b792e0e5b18b850d822e0a93bc0351c8d20661f48ec884b70a9c12d80ba8f5b01cc40c87ac991f49dc64782d51a9549de16282c318e53ce62a281f71e7149d60808f8ea4e707d41bb5223807e04849114a2f945e28ac23a8a38944f121c513527188e211dc5144a2788f612345134a2f88de120451746a58d4a0eec23050998b224262937c3ed0c0a01141d544198a561062936c1430156009a935c5310b2517262f785c88f8f13dc28285a70f8e072a934c47b0d2e49a43b184f90a06169c86e8448a4d32294453883110aa112427b85a6810f150404381590355499e022860507da0ea2932ce0d1b6a1b2c70552638cb2183413b8692a4c3349c67486cb1a41497e13a804901b1)))) (q (q (ReplayFast.packedGroup 6 0x1adc4e948e388d6476ca3b847b27b613b435b86af0d66271c47185ed0e0e3c7aa3bc4ed139a23cc5068f1ea8eb14cc17e885110961efc7dd814d288a21344158eaf146205541ad87390b32277c19993db131a1a5435b824513a611ec44b8290a88b0d6c39c84ed0b1e14fc79084ef0dfe1c1c1c187230e1a1dfc786921584260844190504f9ca2278a811d43113a528d6196943b134e28c44d1873305fa14cc46588cf27b61adc4ce847b0b26425c428899f0f7e13b42c7853f1f763c340a687071e4128c625e87810c8e48548274a0d8e0e5102505c58f204525a64df895328762714a3b896905f225ac39c89c10e2e0d5c3bf8a0b0b2611ec35b89ba94171c5c39c83570efe1a544e081690b3221344288eaf10561efc0c6806b0d6e26ec23d8a0b0666261c06688970269282e4dd89b9098251148e1496b865a26624b4d47712d226fc72888510f7e0be44a981551f7525a64b4896b065a4ccc5068fb7146925a6a3a896928760cb45188fb7141551d62c7947512a64ccc7db89c4a70305a49c054778a6614ec4b5547592a62664a1d832f138a4f144c350e981ea43a2a39c06b029a06a2a38c689050d51be073813aa8db1514982546b876211b41ea5469a00a009aa33c54126095196023815ca8c720d43e881c8a8c347a409a545f811204d25bcc06716f1517609c813d01ce516e02f8026a8b318cc4a95191a322417aa2bc0e7026943ce879843aa8ab10a487f5453896a3aca83ed07d004d514625b8440a70307240c680dd2701513e3dd8ecaa89b100424f843ca89705348be544986b646f287bc1b921ed511e0e7944581ba04eaa21d1ed01a5014e1cf8b7523da486c02953d9a7b21aa425385650ace11842908776a1eb11b487a54419e1a4f6aa1fc71706c20bc2a1ec89b05e550ee299833d0e1e05a49988aaf286b2134a1a8322a873033422052658b12126c9329036a86f15142dd54358aa216a28c0c533230150ce3828720a6eb4dd439054318d6e4f6aa17c169039150b625e86f2a85718cc29b884b0e52140c7a85429867a509e1a98d08a01f120c8075425860606b2a11c38907e9508619e8d08a83f11bc819541d8a6e18cc9fb538f86ae4e3aa0dc30306a633e2a0cc38b282d504619e9410a01f16141c58633201d505e296858509bd505628281caa8272fd45b4810718915046387889d09f63a72800c71920014f9e06f83ff27cd503e2ce83b5281b13543898526a8172dd40d754098e2e501e1ab910ea80b182c1d2500f8a6e403aa01c173060606baa00c30304714ffe18190e4a7fb1c7c36b86ff0cce399a9fdc8a5106241028a5c789094e227a865c3b50942150c8a583f10c1e432c3ad53f98dfe1c829fbc70f067e1cc49d5905f1146212c168871e8f671e643d953f58dfe1c7a9f9c543094216e27eac27f04fa199c7ea53df9d924f7c1d453e7839e426c9f351458e2e0d848a2500f89be20f431d8e9b1116403a74ece9d0e454d3e39f934f27e30c9c9f7c66308154fb62398e7ca7d7207c1e953e985f21c8a410c38b10414f9e239844aa08312141ff904090eb1c3c43a53e585be149a735c78706b639aa5b9c53d16e54f8e2a183b509420fca1d6c385075946fe3c491bea7c30f2442153df8c1609fa9e0cfe527814f764448f50a29712841da854322963802865c60b0c020fc2394c84b103e1ca486583d2a7b71c5c1b0877ea0ff0bf429d870f067a41fa97fc3b525fd45163c391449a171ab43774669891602dc33484169043342c3ca8d148f833fb441087c0a7b31e1c35484a722ee1e842dc47c98b320ffc06f8473267a072427e88450f912dee29d806f0c6606345bd8720a7af191c37753d58e2e3c229e9c6010c914f4606e8290a7874f0c01353578e661e049ab8fdea79f1c2479053cd812e04da9e5c7090d1a1d6a9e4c35305314cbe7578efd265d4f1e2528e6ca78b1ccc3c091be9c2f01dc02c8e170f494f0e44d807d01de0ef403453c18eb21d5c3838e549f831c847e086d0a77f0ffc415855f09fa3baa512ca2514120cf45084a2586720cfc51253bd85aa35529ddc5d50bba19229dcd18d0c9142fe29690bea76f05cc17853b585e20ba438982b8a7670bfc1be53b19dfa1da286fc05121bd4ebe0378b42a75b49541d253ab8e1e1cc419f8fdaa0ff1c8c4448eaf1dfa41fc7f453a9812e08e29d3c04d26f94e960a282b8a7471c643898e54a743175c2f28692a73f14f45b99039257d4e76334829f016e2fba707c6c11c1d4e6e1dc885aa2a7174c8a953998cb2094a9cbc20f042209f26f7c2c51bdd4e563198e2ea7270b146d3502587ce40929bad37511254e460a283249c2f089c1114e0d9b72385c3638e0ca71f1adc88752e58a264b929c6c0df08954e2e17482f102ee0ae2708cdb91c221b1470b538980960ab29c3c50d0af94e16304860b09e54e0e1dc83f8a70301ac09d47c38f86224a9bfc46f24594df63068220a6f703d409c537984960c9a9bbc6a70c594dd65b68fbaa6e736241328d38a6e31ccc3ac536f8e1e4d029b6c4ab20971ab4825518385f6460a9b5c24505254da63568466a6cf02b414c52ffa5fe119c9b2c0ff004d4d8e2bc84629dc31c3c77053618a66160c3828e7ea5f3128c97c535f80d64d76317934a8cef19dc2f64ec18a223b026d1cda31b3d4d6e19f9060a6b30d2c1bb53579fea) (ReplayFast.packedGroup 6 0x3bbc4d8934710a2212c3df82fb229e3eec0c687270e4626bc0a6806b0c5e1bfc2c782370ea73c84279853f1d910c3e01489ab12a214ec399830f0b163bbc74c8783135248d42df8633090626bc25485850716403c4d686ff07fe0ec43a9866710390c3e3998029135625444d89347109a3abc7d989b3090e0c3c811933f135d408e243934710a21efc425853b0b1e0bec7dd814d1e3251144d44fc99f921b42187ceaf1356160c2cc899703724abc9ed86950d6e26b418793be9f6700a47d98fb7132d3ece7d992aea03b037414c501b8b02055438290949fbf182c156418b82aa062a7e4c69511193e8e66c82631a513bbe0148cb5136534062a08c3d86064c3c1198a03828a259e026816291c74e0467f4729824209f2191c0dd06450f1e113822886471a549e4402980520f1c19187292602238c17c946d0c6614dc4f493ab0e1e0cf47a888891dfa1da4a2386950d2e275407a947e91c751b44f247298b460f1c191872926021e449c0488d8e2e43aa394c323078e00a429b888d0c663d3c2468a110a061c3c428884b0e524034382930113c5223698293ff0a82053477789de8e5314dc2c785410e511f2e0278a0286470be44718d01078e00a429b832312ba2584319870f067a445c7a8895b1112162c61e93b0864714dc19189ed0c66259c4f4858b0f96274425a8eb313c6408c38293748f970c8c4f68169267e120c4f1853d1d6650ac25487cb105e276c19983b1111a3bac1a9899501ba1a5473949678c6614dc2468a11212e21444f1917d0b1e053478c432382d214dc2cc870f067a4cc419188890f76155c2ae89670e4d238e17c8d01078e00a44718a3528ae1c3c99893dc9a030f1c01482f91a02409c7d1895d117222dc4ad8f4f0e1a0d5c8878333129a1acc7e44fa39f461c5c1ab910f11de23c435994471f9339c412281c106420a4415980ed1caa4c841414fa39f4618cc246926b10a245f4246926b10a2212c16c900c954b123429b8aa49f4705a438b8357221e1a5447988f50e66167c35b932313ae49ac84b83b12902213442889df139a20ac3df84d10b1e4bb42278ecb07fa0374035857d052204d4859831d019650f2680c32d1a0241ec4d04d018a6e34044ae894f0c663f22680c53702d228d43198f4f091a140c935884d10a23abc425881f22fa3bb48068cc587a6053426e899f154b163c78c4a35865a268a508c48d0b250f1e17c83c68c63143c23143c7878e51e4318454b9112340444943c7996a28d431883c7012600a429b930506064ffc2a0814d209e0cf480e9116878f024c01483c30b321ccc3c08aa516863f7c288870d0a960f1c689804f1406444c7d187530b1e0e9a1e3c537079a0f3c1e3926b221621424b3cecb20be0f2488f4631a0f232d401489670c6227a4999895a8c63284480d86310d7604141a98cdf198a3b1411387ef06660a9a80dc33d066e18bc29b896102d2412c42688511d5e20ac3df8ecb00d60f241e893112036276c12293d11119412e2c9934708d611d44e889db0802412a80dc2372622276c1d8847524d62134757882b111a037414881350276093c02484b701b1284680d947b0a6e406c88b83531421406e19b833d28fa28461b4853704624c444b089db076211d4935909710a2278c425881f22fa163c39083d3029a406a4b3d079196a521c508933312cd28461968a10a90f41e4a2b943b11c5521640187e49fcf18cc7f3548389de40e47904fc9891a06e419c8fc924d552061d8926b109a20ac86c547f86a639ca7e4c84d10a23abc4258fc9039551f61b58ce4a8f70d4c68253ab93d24eac4d05457865a269a88bc70f1fb61c9c2a791169fb71c3c7ed544d86720cf44d353e18b220334348944c987b1a544ae869712ae12a407a8c3c86470bf40b485370b321c3c998833d064622243dd8fe90aaa1c9c76593e10f954c8e246847513ad42ce0738e4b026920162998804a09f14cc82789e3109e160438290b2a3234c8ca2b480b8a8e05640294805900a202c680cefd10aa4642014cd01005251e69828303268951de17c870f1f0151d615881629c2f084c1794d0192d645ac0144cb58b161e2425f85be805300a42c58e9912a600a42c58e9920f64ccc4e2496986b63d54288901289eb1bfc5b9439f8c8e1e42014c39f0052256a1e2c70721c100a61cf8029266627a2014ce1705fa14ec39c8969020a0d6c01493db012e1acc59a8cc500b2088c3f187ab00e600c4017802d1a0232d427a8383041e184c0da8ef88053385c1ad8969020a025c1e2836b165e330c02c82230fc61eac0398029006200bc6708cb10706083c30987b11ce20882a23c333131d385e1cf8a35865a26824b3c32d12cd0e7e51a839f12d2511ca3a83531c2d51d619e8960a88f0d6ca238e17820a025c59a8e171989511e082809706d62cbc70b8cc2a7030db46764a35873e238e196894e8eab01fc1e2c17d26250e7e4b48a3511c614cc17e943b073e4d1c2c9904f13a211ac78f8ed1072e1bfc0a68fbb0eaa2254390862f07890e7e29982fd287621443df8fbb073e408e0aa89e2873f14cc17e8a35073e1e441a98a319a120dac676439f90a21efc7dd814d0b1e14fc277839f1da205a40c6806b109a3abc25e9447270204ec09e8337036a028c73880d891c714cc518873928ea4d1c728859311c6277c23d9022a3b7)) (q (ReplayFast.packedGroup 6 0x282a4fec9fd03ea025417f8e8102da06a417f82330432058aa36c84d25b31a5ca4352d78b02160c4e44f798b0645fa4fec09513fa083c182823293fb07d404a90050a8e3de44fe830528da4b5a954d2a904114b5e010837706fa4b5c96c4f7983ea02548029499264205c47bc517f8a6645faa4cc305012a07d409a9005035205648f4549783e23a62936c489016e440c921d243023908f611e8edf9d9e3b122d2c5330c66169476f871e835b06c40d6805f008249b2a4ac4d709a2058aa49cddd0e3a379aa48d4911bba1b0c6ea54918d8e1b1471753438a8205649a1548f80ae00ac0838072978b17cc105839110261f7a5ddcbc517754d9e27d850507ad39869b382529bdb06fc39f8e60830314e4282818107ad014e29f80528cc319841294d559aaa353c1668dec9aab0aec1618d54a91b2a5454b857ca917522477f92f0a91314cc2c9548790563bf4226547d8a760bf439144f5829a13d25e2c26504e209bc5f74bbb978a09ac1398bba978b350c1348bc4a8f732fc62e84dd196d51e6399858b0f061d5aa36c16f03d63a02881c583091216aa700c5950b06440a422c14302b513f604c8e00888f13f42238844a82f1c5c3bf444d889e11342819080a7ff1ab48894f7986023de23b5c47d288a2134a0b93fe8ab7073c0e685050a0e156c2ae84511ec61daaa33c16f03da0792a31c3cf0721512e13b937c98e7326c16b8c72a88f07d49824e5f867206e42998e5f1fd24cc475781191e8d140619e85009fb306e43988fd90b25140677e8eaf0a0151164158eaf21294ffe2d585930a9a4ffaa1ec33d271b11f4957d031109a4e327ffcfff255d48ee04b93129e231e0c788445d8af21172890c1c12241137e29484dea1c31c4c87044e18a561382885c5372215225e2ca88969f0714d47c150e388fe438a906c4d1247547ee23c920ca18f05d48fd4ff188da3fc23bed0c70ef950d6281876aa833100c33250bd875e140c85e8468a5a706e477e8eaf0e624b4a9e8c33d0d2e4b429c6c0df08fa4f442c985510a9a13dc0e6909b27194ffe27d93fea82f15442d553ff81be518c226508781be11f49e885ab066e21343bf8eaf10561a548434501839a073c2ae8500a7bb123c93553d188fa16ac818884ca7871bac3728440a77f1ad423452d19d5e3bf43b387690aba4b429d8c69522253106026822097272e4c0898c40a3b31ce48ec4fa989623ea29d5c7670ed2157428381d18a060742977c7690a064bba8e9c8550f9e474c2a88fe8a6eb183c21c503190563abc06f81cf039a1414818536582d2073a880c5332201385e38b83611c2e51022a5c5330a954d561328d62955f2abc0b485330e1e4cbca1a5353a82e3ed4209534d894a4d4a80fc38b203d3eee2998fba9d6b0d4c8f4823305d208e414882b30c0e3ad299cc2fd1e3145262699148a66305a417e9338a64b0a6c08e5323833208e2988c4930b25285623e8a14a61f18cc368524786060bba90bc08128053bce1818ef29f5b1a147d651918d0a12bc21c514f89aa1c2a890c2b12631447e0418e82a22703d424f840108c9443e348875aa20316049a650eb82d24b0a26fc58109bd054e200849d087900260a980089f0f16747c350db874213ba805c48f00de402a868c0df21a10bae7688f1f029a0baa78cc5330c662844246885128963c62867c04d04654306217842508c103ee07d9364a10f421c23e90cea12b037c84a50b3853e4c927a2c06f1e89425686790878a0a113a83ec6b7209f100424c9106a0970d6c3bc50238696451a7ddc2fb1f753f2638294189f6711f42c185a7109a3abc4158fb29e9717b47458f4a9f670ffc06f90da9edb0e6421c463d8c7a0fd2773c2fb1dcd3d86158814a9e9316447b04eef8aee4f6a732c6ff1ccd397639993da89c744842714c3d8e0a403a446c88d0052024c61e93fe95cb14640b88f4895270eec2934a0b8d2e4304775488da8ce00a240ec48726a91fa63d8907c8b331a5c4d6430f8c661234368826b0da9062e09d8139011201b672580d8805300a42cc895102d214ec187859100da3a648d484b513521e0c75989b7135e1c3c17d818a80db00a440e89b3061e254446b88d3136201b44db870f203626bc41089a905f63d3a036c02913622074187895114161ccc3af80291366103429d816911ae234c26c8821135218cc2468a11109a21444298eaf1056207c4408a931f920c1c333888d0d2a2b9424f89ad07624bb47e283d30ab601b42fb81cb0fd20e52572c9b3135218cc2c88d150c4639647334a9391a6235c41089a90e66265c0dc81cb03920cdc06e829127b61adc35789ad1f8a01ac09a9191019a094a410c5910962025c78f83970e0e0fd43209087225d207618785910052254429d81690b3232d434289b1103a26dc3879009132e1ce44108a0ba03626ba410c4b711ae234c90b89a9104226b423a83b124d62a4c42188509043134425b859d0802399421e857d074203140e093c2903b32d44d884b711ae234c3c08f6d220234744d6864715c90c3e01489510a7605a42cc89ab061e26dc387881d1416162c74c89a90c66120c72e89ad09523acc41089ae9cbb120c72e869707fe0ec441790b70aaa210a505c70f12a214ec4d8934710a21efc17d914f1f763d3c92389af029a26a437f8a0a903b00a418789b70e1e26ac4a8853b02d2) (q (ReplayFast.packedGroup 6 0x187c11e4edb8f064dc23e1c7c320f626523e1c7c31325381e1d884770d2e482c839480f80de18cc2488f511122224c74d8b6d2a051f0e7da92eb0a76381c4c391b32a0a245ca9f898505fa1f0c3c489910c6612441508edb101e260c93a898a8f874bac7038fb52366541448b953f130a0bf44c3806f06be1c3c2c5859b065a260c39c92751f1e06fc4c580dd01ee0ec423c87c309a214f42be8f4307fa53fc4c847c3931a549c3e18f70aa7f1e340f992352a4e057c17f82fb18c946ce4b692eb26664c144c24fb5a5d6381c1e191b32a7e3ed498281fc9f6b4bac2a183c323663d944c8953f122e1c3c2c58187130a0a8419689830e7249d47c7898b01ba1a5c23f9487111221eca3e8fb50da554fea8281fb12da4ccc4c252eb9c0e25327a1c59b0afa3d0c97593ef052553fe225942b105d4c163c690229f3f1e247a141a380de068a703c1f9130a4c14a7f833d0606264ca9f898306a60be47038cf90f1226441508f9f0d863a7aa9fc1f92a7b0cb44c2553b865a260aa7fc8c7118a25b41af94fea60b4c1448b414f8af210e2004c14f00114f663c393d8aa731c4c15982ecaa6f0c04939553582de07a4796553388fe54ca977cefd10561a5c23f92eea367261c8b591b2aa670cf42ad553181ba4bcaa97c2f9299554b607881de8ab71a5c22680df0ab546ce8d98986a3f7040497e51b3929a47ec2a191b30b163a647aa8985122e264c4ca82a105fa3b6c44e89831dee25b28fdcf65132146ce8d989868aaf47ec4218557140942d62ab884283470bdc0d14e278762389a7aec0df08f20ec40b490b51eb954ae90d883ea15f14e403790ae80f314ac1c5846d076201e28e5c4d7239554a606594aaa2d316448b447a38e6a1e8c8a9509f8082427aa31c03128c51a7e34f86649fe3024c10147bd87163fc20b0c04102c1068e0aa87bc832b068c0ca85268f3f008401281c522911c963cf8724a95307dca544fcba46a3f2c44f46a38b1e1ccc351552782aa2632a92c42920492c860258b20908f211c34d55238a823c5aa8fc2632a3d54862c6921caa3f09ac667551d995e098c65e551b84e2097c66b5519808a4492a8ad5151391545e113820aaa2b02dc4915513925202dc4e755119a3e0f3c687550faa1a543c13482591749543ea868ccf04c22e9aa86c25501ad542e1e1809aaa131bec15c47c182d214ec17e8633092201bc3e08f5caa0f1a1c964550583e253e2a81d3671eb954068778886a9ff0c0ca5b4ef382e63bcaa7ec33d25a1387e5be83cf1c3d11363e888a90f9a20c406f86970899449e2ff8393224e08227cfc33d25a23e7aa7dc2fd1db54876028921c842f085c2bd90a2a9f303c497954f7840e080c0b7906ea9eb40fc29354b3876211e42275165a96644fa2a6c5330e1e15642a6916495ff1b043658afea103420497654f38b221a449644029840200a2a78c1ef06ed41c618e9070a3731a548fb477da3721df28dac1f32369014e2c78052a9df005406954ed8a7a161c2dd85b90f1a07f2832c78d0b7d3d5e23c9058830f07cc7ab4181a0ca05340c281870e3a0602a75c58f0af953a60df816f03d20782934c16f03d249a2a73c16f06b241baa72c54529c7162c2dd54e18716370a44ec16905fa2272a6fc0f125f9537629083f2a9b715e42b484b10736032c21d50ed8b221a44876522588524892a5bc16f296d536610982e8a8c717cca3153e7837e1cfc1ae83269c4f0cf40b493e697132e2471f83cf1c4d364e387876896b7364c1e78b5aa9af0d94080877f0aee15ec234852303cd42fe17c870f0e0a42faa6ac70505f642fa06dceb70cb2036c12954d381ea0a62a68c0a501a50cae10982110655533e26a82b8a99b104c35e83d29d772e9c0838b2e817f3aec05f4fb18b3e3ec21f1c3e300c60f02572c16d15c9532e3878f70a99312443198dcca60b15140fb9304a98f06f40ef53bd81ae16447254c7398e60b649de4d4b85ae352aa62c2c71aa94de601387b126f1530e2c886911ccd4a6e0f694a8832f069c0cb8526949b00bc94d8a4d1c8d53064158efd1dd6140c3b154bf8e1e16921a4c3491ebd52f624385aaa9770bfc9ac52418f1a4eca0d6c17b069607ac92081e5035a144417854b9837e52e2828d0510bd952e61ac8e70a96f07b42a29467035a0782a5ac69708f652cea43884ca08714cc82192f09fb33f649bad2d3109944f689e877ea12312cc34287890b161d6416990910aee4dd2a58cb7529054e7e2c38b75273d52be06380cf004d52b60bd8f3c9c0311bc9168e0110993cf60f08f3d03cd3ac61a2825290d33ac44345385a70a13cc79084350a7e42eaa55c6050755028632680a0881f103c1e68390a95315142e0538984aa1a4a6a7c6052711334e184831119a5285e50b84791441324e6a782d505ae0b0c6494d4fa9520b1416c8d4ea95331c41638c76a497042c5d34bb9a49609cc1318bb8a55300c495480728fdb1f943f68229000a0902a53d22524460fcaa52c17b282e15ec0f354a3897652862a185b8a93f07dc5c24f5d8a723d72a4ec547075a009c04183f2a93706ec0ef47bd8f7a138282dc17103d203ac0ef480b812a151c2c683971da212c440583f302ae0eb4062905aa60f11c498342c998da0b2467b4d51a93631e41628d50a9370b541618c94a9330edc1fb4e818d8a1b2c7214a0b88e2) (ReplayFast.packedGroup 6 0xc0439188b905b23eea0b2c1cd09b6162c0b28f7711ad0596abb84db116a1f0c7b281650e721e242c581cd11ca235c47081f91e6255b43ac955f0dfe199c20c41cd89b655dc0c388e5039a22c245ac58b0e7246fa459c58b106b16fc34e854503f907363c48f6502ca238446e846d039a22b425f9558839b48840da80df208220d43e881cd204e0cf447e48b1aaee23e40c384db116223c447e88b30d0e0ccc46348b3867a152c2998739116615fc2d4884d064753f4191850091671c3c9f4875a916355dc7db84dbaaee22cc1a488b1030e136c47c888d11ca22b4a0486950ed623c2459c8b109b6061c0e388f911ca178c01085dd00361ae448283670f22223408188b3185e53fc45a48b3921a24444599561255d241626d9577120e22ec48249078bc6177435c88b109b623944849565120d2426abb84db11770d1449948b189b655dc47285e30bba22c435c88bb1212235c47e878d29fd24262c5890503f2547245dc18711f223941b388f511fa2234a9988ac9163136c4b49576915f144478444dbaaee22c426d8ea50f0623c226dc8f50bc6177435c8afd09b655dc0c388f911ca22bc34b88fc915f23f4387833d2a6646dc45387cf115e0d4c70e48af8e1e071c3c885b72442243c0da81cb1fd214145058aaf117622bc79c890895fb136c46b4aafa5ba23fc0fe490f878611dc31993bb1c55240e48187909163061c26d85a3038e22c4aa987912aee240e38b8ef29163136cabb8ea50b46061c0e382032aa655dc2f185dd0d720d4c00985d50606024c119936b0441136eabb8187038e23e42f180210bba006c1a486b909b622c4481890f02064f22487c1f511722abc19b9146920755dc1a488fc9163136c2f185dd2aee0d2435c88f511fa061c0e388e50042006c34b88f103f6040c62d80df1159136e1ba878d0bc61774abb83490d720e0c1c284db121e243445893c9268a049c09583f31d4522c647286972aee061c0e380210036040c45880df188e0a7c48144db86e6178c2ee957706921ae40c381c711f22394010801b09b622e40fa81030531136e299834902fe05a426d956b2776165492e88f511fa237434b870f076255bc57e884289b7004c0128021003623d447e883b0d2e11ec8b280dd2791061e0c388cf09b623c446181bf244155be41788a31c0d136e461956f09b655dcaba88b911da406c47c557982b613caab7d56f118552060b79480aadf55bcabbc187119d4fa637f93e8aadf55bcabac58f096555beab7957391fa23e43878013004a008400d88d710760be47c055718a4a3cf2ab7c38709a64ba44708f8f11ca23e4299937f109a20ac237873f01ba470c34a90a2aadb11cc23688aea443166c1c384d30b1648822adc47f0ab5240ea3f8902889b11fc226555daa3e339aaa7c46f0b0613e428185a721ba3baaaa6c0951d0553de035862f1f89533693594fd1099355629890f510563552957c33d255d4bf636e86db182a04246ea5081a9ee4bf27e3c69721013806066869123a1061e0c388f8899f133c2948e0092170cfc0e64187a99a2394ab6818711ea11ec4858ca7909a5222485cefd117a0d3c47e48ff8a8e0e0c1c2809907e522f6398909289b707ac1a8830106ed061e478956d11ea2394a6681872ada07e426d85e30bba553c35c88bd12161e343878697268234ac0f988fe917b53343e4c1f92abd136eaaf88bc830f55bcab694cd11ca004c26c802502ba136c2cd83071172162c3c68ca711c23f1c2a192dd030e22b4aa688c30f3e1cac3e44fc787064eec46e925d1f8d329e45c8013003639a49dd88dd24ba11dc71784b52aba22b226dc3830b0a23843c68e692776497465384db1c4955be0fc94ccaadb459ca66556b8a7e2dbe2c78383002600940ad84ee964f2dbc1628b26a59f4b3c4705569860249ce1a59272aacf36041328d34aacb1e44a7f556385420dbaab0c47d08f622ca7bcc62f1ef146c60f4816f23614b5631792d4a99b0cb446b51b186ca46c2a40c1e92361390623d913f10a2207c42788270b0214c41d883ff07165334a404d239c8238b42db8d22aa9f166c183858b0e661e0caa7555f8706004c012815b257d557604d806f170d556e4138e7c916b037c45a55598706227c710838b11d93ec626983850a823ec2a7cc1e929f1555e0f89452aaab4afc42092e0aaa7168c100555185ea50faa52c3632949553e742879ea1c711fc29b86330762438aa1ac7010b9139fe2948e7e99e3334c67852cd81be1cc423f94349aab21349bf4bb9a59a2ee26a5cd551a960b446aa554d8372230a3e4c1690f9150d63e888a90f9a20c434b833f286a113aaa5c33b229145be8b78d24a2931cc434b876689671ce48a4416589660592aa4c54109dd45262d081bf2291547639c83830026179c01285d50f1a1d5c0ad92bf0e15546ea8d951caa8f07bca7c55458ae615b42935543811604f2921d2430b4d4b6e2b492daaa83163c78b50af8b1216e23f5c169215d19de341867684870d043f582428d3b162c2dc444388861a7270cc7170f2137f670c82bb1bf906ce37c8eb9271600940d9469d8ca21a72a9fc3fd0d2a4d42871d0e31f89549e0848b0a96632cb41888b309fa70ec41c583ff28d63f4c225505f8e62417c77f9230a9ff1a5c69552eb8b223e1a8d9c69729813ed623d869722c93c460f88f109e87))))) (q (q (q (ReplayFast.packedGroup 6 0x2c84e4a59801a41aa522d0d5133128fe0aa89ae92cf0bfca1f490f85f605543828c9a908718143018f16906f0504aa247dba94607f23dac60d0fb91ece0bd80f103cd1ca626b94ce8c73076c09582028c3b0fa482b461b85fe08d22ebc5812301134e10884d509a6175a30cc21109aa134c32c860d0bd9175e32c8fbc892f1ecc941449589a214542858fdf280a01141fc440f83b60802155c6211dbe4a5a05dc5730ac61d6a01cc0391552134426b89670ae615d405d8329064e0b7456482cf14e502ee26a84d705720aac2078ac9157e29645618039155208b41158ad1148a044c01580ba881f145c28c82f505dd0aae28b8519055629141778039155244e45698ac3045a2b4455f86cb0bde4b3c02c861f24fa401a155cac300722aa489c8ad304d608bc56886cb05562b241b68abf0c3e1dea155c03904562aa20b5c4d109ae259a05dc05900722aa426890070fc61eac03983c3079e3b1c56640398072103c53940398176299c01c82ab15a22b5c3e9822725062afa05dc03905562b442fa80bb158e0b3456482150a2a142c3948497150a06945618ad70fb6212413e803f21420f0c9198abf252612542288ad50d7605ac8e444978072125c56b44cd808a3f7a24bcabf05562b4430f80bb008a1f6c42487d3044e2b1c10a84d115864a2c533849707560f0c1f484510d9e2b3a24bc5d70c164ac414044518bea187c31a440f8176010495742ab81760b341188ac881772b0c522802f158e095456b87d50fe21144567811901762b5436382a6817729142288acf005e2b5c3ed884901762b442fa86cf07a218d430f8abe817729142288acf023200bc56b87d90f56134431180bb225a004455f805900e60f0c1e694ab159902ee5228451159e04640178ad70faa1fc43ec87ab102e02ec5638255042a134428a850b15a60a0420786cd159a0aac302804b258e0d9c1d5908d02fe03341038a8488a329140178ad70fa6089c2288a6700ae088c55f4451948a11442668ad10c361b841e180bb08ae125c2644451948a00bc56b87d90f56186452c811308a11866522802f15ae1f643d592cb14ce02ec092861915a2125430d86e12391186e522802f15ae1f4c113931a892b2b1c12a84948c3300bc56b92dd0fa513365638215259e31dc140449782562a1205dc0bb148912562068429121e2b320b5c5b715b102ee56192df005e2b5c3ed88490fb220dc3d587b50fa6089c2d18ac704aa28fc2b884cd09a2158c2858acf0b7204640b58ad1092a0f0c1e68acd0c0a52ac1d2804b081a10f452c86e527a602ec30b800504522afa24ac119005e2b5c3ec87ab08a301cc02c8abe82d7046401785f50d9e0f4496586350c7212540398077092e186430e861b0a760ffc0b58843105e114296fd2df15b131de26883c3079e2b34213940495af2b1c12a8e470bfa17d456b8c7715a14c6e56a9287157d4b7e2db8a84a59f13449674161833e05825e2c3cf178931de26a84d118ed4b76a8b8abe958f2b1c5614acb8606057a563c265059a2b2417f898506d62b2c1668ac905860b74563512d89aa134c300912ca59f0f0c1e783d1159a515456752cb80ae043403952c789a2012ca55952507862b3c08c8076a55f4abc54252b1807e134c26b80a328b54abe26884d70332057293bd277156e098c554527784e2097c5694d858a164e1a222c4450c961a6e310928d290a1a6a5eecd8524ee09ac12c8bdca4ef09a46c2cd8504e6098c5e94d8597de09846c24a2b891e124c5154ef18a8e02647784a299452122c243893a945324dc2498a28a4c322cc10152258a420bba6a5d4c51a9531de301870a98e731cc16782cd05a231da910c79910dd3b3e1e19124841b088c767820ca3e3194404f92871d9e090218dc31b25951fce38987f2a2574c6c5f45075837e44aa1c9c3cf0725412e2f786190bf241d431a44ff8e7e412a223c4ff088d37b61ae8dec978b00c45e2501f8906407a7ecc3391fb1445e2999116a01714e4805490f807a243a8eac1c72aa501e62c280788d3f1cf434f51bf81024c52893c03d224d464629e939e881f17dc207426784ce49da73fc5831cfd028612e80a0a2cb049491243c58e820f1289ed2df01a911762b8845c816702cc9f75131a58e0352870c58526a53d1629b8f44a1b70bfc8984f8385f63e0a868c565269d432e2c590caa03f14b480f50b388fe4342271c52d09c540f61a982929ef711cc99e4f77891642ca76bc0cd28e138ae2c89190942314c45084e1d80fa3dea1e2c7130789347e2c591be95fb1d8c7b194b2955f4e8c1784947807e4442488c74121c10a96135836d0d9a0a9242bc81710e219c23cbc5f30822215c36587970ce5243e2ff91d50411243600280032562391a484c04b0eba10d48f89124920f163486d49058b4215f428c81e091cb11bc4a348b1a4c222c436086c51a3d22c667386bd19c91df60bd93b48ef70a9476b8ec48edb0f0c1e044db8d6e535a20cc3650d6e04043be94d70eda44f20e6c5212079061e39987810ef50356abb84db039a035446b88c70f161ce434392db22e9059634391d081ab05940e684db2aee061c0e388f911ca008400d84190206035446b91d911c1035620c82550026008420680d511ae1e2c45680df016e2e5220cd2cf11ae0d243c588f111fa14cc9bf870f10a2212c3df914105ea) (ReplayFast.packedGroup 6 0x426e0b881b0a083410484d90f6a4832fd45ca81111829444e00594ee9f2b1b2c68a45c189421702070d30501c107ee0fd924081c33e5439c9253068e06fc193832513c227744ac82b10566444c1a489e30e1e0bec47689df1e9e0382929cf950692278c4f0870f12b2277429a800912f2494c0b4885110961efc17d872726be0632889c2ff22254d469a884c6a7af15dc2bc8324a79f1594951c5770ead3e564cf8009139227742c1895913c20bec1a789e30e6244dc38789792a8e248c244910322fe21343178efd0ec61a5495189df0f161bb43438f94a5470d34849915d13a5476608092f294bf12748b4925514bd444e1a88f88a17b15dc2bc917480134c140044f8da54655ba57ec69715f90026206800913b93d063c689649ccb278c9ad89e08013272473280089e0314cc7804e65a3b20d3c9e78f411cca25647c689e3135e277c1af94811246124ca4589e09f1b3d047328959035b0c0447688e9035939967a089e3279e277c29a8e651246124c726884d10a23bf440f89e10e6222f44e98401020239d485e8f8d13793e56198898c9ccb14d44f18731279e277c7ca89af0676444c3b388a710aa28447328592a2271a5434b911313a53e56aa38f41a79e277c4f1897927ae13e44919569135e3f6423d832f1e8113e6969884d262213ec27c8f94a7af25e419f93cf13be25648e992d3114e21347c38e4d1422274c4918f3f13794f3e8b391d9865a26ba7a0c9d327c2263266ed1d721de07924b3c5670aee10ea481c28d026d23ae0898cdc8013168c4e48009133e23ac4b389af0666263448194f29ccb11ec4de8f3f13a5259e4e4899f11d627844d78fb713c6164434282f912ce0cf49e749678a66152c73248eb801227244cf817311ce248c4f0853323b2277c2499311109a21444298eaf1056212c44088eb12ce278a475c9df13c23d044bc83530e1e42cc4e988eb13c21644a2d93fd053e2632475c62f0c6623ac4de51d9939247644cf4e659cca44ca867c30122993ad69a282e901260ac475a90cf2805476e04682329e931a142c884b71e9254a421c4f61859e0b64899446988d20352778c04d28e923ae24c8ef091cf0d14a9b4703895e4f5a004c5a31392267c00489e11f4225644d785a3040225e4a1d888d13c6248ca0486950ed6476a004c9e106862564476834f0e7247644f189df0e1e00240df8ef703de0c94193892305620acc17d880f01c3436c4de400993c20d3c4f1870f23b2277c1a1895911d223b447588e70b4625e4a2d898d05f63d3c4de800913a63cfc24c892303fe124c14f8ce280130bec0b485910a6a1a5c23d8f610b261bfc3818701109a21444888e671dfa521c3df8e5720e6038c07081890c2e1cbc004545f88f6521aa2dc691298646f412294559d4e09fa7e8c0c51fa14fbe291906ea7d310a414353cf92f20ccca5c898ca2931e2c8a34f01a6223c04ab145538aaa154a7bac0951ee941962c590648aa7154c85b4f87867e45222c4c5891f0d430e2b290c2a3ef0d7c8fb4a3f947e25429ddc48124d5494e96b85a89a8f0d646a351dda3ba10049c34d478d5a47da5e4cbc904ca494a5e4cd4704d22f22637cc6f05b2351a9cfc541033e52c299ad56704be4cd264ac2bb059e32529c9d37d107e0b4a9c3c00b002a03629b9c25f04ca0b5463e53538a1e14443164b9997322c440c18be49b7f524c6df534f8e720ca25f1cbe904c235fa562cbe3158a36225f1c25904d22f8a99eca8b05254cd6ab382591a7d350e6a18f3584be09946674d43996209646574d37a6e63cd412c8d489a630e141c3846101a92c0e5818d3104b209ac69b4d319a86098c6984b0384ca09c4581531b814e1ffc96fc6610eb10dee1bd8252a467029c91952dd814e094a967ca8b0dd94b2e2c787350e0e1d5a963ca59003a00342c79203244e14fc89252b78a9644ca545c6ad01aa2a2a8ffc68723fd3c5600f92b697c33c54134825917c131fe9638c7f19014b1e9c98c7f859e0aec63f4ac584c22fd252fc5770d4a3f9252dca5b14be09845624a5b84b209a452d52af803a003c06c52a789a253aa2f4c5e90e26009c15a86fc8343176c38c933483270684a4a8192a51743bc743527d81e2517a928c541239143f60b982e9276a0bc40a290fca46700fc06c4cd7aa3e335a8f5c10101a9473629985a6a393163c8a1d01722850bb60b981af0a220bb28a1d52b1e2d44d60a481c4a25b08cc896812d007e2002896c233052204b44a34a4b801e0524525511f803a003c068510f833242ae020815aa143184489a509d823204345c9508d8d7222c283ac6b30e2a501a457c8af1ea541ae24991431c993ff60df83269cf700749284cf18af615a48e640f981f239ea669c591221d33466788cd3061633427dec171223d3dd62a38ffc9ec31c3c29991811dbf153c7b54ad3a8e6407a42bc5f710ae2b4a64dc32d134931de35f86c719cd2c763828f711eea139256cce4b16fd2b5e2c793ce91071c1444145398a72207c3df90ab07a92b561ae90748cdb1af43364ad38bee00dc1c84ad195a2044408c8b1c95a32cbc0878c2a959f338c59c811317592b364ad848712b92b262e792a6887b164421e4ac78c0a3a443244ac385c6149a55fc7b111363d82554c591087524e649c8d1c8e7b1cec39e8f0d23d52a1663993a51a9529ce108829294cf)) (q (ReplayFast.packedGroup 6 0x4a8e2c892a315513fd67fa8f088ce71a34956466f8016005406845c58cde171433946998c961a62accc12d238d0aa615492869d530e5c754515f814e09d48af42298c3e001411452838e66473a265c3c309952d4e360958680c301845a94ed99db24a0aacbc25501a1053e2b4814e8057016401555958eb242a62b390a8a1f715a487d55939df656462bb843caa3705bc0f341e3840e078a75ec2032a3528a62488a288cdb3af433640bf813e02fa0d9c2130365537628894dcab1f35544ec54f58b4253d2ac6d03f03cd562e44d82eea47f5204287923e81830124028843e817b02f400180c08583040cac482c0805700ac0394079935626a44d68079135d56260328102ab0f3b64943558587861312ac1c3c3075156061088e8b0cc155fe01780b90fc155f64c4846f1315218e1f38ec888a317d430f845110c6219411387d5045200047234a2b8dba433249bc9371287122451548e591ca250aabdc61f0c6a21243f652918d7a4a4249ec00500e502fe01b80bf072124de49b8487127924de4a1848d126d42ee30590baa4bf0f0c26151e7812e32cc32391e68b3316644db45c18a861702516d25f145a120c51b4fcd89062502436d36d01ea1ab443685650a1e3f32abbc97512e60e2c4bc5459a8b2257aaacc97d12fe18cc4b94a1f93d61a5c4ec4a0f9c9215f2503d44d132e0cfc4db49f393e6287c19c8a0e93e70cf419f8a0693e327c44f9552b84aa399c3ad866116054e460ad88452721418e01f906301a153c61a694f0aa4f150480b952b2a452b4e0a2923889c32b4c27053eb89a255620d6c6970359442eab7863327d52dee407850716f53fce74595269c0f05049014afd8e260acc7f943d78c6614dc248870f15fa55bc1d88e07103e04341eb45538e1e1a5c88583b10aa5442e38785970c6655bc1d8910a8efb0d4417f877c96470d7c0b78561164555d638c82f0aadb1ccc9ed86b701aa1acc1b08e71078a485472a8f3b141b1c24506548582ea06ec79e4ff184360a1a7bec3030a823fc47be4eb586060d4c75a546993ee39c287cc1230529054e2c8868522d2413c0a990f90eb51a663108229290a1a62043c08728d1483606b858d241944968928286a647066c9915567896e1a1437755658d5e06f41298290a8bf1a5ca2f5561854233b21f0c3e10c9152de3c484a71165526633d8e55225e52628f5c35f29b247aaa33c4771c0f18cc70351eba8ce47aca5b5343a592485472a4cdd8b6e0fca591d34302de33723e6cb230f9933761af8cdca36f0cf48db8a0b114e14143e781ca9c0f1a5c36a887b10563bf470350d1894217b435890d0aa4f45cc193551d81ea535612291f986a60a428c8c8311dd5427e84f9190a03b4074a8f504b8d7a412a3cbc5790f2d468e69891f8a327173c8c94d478202351a336c5ef0cd90e4e2f98392a2af0a248d14947870a455a457c783115d1f8601787e0824304844a347b386be1eca133c5f504cd26be00489aea5ff1504a8e445d8ad611720c0c53703011fa690a87e89e8b12447a24ae58a3e2b92868cd3125fd1e5e2b890d084db09b43cb47a38f460b4a8b6c15529a91fae23c87ea9d7745b475d810d2a4d55667259442a3d307048f48298964720c4a8f43c182122c8a0cbc3c1032d55561b082e89e17405caaa47118e223c2aaa9c3650e790cae81f832a9087210c32455478e2e136a890c157224154fe0ac817306be33740b7815703364ed2549c59d0e322a4aa94c35306060da2140d1ed24360a02a8fc3ff2a3d455e2ea85e722ad1a8e3c086a288d30e141c384688ef31ccc2c78ad7141a3c8239ec73d0ef144767f28d1e8b1344743d88588aa4b14c42d4551f88da4162a8ec159120d19f62c694190cfa54aaa8bcf0d280d4fbe24d840106b204049f78462865706fc1ac832aa9ff3ca4786432b865643c2828ce8b20a1471623791c521ba16aaa77c05107e953ae23180d4a9b7144c0ef54a9897e52a2809d0130b753f4e295846d1fa5535e06a91e893ef15a42bd89f69fe33fc4a01515795160e1c8ab80d4a99f15d40f354c5883e035aa59c04d050d52b60799268a95718ac7464f1d8b223c720f0c17b03c1520624d90369cdf06fc1ac8e6ea8eb0404a735439896a50e2a39c35f295951c607a8290a8ab06fc1ac8f3ca0670ec4236882b20651a3e323942c8cfb1a3c33e4f2781ba1a5479351f581e647d479252c58e2e0d8c962540f86ca45c48eb80d5251545c61b284db020214940f24f27a2e23c9a9fec7330efd4ab6784867b1ed145c61ae852520dd433e0bc930ca167107c216857c9e1b1adc06a8f0ca02715a40ef46438d06190c37948b5916a1f0a7bbc6ef0b6e1bb2778c35301263bcc181851105d208cc77894029edb100482786b10d6a503c2f68e571ed9399631788ed86064ab2474c35d21011f6e3ed91708cd31e0c34e851106c2404a0d6c47123850386a6d87b08013038400481ad12f1002607090cf0011169e203866480130384732830106860ddc0708173060207e44ee80091392160c4ef84871cca0d244f189e10a66169c4298881109e209c426882b1d5e23a447681f5124642cc4e993fd131a0a7c9368f770cd20374a9f4e65933e277c07081f913ba00244e484870b06278429985a7109a3bf41a78e64a7fb0d0c73891bd048a15a45579253a8aa399a90fd21f04fd) (q (ReplayFast.packedGroup 6 0x52ec0ff834f0b4a25ec4d089e913ce279480484fb27ee18bc319934b013226fa2d2c2ff229a0d3c2d289a512fe27bc49484f913d516961a582ff12ca1694004851d8a82163c0b9957529b20ba49da82f1004a051415a81490a3a13c456b84ef21aa1d142f692a70806003c81c45a586960bfc8a6834f0b4a29143878581226e3944428884b109e18ec299870522021c7c0a690d52ab1291617f914d069e1604ae78a059ca2213c31d85810e0a4404a5f814d148916962c095cf1ca2213c31d844d8b0205cc3829101029a43544e282f10e1a1692140c915123244dc495411ba2ea07040da856905fe52ec0ff817306961ce400a91bd048a53648a6834f023625ec49289e913ce23c44f2870f155e4d148e88e6724a60a049b58291288652bc37f869501f602044ea934b08fe1134a228a050c5e22247bf411ba2ea07042b482ff297607fc0b9834b237a0914a6c811b11f22abc9a2925305024dac148869501f6571208dc2ff297607fc0b9914d069646f48ba856903820d3c8b09413254a1ce44b2870f25aa150408d93eb23a22abc3a583832a45046e8ba81c1048a0bfc1a594d9229a52ec0ff869129864bfc8e886ff016a4dac148869501ba046c47a80fb2b85046e29984932622214442c884b0f721c7c9af811aa5ab14cc8ba856905fe05cc1a591bd048a0024a2d92531ca22abc42888e110961c1473f871f25aa2372a09c24529b224a449388ad155e4d1492982810522037407d95b7124252d4a445161848a5364495898111fa2abc9a2925305024dac148869501f61dac4ed4def93b2297c4e74da7a43647b41434c9da2ea45843c69206972b1c3c299917f0a9e3f6a519c2c71b4d28a64d289eb09f227ba4a1c943145228cc2428a3a8783504c1e0810d02262e5264acc951bde32729c1c08527053fce74587b1004e0c9415b8ff29f173e2c4f7509b8102426a7f8c6e92b39092e7f8824aab9f27b44be9137134551fe06e947e89c7053427155c3ab862792ae6c73f0f620c9a917cdb10622362282fc58323013eee2c1905e9f0714cc42a8b6d24523eec91789d09e7f11ec79f4df18b063e0a6c8cd911be1572e1628db0ab93122424989ccab8f013c89253e9884e4fa2020c04127215716494897f0ed6276200ac021002a003400e9378ab87275c4be876b124d56de23d849312413a1639f8ef706ea3a123ced2050f3a480a125d21505060a1c125824d043256daae0c291024e4d2a9bcd21526f145d639c9174811b02343f4545b868a516aadfc49911fe05cc2a395b8a10716448414abf8192030c55f9320a0b703fc82d55bd870e4bec06a437d83ea0df2addc62f012e4d2aadcc5911ed956de2f6889b2ae956d61aa8326a37f0d5490a505b877a46fa043c1bf02de07a4781905b0126021aad9c10121a5487e90f8286875b009c1d690e6ab270d449454dd18d7a37429ffcb4319da044c5db52919cb231ca8fecd3726362f2a869c2f10a2253642c78ad71d1a17b4149824921a5457634a915c9eb71bfc7ad51e98d0e0334ac951259d9244928d9c48920cd2ffe60c8bff0e3a308a7d5d3ff1f553fd623891b29ebb15047ae47b788e61eda0e2c0a5038911463c08ff484af095c2284a5f94be3bea863d4eb218d28b6a7591fc913311b444c4a27944e28b2514c105145147762f79290a38b05f403450bba3ba19ba4a3c435217517ae2f589468cfb176433e4f6d89323db2894ca7323d12abea6c8aae949700745254a5fa262297a87ec30321f9064e0208192963b14b458e45e98b0647122f3c5e70bd1215e2088856a1df040406a90ee8e871d0c8945047a32e4e645dd5019853240641484fab8d0a1644823849d22d23eac7fd508f8802126473a908f1ff556c629c8850ab5f1a5472e418b8b3a4ffc87484ab26da03d428a85650aee062a87dc689019a12dc87d54b1a6de25eaa2ec4bd29625172590c433164156b654586eeab5711f450c5543851e1bba869ceb70cc2434c17854b1897a550a79fc95512a63cfc4ab542582022482a02c2011a114f5635b89d6a64b2b344aa5243990e371c26e8de0830301bc0c050678b0602dc9214a13891e12245094029838e00a2819c6b727a940c638289ae91330e2c2c288988f7b40cc41247958f2a5014379452b8a561ef23dbc0df20621edc05b932487830f0458d4899876222627aec19929613b7e9118bb69d270be4a0847eb8372265a38dc2fb0d2e3b7a2abc3b108f2165429d816901be3d743f590670e36155a2ccc5991365018e0318e92a2db05cca124edf8a761c3c8b687051dbd482e282920aa3df12d42204f8d8c6611dc7c64f8b92c2057c4874eef8a6e3e2a230c6b71dde11825d5c97d13464dbc4ae433f93de269419f897e94932b8c524811514b92ea62e891ee966b15d45bc4b3399be2eac0898b3491d72ccc4758ba8a517475c94555a982be257448789deab4f27ac4e6895d267e277aad2c69712ad568e14e82a1122d568623f9030ab3f11fc96c4ac385ca2b0aacec6db1a611ef62c287bca6072cbc67083cf19c94aae0b99302960f044408b8b068fc304545c7402f805e0f4495587e0ab3723944a4439380620e4aa4dc15f029528be2398489144128b65178a33147611b451e41c5a23e0712513ca27145905d60ba949aa9d70e141c394ea88ab115405952ad86360a627b7c0a71edd) (ReplayFast.packedGroup 6 0xd2c76084f9288e26544c1896d13264dbc4a644f9a29a16941a78041023613e2389d251108513e64ca898312da264427c89168b4b010408d834d22921df40f585a5129a3dfc47345a58efa07ac0f7893b069a45240bd957529b21684020811b0b4a23d44d189270e6227ac178870f22ba145c4268efd0ec61a5414c82931cc2075407b8eb70cc2174495390992b4d16961a6817b008216940f381bd0cab046c80c45a58efa07bc49d80dd0b4a24a4a12853308f6517c7a345a581ba1df40f5834d2292010414f926d020219542d2895e8cab05ec1a682f10e26035476082e9127655d4a6c804102363934835884d00d6517c119934b138e181c32a84fb21051df6020834d23ae1df249dc34f0082269c08d83311329239e08d89928ecf25f44ae934113450cfe4d2895f13d60cfc4bf8731226e474c2c188a7139e3e1c3b393b113b122ee19f892913de25fc47b8a29226e4e343c585831bdd0236aae825919ad01061a482ff0236010445d80090082023417f834306ee07d490a916702360ba415882b31d4e24ec7c588e7049e258c9a586070442004c86d837d2792037407a8fb513b2406c4ab49638266049ca75917a91cf0bfc1a183770e72459c90095c105220a4c3ad80f50ca63eba45dd3452391010604682ff06860ddc0fa921502360d9c0208963046622ec093829091770ba49a28233049e0ac45b7917a8083023417f834306ee07d41bc80410465186e1ba821d843a09941388ce6843b32c41358cbc80831ce4096804117761d2c63940d784e6378a046c5a3011a035c17f88e703fe4b8a06bd301011b0d0c8a4808d05fe0d0c39c85a306ee481c0ff832502f62bf4158957501ae3e3c90a92750e8643bc06a821d0bd9035e2d182ff06860ddc0ff92070e720d0c19282b105fe0d0c0bd957515fa0ddc90a92750466186c3a180d5221e44bc948408d86860bfc45d811b24a2002472888511096213c31d8b7524a205cca9c9575242a1ce4174934505623a9c04680d713250236779870d0a524404382814d0e3e4354a01921724ba023206bd01713d623e414f908301ae273ca89939d274e44aa5bac5811256249c49491010e0a0534a5f90d5123922ee45d8343023635f448b89951322264c5ba8493001240bc2c08705029a52fc86a89869afb0bfc0b99575023608cc896861b01324f4c5dd4c8f84c235f25d5cba704ca2e825bac30102e6163c08d9251068655d4421c541060208cc30d80991085092e2a0824a93fb0c0408d925106f208cc2c792510a8206645ba84f10e96200249dd5a913d520065dd88011605239e74292c489db4874abc437d8c0e3aaa175c5350a62254a125c1592815046e8b3837d049613b4175811b05fe26844f3895b069e27a4a7894b0849713b417588ef11e247044bd834913d2046c17f837d13ce256c387816922820d0c971907704960022276c1fb02350df6175811b05fe07e40fa837d13fa27941bb878513ce26fc4f488e7134250741a6897a84970f1439c84ed0e96092c49d8123025a471429087f889db0f1439c858f1cce39543ce85132ae90bae7e6811b05fe3e0c3af94f105d6257c4f5897f09da269419f913723a6160c45389cf1f0e4f844ec44ed82360bfca78897f02d238048ba94d51be2273a175c11b05fe53c47c18fcd09da2eac27685331f061c3c08d82ff29e23f341758c8f05f63d3c4cc936f12e5323e4a5894f28b24fda175c4ed1f061c3c08d82ff29e23f347e382fb20360024ab582eb1182025c41089750b06121c9ae917e85d71c3c08d936f02d20bac4cd8c8f012e3de49a54fc78a66046c17f94f11296253cadd93f689db046c17f94f11f9a13b44ae897d02d238048ba94d5139a37c60da80dd208a4d1a276c11b05fe3e0c38794f11f9a13b47e382fb1e9e25cc0b48e011be226e27e3c953091a49ac426882b1dfa3f1ca8e895689db1ce41a18015242a046c17f92e322823e0c7e690bd203600242c7956b09da14fc848874b1b4e226caba87551fe542f629985a30236380485e94d512aa4c9497d80dd245251b44ab50918b1e1ce43ab83730f393e0e7e6811b05fe0d3ca7889ed12c227bc4c0901b05f600242c78f19138a14fc7c18893012e0d2c9a582e90c5e4fe49024fcdaad2046a7cfc58d2a45323e4d1848713352afe2388ff50d2e21ec368494981ea535a473c8e70235250e246930e9277536449d8abf049524ee9c880c9296524de4a1893712763f344a44c71991e0b3416782bb18e13d06848853d1f3d32762c793c089f715cc2b6918d1fc9046e17f8f4109f6279c08d834d05fe52ec0f58c9d09f6257c7c4834f13de24a44f58e4d109a3bf44d2873102f60d343be82f11cb61c340808a1f0ec513ee17f811b069a3e2427d89e52976046c0f58c9d09f605ec17f834d05e21c4c28b82e92aea3e242d0834f0efa4e9400e80250376396c08090d30012256c4f4871b13a945769ee9103291227044e6847d22c6275a27dc11b09f652ec0f582ff069a3e2464e85a51eff0d340bd95750b420d3c174877d0e5200740128145056a06ec72d810121a6291680d80088b4b14cc1a6834f12c225744a793110e62213477e88bd20e645744ab44fb82360d3417f94bb03d632747c48913115a0d340bd95750b420d3c80d800909a20ba43be801d028a0ad40dd95b31cb5046e08d82ff229a)))) (q (q (ReplayFast.packedGroup 6 0x22041b389910f22568c3998fd71fcd185e3e1898f0b4a245c82786950b22423c33386851322124cad192128bbf1f0c2e2898e8b4b1f0c4c785a50b8b01044c245a5922e263c4c5847d0bbe213477e85a5132a17144c192f1132517164c585a5132a245c4c785c512da11f42ef885110963bdc4c9870f05f23dc428e898c8bbf52244c945a5922e262c4c785c512da16940bd90791322554478089928b4b262c48b898f0b8a25b472e83671f2e260c38b817b06ca1aac4c895a32602081c2d291570616333a2e2c76b287a4e3434a8995067250244c145a5840e07922bfc06f27ba123cad8451d931e01044c282072a7623148908f8f049643ba195c24f06550906120825a89f309641358da4898b13146b382631a71131612f82711b49130e2c793ca85cb0b941708320898308448b9444d864e0b749a74445946a26ca178c3310666265a05ec0c5080a10f2019d4911bca38fc3678e38800705cc2a084d1000649441818033231a08d2019c71902e613442a082ef05e22a4c2cd859f006608d4119863f0c82024c49684c915f20d2c3c8403394ae2ae455583130ffd000e38c85db02e6163c00180331cce13c49d29246806700cc08d80030b1e15b43ac92990c7e1c64019811b0006163c2b687592532146c9bb40338006046c2a084d102e62a4c38c9001231a149c31583bf00661bb437787450f120c0c17882ef0472024c26180bd05060c4c2e5835f1ef902f62ef85dd295e107c0a492a6806713442a08173231a00cc03ac303046900ce268854102e61c64293862b231a2a4c18195750472024c0198275052a028c1af82c0806715040b984d1231a0c0c11c80930e320bbcaba85270c564004001811b04aa2a4c30b824b0b1e0a0c18985cb05120d7c8b69483081a3df401985b700ea02f4205c40b1b9a375c35f8dd88817102c36486c31bbd102e6e88dce817b249c05e840b1ada373c76292210b89102e222840b17e2042c623444597de042c622440b8bf2412c325886b08f2211a05ecdcd1bae376462184451add01d608d80bd04b6249c03a836d00ed096e71486c70d9a38ea05ec0bd0d96090636286cf1c6102f6493807706da26ca03bc077021204445fd4077989a045c5c8403382360954930846b006501d608d82550ef627ec51180df186d00ce019932d059e3232019c0751d8a35e45e88c7b18723a040848033013a096a03ac7df0f5e218403a8077021202f203bcc1f183217e4610407598b2315c2fc8c5a80071504268817315261c6430b824b0b1e1a1c348800324c609ec181851d05de1d2c03a9001231a520c11c93230126131449c4075823609542d0859b14c62b6c560809f047a0c1c2e58f7c80071a44343811b049605cc2a0858f09a201dc13c80032a4613e49ef400380ee1a4434387190bbe177412581730a8205fc2c784d10e961d240018e4b2002149ca4183bf02ae4c84722400384f2095430b8abd15b6102c582865115823b1443487df0fc629ac3ea8ecd0f564a541048241149e2bdc001800527be0f0c03a440b95e62af430b928916022b042fa8a4d121a293c11e929515da29ac57c832d0d9e3b6203bc7190bb609f403b828b048a0c0c9c540778b1e092c348827d0a3a1d24205859b0e961a1c12a854109a205cc549817f09b2113426384c1020a02541e18abd14c62bcc5278077224e1e9c57b87d5204a099c580451d8d221a1c08d81730a82163c26884f12a46571c27cd0010ada4a643ab444d8a8213440b98a930496163c3a587490d3a102c28d8af3160a2be455e8a630d8e289c08b844d05aa29f2226c54109d63fbc493440b8a8213440b98a9301661c642ef85dd2002149c2be9483077e02c47c2424b82e6163c181824a867f160c3879180861f1764549840a8503098c61841f583ea09c41378bb083eb2e841398cbc839309645cb84dd17b1047e134826118fa13746bf404185fe0d3c2d2811f1302072449580410b4645341a5935913da28a40ff877d2046213c28e863b089a00220e4c041069e047c4d385a5130206e48b389ed24e625844f7816903ea4ea4320828101ba03d40e489db1d5e11ec653428186960a6414886550cbe4d3435c41f589f201041a785a5023e49cc1a5898112c205a44f7916713da269c0dc89c5142221344298eaf1102072406e82990d2a0c3a08fc1f524e6047c02081f522ce268c2d2896f129e05a419f870f148a14d4140885110961efc17d93488503232c4678a1124522664410899a83eb16942d182810082047c27c914d06961c4c4d189a513fa2814004411f8b4a0d3c020811f1176047c02081f5067d047e020811f0afe07d60fa87128aff01042d287310e1e047c8b387671086252c38785a5069615fc918884d1dfa1d8c849869529a625da2bfc34b29b21694461857f0b0616044ba8009104225cc17d8f1890874dbc89b92d30b062134a448a111e7d1c4e1a590fc823f16942d1811f050307fc9ac411fa29a16941a78041023605cc08f8281069655d42bf85810e26002208fc1730e1e14cc39884f90b4a1df442688591dfa4b4c3dc90610ec62304461897d066e1a5434b957509260a7c14c89771d82037408f906700d625d4adc8ea28efb05cc2998e510b5252249ee9311001215fc23e95c9138223d447985411eda275a19fc5a5069e01048b3833e89f316941a780410236) (ReplayFast.packedGroup 6 0x4de2043c013010d283e009945c941b004c945445180261142502c0132b0127f6009958a93f7004ca7a4995802656324c9c013141926460099342931f004ca4c498d80263ad24c5c013164526260099050930f004caa949858026434233ec0130cf9260e009911c92db004c894477980261de24b1c0132a7d16260098588929b004ca804673802619ca070c01301c125160098fd09283004c878473d80261cf23f9c0130fe524fe0098aae8cef004c33b493b80263f8249cc01322f51a8e00986a2925b004c81f491780262b9227fc01309fd1fa600987e8921b004ca4e48ff8026510247ec0131c2d23e60098f4a91eb004ca3048f180264d5a473c0132745239600993209137004c44d465b8026196a470c01321311ec600987b081cb004c07248dd80263a1a46bc013225d234e0098fe480f7004c03d48cf80263be2463c0131ed123160098f2a9187004c74548878026221a45dc0131cad22e60098e548bdb004c2f640278026009a456c2591b4507ce6eb81f31b7121a600995cc90c3218413282711bad21866b2826b1a81211e1318d829087375c1398bec9077098c6bf482184c609ac6c0480182362f2c19147c99b7a0b5c69d47af8a46144c7fc4245848a0c8a0eed1df120a0774729479f8e52283a3beccc104be33623b3c77d0ece1e7c239847d14751e7eacd877d928a1df423d847f12811df64a2893f092628da3b3ca3d11ca122451c46938a2214841fb842707f11a1e6c1826917b5194616985eb8d0e0c8a00cc0190035178e1998322804714cc19e92b680330cb446587390026008c008801906a61fa22eed4490645175638b821306c605ec179401b8036234a259ccf106450e1e108820f272e465c191427f84fe2c0c191401b8036046c1918211041e2c0c69b820f04260dc41c3401b8422084c190801b11950e1e3a58d4a870b530c19143838ace478206ac0130422456a012c7810de500862e593a50df61d6a00dc11b06620c8a009c0130ca2178a009c01b0b1e004c25988c280270084009801b0b1e23e446b88f5004a55acaaf88b911ba4ce447840259f62006a010c1c7002623e42ee85d500421df4ade888d227a192447682008043235c47e801b0b1e23e41c1889d1172548c37f8e9280270e1406a90e90026008489880d301aa0e1c1c285d5004a0c8c85c82210ece11a63748bca804b1a4c00980212262034c06a801b2296163c2ce811b02ca1ab42f584690f3e080c14480250e8a28c446b40258036163c1c18013004a489ca91815a8d27004c010913101a61a4c34382828d27004c010913101a60c8c3498ff115891a4e00980212262034c14146518f92006a0f9c71d1bc1006e0f9880100260094010801b11fa20ec47888f90a66394442880411096194446b41f381aa0e0c0098025004217742ea801b0d2607cc24d84a10c9223e441d88e111ba49741c58d0d0b6e38920f9c1f311862004349913d01aa0e1c1c2918b10421ebc47e4821a27a34c4a75828d11ae004c010811b06461e340688ac48f5f0d9c19e88ad0efa23e447a889d1b8222e424888ff11b91a4e06a84a70f5d07ce41081f30bc7010447841f39042046c19180d50026178c01280210baa006c2c5878d03e646d48bb85bf2572126c3498fa290432084478858b096712cc46b832d119d2086ab988018e6650c406a4347868e3ff23efc2711a910a0e5ee8283064513e627c8d8904c6378a3e1d2d70b551ebe3568d308efb235c45682a111e91d9e40083228ec709e48104713885e42ba142c28517720c8a32ace05059e327a328c70f1ee5185e1a995751df114a6294935b1142228c31d884b1ec244022efc6b529011696386938e8a3b4cbc3dd90ea86470c8c2d285df0a3a25b44c987c3005114761918e890646177c4c2851d066e260c19d899501e21eccab294a48bbf0c8c02081fb131d169628e833706461694a9b89848b4b16944ca851d06460cf419d896d2a6a260a2d2c3230b4a46c44b645a58a3a0cdc7af89850646231c46283391d6a260a28ec5a5008214742d2c7c3131d14764c9851d0b46261419188c52a7a260c2d289950bbe25b40148617132211ec243848d13162624adf89868c2f1ce417c854b0a660c8c88b91330c5e1bfc7cd89892afa12047ba89868bbf3a2419145a5aa7a260c28e85df12da16941ae8f231321177e2d183230b8b4c0401445a5864611ec243848d131626247a689868a3b168c4c283230a3a26542d2817f132600a44b6832d1f2e260a2d2c51d0ca2265228ed13b130a168c19188c7118a14742c9884d10a221644c98efd109620346c9948b05f2445c8998f8113060dbc37f898d1d121b14488858f12da2644733802900063f8228ec53313250c8e4c987c3131e16941918041130a080c28e898d0b02551c93a89952086260a191c5c5132a0c8c81985a48b8b0c8c3e1898f0b8a25b402089852876253418182f919fd171619187c3131e169448b88c500823bdc4c289832086522c2c184931312297c4c843238f86263c2e287c30bbe26242d2836706461e4430b917112d9185e3e1898f122e1224299922d109a3abc30b89831e261946980894c8c2f1c5c9c785a486471f0c4c789170bbe26242448533245a21343c089952916260c30b832312d9185e8fd85a48bbf177c7d585a48bbf177c48b87c3131e185c4c393dd10a6)) (q (ReplayFast.packedGroup 6 0x83c4c2875b0c223c341108cf10df203041418ad516dd261605e87330b220d94078820f0b4222ec26a8c31130a10749748a2981b60a4246ec0bd06ca03c410780c1087210fc09888dc81cb37846e986c91bb502f607280bd145121762fb885c817b02f40728af39b0601245624a298d2203341414351837e56d2072c0bd0b2203c41a880e48f6706fc1ac91ba86a3360c0068f8f1499039605e869125b61eca05ec20f017a07bc1a88a2901ca49f236bc6d713aa11dc4df46d7891a11ec4dd440b8dae496c2c9425b93d21a5c4ea40bd817a164412d94970f21096e12d80bd08161e42175c2eb0b25152e49681de881716440f884b50b76144c781840b0e8e2bcc70e854a95e7144c2bc952c8817102c25a8441070633c4535440b8d2239c212dc0bd1d8e555c3c8424188160904365825a95db176420188e095b70a2c4ca40bd95b6393410780f1096e261434480bd132a033409b822f2ace0a2c1414adb8d0a2b6c64e945095b7327425b86850b220e0c4f6ccf10eb526160248043026d233e31f82388e47327421c454b8b42472c1078027128a014421d44df9dd2137a222c8d306ab22e43ad424b84960104579424b936627b4125892706aa0cec19e89a31d1225f21aac24b15f2168c4f689eb0f220be4299870f065a152c7c089a30e46277c39c8f5a8497092c17c89ea8497092c4f685a313d61e443878533065a3e044d189df0e72163c1aa854b1f210d5619689a3067a178c4be424b93da27941258444850b47b4142424b865a268c39c88f313d6161c29e83c506aa2bdc001824b22420cf417c88cf1cce3c8478b8a370c1622e44e68ed50f6e26144eb48cf86a6092c89087390fd2000c1e2853d0dfe1c24a0885ed119e0a6c126867b25b60a441818081242e426c0338ea30fee33721aac32d13460f1439c88f313d61c3c2c3853d09a2166c4ae933312fa0d540df817b1f1e1e74953832701ba1bfc38483fd0cc651f42f688891d2a40044158ada84ab095457640d184aa0342526c2551499130e12a92dc8647130c1914e8584aa411a6d3cda7064528ee51d8322898313041914e7384aa450a738d439064528e651c83229cdf487c1914e61a7d20c8a00ac0150645288e51183228237046c1914e57a24a0c8a590c2551641395612a91fc831709540c54e53a3d20c8a726d0fb0645391612a9062831f09540c74e3b84aa48ca718c2551edd071612a81c49c534a0c1914e2584aa531243bc25510ed385e12a91e6988309546204e0584aa549a700c25524a137c612a908a945709545154a0584aa28126f7c25524193766a6a83229baf0954785499193220c8a4fbc9f706453746a348322931f263c191416582ca0c8a6e0d56d0645260e4c183229b4b541c1914da39cde0c8a339c6730645367e92983228c87190c1914d89a39e0c8a036c25500d9361e12a904c9b0709549c94d7f84aa4aba6bec2551e2935be12a90ba9acb09549c34d41a3fe0c8a69cc25526350dee12a837a9a6338041914ac984aa2b2268fc25527792b6612a8ad89a1b095491e4cf184aa4282090c2550241335e12a91c899a7095488f4a4b84aa292a06dc25501b532f612a912c994f09549cc493f927e0c8a33bc6770645327e12a90cc8f4709543d14c9d84aa405a63ecfd5064531ee876832298b753cc1914c5984aa3ac2330c2550cc1315e9b58322989b3b5c191483f84aa20fa623d1d10645310e8de83229873347c1914c37a78a0c8a618c25526f92f7612a93a6977309548a94b9f84aa4e82473c8e7064523964728322973309549934b97a54a0c8a5c8c2552221210612a884096ff466c1914b7584aa2dfa11fc23f06452dbe12a8eb6964739c41914b0f9ce60c8a45cc8b9064519ee33d832284f709ec191421984320c8a110c255044109d613a832284f309e419140cf819e0c8a13bc277064509261248322849b09341914247848e0c8a063c0c706451a26344832281b3095406c425384aa094a143c28706451a3634683228437086c19146838d060c8a10fc21f064509f613e83228187030c19140c981920c8a582ccd306451a463488322888b2bcc4d989df13da111419e89eb065a0be4a6589a311120ccca7e932b06461a54a3f444592fa0ccc3378444960305ec8004afda4aa1c249704af9924e2bcc4f28af903ee07c44f5895d136627b4999897c95f3279457989eb111a2be2066c0cd06452be6a82897c95ef25f45728fce95e74c144f24aed8aea15bc2bd80a5247a063c0d4466fa9720c8a068c66f01a21ec4053832695cb2b944d980410f1a2792572c97d146a178ea5c85e295b7275c7ab89c09583531c0134aaf8072096412f8aac94fb54ac053827e94d7162c3ad4a6384d209ac60b4a5fa5762802522cba704d62ec20c1c183147b28f41348259161d060e0c1826904c229120c1cb9904b22f540c18b96949f2c6c6058bd1178a3062526d39925bd29166bd818318f928f6588826116ad211e51e88471bad28f612c826b1b3d07260e4826904d6301c60e84dd173d047e08f8be08393490c139912a823f047c0e4912a83e707cc1318d871af61c746c143478e720d1a072c0cb01c9185e08d821d0645004e00986168657004c19544fb802613ea51dc0131939130600984c081f7004c07d4a39802652ba51bc013210528a60099592875b004c1d64a238026) (q (ReplayFast.packedGroup 6 0x1d3c3a3806c9c37046c13e8caf06ea04b41194e0986ea32ba068c73901a130161e883cd18092dc61e88b711c11366e6cd95b708fe2752551ca9114da137455140ff877a03fc2314d9bab6e2492616c5190a2a135c6164d358a1e144c0344c35902a5432140cc3504e20a025a7cb4f04c609c469a4b4f9b36097c6b04b45968a098c5a74281850230d26fdc767291937dea869597086e1d1c7254bd58c12327a5e3cbc704ca2fc23c7c2ff0f1d25965ea825917c91e3e3c789649ba309645f647438cb21d0a657c08d1ba209a41328259195e44e45d24dd1999e098412f8ba7227232c262ccaf31a6d30fe5d5811a9727029c0c740d781ae2fd257ec6e7050d1d063a0867695db18fc9674a4b848a0d4c62182b30ced27de3ab8e3505a5264e32c938891b30d4ca3848c38c12261a436c62f046d20f62c194bc90533c0c0ba89388ba31744576430f8ae20c3a195c2110655113639c844c8f9f12dc729437b86f6046a3dec0ed052105e60bc90e68f2b0064469474398b2046a13ed19704f919f61a9921511860c943a1861d856617b2297c2130df217b21e4c5e50cf90e0608d8dd086cf046c4fb433b89ae292a17bc73313250426239838b0212044c08687bd1cf9068e0d1805d094e04143c48367116606de25381011bed068e0d1805d020a0d9c7a081b703fa0bdc19d89550702252a19dcf6500ba3d0419d89b912ea155c4e7433b9eca01743c48f41067625cc1c0c8b5067a1eda19dc4731a3a4ebc713861d2aee344a17bc05d036e068c7b287891e820bdc19d8381134a273c4bf904113850cee4aa8953129e41044a541b783463d9402e87891e8206dc17b833b12aa254c4af894f08e6161429b838b275a4bc445088a3104e207c73e946b0226372a19dcf650f123d041c089a5139e270c9d6833b07160d7c70d43819e820e04196899a87031c3c8c142f793c227244de8c3f12b2267c387853b07fe0ec417e873106760cbc85b8fdb0bd64b020dbc1bf05ee27844ac853b036d0bde7b2805d0f123d041e482f712aa0e044a943c99eca01743c48f41139e270c1c0d3ad0e720e2c6fd42f78a5e06fc0dbc2fd0e1e017408287891e82162c45a87392a1a0a6c3ab86ff1d3a0cdc1928ea71795068e7b2805d1e8226ec4e989c70346255a083c83d105220e4415838b0b0a4fb4083951e82a30e2c17b405d80ba05443c484bf113e52a41b38f411eb23d949d6897512e655dc710846d10da25da0a8c05d0f123d0448f891512521c3c7e7891302a2460c49141519eca162c4558f410f1214f491a92cb15fa34cc84f86a70c7e08dc7bb8e730bd501760a8879500ba071c3c484bf113e52a44ac8f4112aa0d9c7b293ad12a60e2c710846d10da255a0a8c15103130cb448c4151866622d202ec78920fe4dbc37f805d1e66246202ec70f067a4cbc44493290c5e0bf40b487bb03122eec03583670f12071c0bf8fcb0b2e12fc37886951b26228c45387cf17264d947f483af070201741e481b7235e23640a889bc8f2b24a43ca8f6513851e567a08789295212fc44f89e1038e0d9c3ca886d13b11e564e7838b078611b43ca47cd8f9a4d9271ac735127537ee61c829b1b9534ce49d88d30eb104267e981090a552eee0b4833d265e513a3cac7951c410a1e5dd82868cef34cc99e8677043609fa6fbc6ad191136e602595969b1b00e412c826315d5354e0678db89a67176c2e7933c96932d245af40638802018a61fc9d308f226f2616c069004d2e2e6398d4b02be05149044b1f963e34cc1388d8c963f097c1318d52956f2c7c556826b156d2c7e132827115d501de03b8be5187e042c6da405f80be0352568ce7115a22e2c08b8c2a95a3044492547e195a2338c616810d167118d63f080070c6a2c7a5c9c1690a7642d47f44b1f97262c7a6dcc219050d36be25386ad1b5e1e246444a8f8fc208945c98a8f163d26166dc8dce8fc326143f042b5950a0ad46a54df59bea09ac1388b469beb2d941328b4e9b7309c469f4d5b84ca356a5a4c265169136de1328d58975736dc1348baa9b5f03d408082891b5d36de5d5826f196136be3c49147296d329665382769947303c1358bea9913119c232850f22a12c1e34884408fc71ec41944635951e4274003407384161f9442487e30f56187c02c85f3079e2f1431a939d00e52ba65738ae90af92a3e84e8b0685ef11b4710409b85f20bdc4af40638136017c031409b8136429401f8aa8951b092414942bd95022a3c15e8a8c990b321436386cd1c85321671a86c11c710afe6518c851b7236b415f8c86990b329465482bf19121af46424ca99b6e1af46dd4ca59b5e1af46d54ca399461b043658ca51bee0afc7094ca39c2237d415f8ca30d8a32a26facdf50d8a37ea723c199040d2c062d08b0096e30f3c1e58b70972704440858b10930b043c4c247e1972604643f040b98172391a16dcd49191a0b6c6f3442b8856398a745c2dd05253a1e38b82f29ce3338c5d6810918593936341933c9c3b231ca034a1d890e11ec4e3481d93ca207450e4af99c023a9a57bc62f285a271256ac157004d226634a88988c9314d47ff45c18b8219224c2d09d1726041c5f548dd8cbe094a1d6c0bd06ca03c472d820f0b221ccc4c280cd160a1a4410c821b05063c341238707127226544968027075a15e474b88dc930b02f439985910d66) (ReplayFast.packedGroup 6 0x63c6f881ab06ea06ba12ac0e903d6046c5558aaf1c7107aeab4811b0ad22e74657827d03d60c0412a4b9d8af615bc2ba8569063a036a30dc11b0c3609fc14380a7023629f42c88b7518e52c9656a8541213517ce0218c30805717cc0154b09973a2c9408b8b08973b04640898b9c979f24e411b4b818a6a14cc4af47a38d7a2fc20fdcbcf180e2c64039c03100e507e6181890080c70d3c03180411341018e3c681f91e8226940fd89190236268c14f89a71cd22664a33899d0936227c03141f983f61e3c4d18919023603a44cd950d2739018e4d2878f134607ec48c811b119600242c5878d03f2018c9f986ff13320b4c3d18633092203a445d923f0936188c7174063929e1e3c4d189190b161e349f98999201e1244037899b0936018c5c04adb851a2b6a721c4b5113d1fae3f5897095ab056456a4e238126471a546c35f151932161b18c849ba3050c91c4d89a9fe0942195d4e9290a0caa6bdc97b090e25d26b9c09b136a0bec4a84c3d936a26a44d78c3d1355358670c82ee9a9b00dc2fb84111d7d3246ab4815e990b05ec7434c1f84d209ac60f4c7580ba24aa5eccbd919220b546a64bd9858a0b0c63a4941925a250231bd56910e500ae1e7861f005618da5e2ccf105052e36120824a968b2f146b94aeb81623a82565caeb15952bd6144828d27f92bae00c82f695b31c2438380030bd92ac66428de31bca1afc6ea4aad91360bca54ecf3716452a666c4869121512a460b48edc8bfb17f42ff8e2294ff0a7c14e891a94670b445194a7b9cce008253bc20f042209fa53ad3f10af929c64d989ab08e226b24c2c98504d609946b04a6d95b22faa532c75b0eae24ec3c84a618dfe194252ec74b050d295612482828db71b6c5ec4a51808653ba4cac3651329290607d91a2945f1bdc3ca8a1780061c2a330c7390cc109c65a2827104be2d7250aca2f1395284e2bd80da816f246c05b89aa918b1ab4080846684a308441288e1c8d3f231434f8777918e1dda3bec2030ef90efe1df931483eb080c0fa49359be231ca433ca131269175e38785d690cb285c2478a1480570f3c432886710261eaca3180b70055263e5c78259171907167428aaf038921c64388a7505aa2ac2438c2c5058629c242eca5504d209bc55648118cbe194c13f416b909a20f2016c16b09a200b4309914e872307f48d5820082d700b464e84d121be15cc58240bf817e29841358a5c817f09a41398aea80771b9c931402d89aa13448c3816b005a08ac408402d8722142c28a83f70c0e05ac01d802d09aa134405f864700721c2c93181c9102f0ccc4d743918a1614541fb860709aa134438583909023204453d82cf15e9204616882d914ed0e462b985630eb6142c10784d5131d02ee10084bb03f900ee89c85150a1602ec1fb860709a2135401d40bba27200b426a84d10a2a142c11783f1025e543410d803b8e1602ea016c02d1af612b425883c30ae2135c28a85170ac6142c1c8843f10220fdc02180bf01320214115803901aa1864316803b0aea1464145924906ed204605f80390c8218621c8cd7b085e00b4258915f1b19057601c80bf84c2096452e402d8ae2158c0168691087d02864d8892505422792016c20f09ae145428c850b147200b404183f7014208b474140a189a2135c91c402d84ea00e413d811b1af612b4258840d0786134426b820728ca00ec54e8a9114da29042fb802d0722205c438885c8077081c548840d041e134426b8043045e057454c8a6d0be600ec1c888111d8629fc05f827b22be4ac454e80391512028453240bf952210342b88563087e294413b80bf007129fe53f8c8e9af7145428583f3045e0fc269dc4d1229d323e5288269151129fe53f915f007209645444a7f94fe09945444be7a5ca0fcc291922497cb09a46df4be391a6036a343c2610d0d2f5e2438493123d1b6e1348be286f72f5c647423584d209846bd40e9823603a436d837b17ca08d25eccbe304b22f6211ac2ff1f1208d25edcdd117b508d608d86db06f603a411a8be586e62b125efc25917be1b145ed423582361b6c11a8c9f05252af65eb8be695772aec55e857c94ab29741328a548db7196411a86da977b2ef413782691a752ef65f2826517791b6e08d9167271108d61bd860d0c021b6c1ba8234977f09a456c86c304de351256cc26f1a7d1b6e3068e4286f7046c36d837b24c603a45d5478b84ca2efa1bdc6db0cb20dec006867f15b21e2c721c0e9100138863a492a695b3088408d46db823603a413e8ac5024318343a7874b044209f408d921d00a2013408f800881d3046ca868ad9025e38ec090809701d1048608d9139266903a608d8ad9007e5434ab4812d025e04848328d7d1afe289c074859d0a2a38849d9412182362b640908e3b1c861b6c14a4e4382362b6471d91391a6d2b668b38ad89c3756944b04ad982362b643068c9f023601246c390c505292b6608d916705fe2b6432c93890c0208ea56cc11b2a1a55a46bf8aab155e38243a787470e9632bc7108ad9270a07bc0258e349c1334dc08d4af195760994578472398621c8a074c46b1c8a24e407480c5144d2f5e134825917ad07160e28a00995f046c557827d155609fc70d8e09195e476c6fb4caf823632bc70d878d03fd38e63a38a009c6b09f408d800928ca38d2704ce09023538d679a947a9c43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4c12f83510ef9131631b8331249e16443ab8f9d05020c4c2cd8d3b249a10bc21287131a1a16fc66985451aa22c6475c4331862618dc39c8735098a49343a48dff19a60ae212fc3330662246c504849304be1314217924c8c6f0a040e283130b2209fc342874b0e8e18dc3528a7f04951a969b98c6e832b06540af4637921a09f21abc7f31de5054e20086a51546054a1a3c281038a1e42140c2810626018e19880628503164418987390f0a1a141a38caf249a10941ab842f04be3cc40e2824b0d1619e498280191a7615f472581c111fa2a8c14086371be10a0621a8ed109de1b5c287828091fb1c2c5e686f91aa11e16581831286af15bc95e8aba838b07143c2833b9a6e0c4a18bc33b0286324a0e2ca1706ae09f4189827f0e6621cc2cf81c5204e0c5a1abc01904fa0c4c13f873310e6032c44d8a170d162abc2cf8a0111fa0d5ca04832103820acc45d8623179d23f613f8733226a34dc3a58f2911f92d463c185be942f0c4c9f382f0923f1ccc3c18b91115d21962e785db142d0c7e46393fc86271a4413f420d8616083216dcd3717962d4416d86e7046e04bc71842dba41e247c69b865917962d4463a852f179634dc3ff891f16a2029c5ba831f062603a435d82db1e1e4f3ca868e3b26da385c11b86d910c931d671d87b496a31a245e58d3725762bc448f81eb973a07aa432c26516a2355c6b48d631a5e0dac43282a892434d546ea491f9bfe01ec6a848999b9609646cb473b9baa09646ce47118e761c423c7cf410f1e31d49ec8f651bee2474333891f1156248435184511132248a6fbc58b1db531d663a891a9bc70c1c75c4d8587861f2a6b7c6030a5d2f564698a6a972346a42c58f0f196a2f5476d4b4fa18a08725a3c73f0b161e0c7878edb0c1213fa1a4c3491226081c7528781124e246c4928ef5122a502434a83570a6a1cfca1889211b36164c4268eaf1056225c1998245052129b6769818894bf2d1c1378b1080f7210403d874b17952816536826504d22f0249ac203175501ee4208609008e24d43a4875100f62b249c484d50cb22aac036407b8e92210403d88731be124365558aaf1a1921ce05380a515562abc500407b8cf21d443a4874b126a21043048d370422130c27f8d3704220314217843500f6135c0a18a5e80f7092c02380b510e6009c4a4949f121a01ec6b7813b0dae4d548084935926a21043a58d36926b011c342876289ab135455782110cb217b2216c58f254e36147398aaa84bf358c12f8d9c862f080c6a142818d6a4302138c603140a14bc192410f850e54347a08935085a3af4103816f0b4249dc6698e3d009610ccacb8b91014a392c0f3810f19260c5c6f1410f850e38f40259597014a54347a08935085a3af4103816f1722079c14084330b4249dc7258b4f1bee391c6a58271062e043c48c832f123538f61438e3d2a1910b6143950d014e565c025842d1c7b0e0c7cd4e3984060872216c2872a1a10b453e4de3aa12324a6b3cd6704ca378a49ac2871606029c169893506eb0dd4a5d41fb83f6305a71ac54123da245a6fbc19b040d28361af8a0c9bcb122c24489e49b0310c47ef4cbd88de553c8c04c91a1ba4eea639c15b1f3e058a61fd48913851fb62f7864d0c3e4a843f64c3b8dea1c2a60fc96315b213c25f6c6cd19d91af635e8e3f1c7a1b046ee40b9806a02e25e6cc911be12e665b78c9d018210fc0538b9880e72c445f48bed00e62f325efc9ab136a3f244d746bd9d02378c35e86cb1bc92f6e2ed85d311a62c125aec51122192c6697481fc95ff05242be4afb8a8a06c21a5d02329760dd4811834b01fa0ba206bcc1f01ad2bbe1348c1895cf372c1348c0a8cb7180c32d4abd95f62bfc57386bd15dd1e8e13987a295471c1c38485ec948b4f5c5b7498f84d22c62482c26b04e62c42456c25916b91a1e972916c83e707cc13588ac8c37263c1308c3a8c2f36041308bea86f709a45ef43778d0e2f6a1a6c0491bed095612a826904c2333a090c12119ce09a45d8412184e62912020d0df102a3b1a009c013227203f2009c11b01fa3274109860d02422e741a6874b17ba489c17f80090f0a1e34020801302ce05cc4f3895b211227a21b8c421084e10c4953802d21e50d3608d80fd02420c06653800d1861048608d812101f909565d28259174d07be1bd8abc81fb03f452e80fd0e96185c08d837506e632f20f5c7ff063e280207ec61b01d2046c12a84d10b1a0c041b9834d0b4207bc07e827d086a4e140238d0d1e2e2e442bd905281fb0c041a681ef06ea0dcc30d80e904aa3c7c2c681eb02362e741b884f31e2e144c0f380fd20da08ca1a6c2550c3632bc1a6837182362e74074858d09a210d42108a570e8e15f21a6c2550c3603a42c68f1706020dd41b98ec08603186c074825503d6046c180843517550c062c684f3028a21cc5d542558c360954180837106ee49141a68cae86e3186c0748301086a109421b8255001207ac08d8371195e1ffc18f8b9d07f60cec2be946515450dc61b8861b01d20c0421a8425086e09540f5811b23ae38d45ce87ff063e2412180cc3f04ab07ac1ba815f18e507ae30d874f0c361d1c30d80e903d6095408d8a5710ba1e342188f9f0012046c5e480410e0a279a12ac61b03d603a421282550ffe029c18f8d851c72280428f83009c731464180d5690236) (ReplayFast.packedGroup 6 0x27ac508884d105612340df873f0b3e27641d886490b22145c2be83fd08923c9c22545178a32145c0f3903527f919264ec818713d61cfc2cf89cf0f2e390495389e0830f3f8c0c389cf0d2a1aa4ac7411d860e326a043c11d138241e404389c489b71bfc53541cd8672192208ec6bb010e04744e287b9039a136c4b941cd93861ee40e6891d137e124c04389c529122134757882b0e664f6ca188695212a26ea3dcc08720f627122e2d4790b161e0c4618eda89b7551c3e741cd938607344b98087138a002483d85c4839b047404389c50d761ee407887cf09b6106435b81cc8f73021c78889c4810f0474043896a877f11ecaa58eff2075021e08e89c3010e254c99985e312e5021e1df80871e0e25ca043c11d010e0efc2c5943708d62e144e182f9067a506a1dfc7b912e60efc4a989c3266604721dfc11d12e60cf404387df133207dc48e89c306660be445a89c10542504474f86ff0c5e0c0c1a99323077d1ee63ef87b91331021e08e808713851f7e196811c8f73178c08e42078f0638a208ec0091351021e103875f137e0cb44cc811d0f722704043831712e51ee6004891d040e26fc299875f023a1e444e09311109a1ee44b9820328511ee6a3a87b929cd021e46d808724d252b44de80dd1f6a26ea103c801040d1ee606e87b8840f00243ef89bf1332254c103943b1dee25ca400c0090fbe26640148fa112e51f7e4a989bf25e2522c451884b0e1e53ec99486cf12d604744e047b9a8be26ea08ec11d038e3edc400411d801226fc3ef891d12e614cc1ac908101ba04044dd847d29121ce43d9866f10b20a6c8d987b9137204743428f9b016a0a1c57c878c900300243ef89c3137e27144b98203287654a44a947df93863a2400489730052236c4c6451d867a14723e7c17b137627044df87df109a1f3c4e28363065a26640df887920dd1f7e4df832f187d1f3e77e945f2a9603747c789988f470024103478d80123e823c2c6ff00451df63c1869c8e8700fc02182868daf00244d946a58ad206fc06d468f80120d94ab8877e8cab00241008baa8ca300244d6847f136518de00492b28bbf29bc16a8a8086fb0064506437986fa0de22edc009020a081c9ff44c59af20f3c6bb44379d7235421dfc65505a20b6464b437d85ae0b5465543799ad60b6463c43758012285424495aa869f0eec2ef4345801226aa1a1c487091a26e2197c6d71382275c23a89e481430024050802906860d1447d898d065e269a1a2c0a106860a74125836d06890d0e00480a100520d0c477832d131a26821a1c0a1062e0d0c29987cf0bd60cb44e889a70b0636942d4858f10a2278c42582f926c22bdca19434386860c5a050c009038e080c199836b11c64e0419680a1062e17ac16986ff004624ac4d3938d13b61ab46a0834b845a1bb2050c009014226842f586511b4a1ce496d858f048a35047538328868b0ccc1a1870f065a26843e785eb1b4a272c347858f137e3e4c4ee4343867a20141a5836d14c2008a18bc009038e0c5c1a1820323aa0cf4402834506970be41b7434586da399488b434380120c5c19e88052876092c3c8888d2702238cab1830312250c5e004824b0f220c5c446956112550c5e00481c704064754a2b88fb131907fe0ff830594ba2f2a17fc00904060952140c28104d6306c3628c168503210c3d18bee83ff00243088387107e00340ff82810b1a39cc70285110a260bfc3a587910e0e545c5cc42ff8012035c6529455040233b41348bb68503327441f8043081a0a041768009108232740ff8591107e00341408a4d0086461c37c87b30bb6396411682ff176e080410187af2a990bfe1348c7e85db2b9c527826916d22d146ee4281993a07fc2c886110e9610fc5cc870b046b002437c879106b64f5a0ffcc5902371d2c14140fd846a2592031c20f04220712004c06300120d2a068cc1d04d62fca031c0fd01a2018c1a28933025a4d2a07ec0d100c60d14499812306960bfc14882990cbe431436f837d0c4639d41a786b881d30b6c19840d182360344074837501fa0c5c07494bb0f1a018c06880fd050246ec903832101620dd408d82871be2063c17640e981a2046c5e580d102360cc40748425086e018c0ff868b25d234ec79841ffa60a0d0ca5d830503fd0d0e1a180d10662046a1a1c34301a220021b9d193077e2b521a1c34301a238221a1d24506f10c663a4857c81a30344140902285ff08b41bc40d180c60024024820f01a2046a072c0e51c5a1b2c7194073898e01ca0e4c27304d2377a009d5cb1919002617f811b001230c4006801306f21d0c62c401385fe0024140801305d10026031828305fe002418e831905d100260318739023632741a183250392280c00441c9a68a335a004c11b00123a9c0e4435186a222b45b2435184c609ac5ab41fb920a2d92039c767068d00ae015826904d607ea015c84300e609cc5b292131ae200ac6e34347868e09cc65143479b9e09a4607433ba18a0cc66b3826b0fbd0c5e638807b1a95018e031811a8627234c45d8f9c85030dcca5d425f9e1a0c7a0e2c1c504be092c342827e84bf0cec12f828106260cc479c8d73062e2c7c3a58b8a862f097c79c83130b36006413e827f155e032c3a5874714020c5c422894519260b743de433186761aec1a3425f838a18dc1988efb0496131431b83310502)) (q (ReplayFast.packedGroup 6 0x1c5c4dc8095139a27942c189eb0a6616a442887bf109e18ec413884d10561b5c2cf811d02f653e44ae82fd23ea275c1ff846f21b2470c1d7850501ba216c0f389df0ad2438496184dd197926ee4dc89e5137625f41258095139a39747c7869501ba03cc2f489d6937726e44dd49c1a1b24f524ddc9bb136e25724dfc24b202a26f61b0824a937705fc4dd49b9849623cc405c3610d010256125907b0dae28d404a897d1f2e092a04ac9b911e602544ef880b005227aa04ac9e5137212c47288851109627ac014809505f250cc382862f2846137a4ddc02903a126e64f5824b023a25f49808028936f4c0412549b5924e12144e6410ba48226d40858117189126d697e8c54836f150c1f840d39b5e034c0db827e936707b4a1b49b18dde26b61468282801300245ef48678012219a4d5c0091c7124d600489349353002461e439f80120e7a4d2c00916310cae004832a8fd700243f54999801235824cbc0091ae501e60048078872300241c8498d801229c205dc009017525fe0048a64816f002405b491b8012246a0fac00903e920d6004883492e70024723481d801220724b8c00925010bc600482f08b3300242cc4029801200a2207c009081d25ae00489f292cb0024503495f801227c24a9c009290925460048f7c8fb700243ed48e9801223a2499c009147d1dd600487748c73002431c48b3801222ca494c009210124760048e18923300247e5490d801251ca485c0091e7923f60048a2491ef002494c477380121dca101c00904050806004820083fb00240fe420580120812472c009143123760048a1a91b700244fa48d98012288246ac0091361234600489509187002446a48bb801223423c8c0090f2122b600489708db300244fc44a78f121d62069cdaf0d5a0a547a081b71b5e0a0c35684a7041e0124520801d01ea034a0dbc4a7115a1b9436c8c8901ea06da456c78922a91f2e51e83cf0db51c0e6c185ea88671a142198c9d050d10ce21988ad193a09fc0528f411176048c4618703001207a409680a51e82237418e8233046e4a1436f8d508e07002464e88ad11763d0421980a50af2048c46181e90ad210a4377870314fa3d243e58f7c9187002413f8201037e237481448bb993a0872456c433014a36e2219c685086522365f28bfe88673274219828690f31b9416d4433886621e4107861311a61a9c31f8429086a1bba43cc433086a201613f80a70cc110ce219880510b313440168ec6900b10d455b4433886a108c219857d193a2ae2400c801197e0b6462e480185ae0b5463547df801228fc6348c2518c23b6462f47cf801226da3dec095010d1ee667f87b9059a33023dcc2cf003231b45338a59009a009c0a282bb19ed1ede1fa80868e8306e4485473d8aca15dc3ac47119a4a34741e58d128d57026404346a380124c04001879114751a7e40a80868d0351e46fb87830c121cf2324c30323d506de0048789036e52da0e8c00903a2326c4da429d8bd61aac78488f1235a1c4438a856522b217b4124869e83a3002414e81d1136917167b280868ab70d4c3aa80e10cfa1a047d48945056246ea14ec0090b8a09144da85e312fe1a8c47b83531886480415882b30e8224a414e89ef0c920cf44f5855b13b21ce459181b50aea1edc2a28173152622e482d8c471b3e47b43f447b7801226d44af809b15211dae004835318860acc1229201153a2644684886503f90a7600489b50bc60a723a0c009136a178c4bf86a311ee1dac00485c5020a26d42f1897f0d460cf402e89eb1a6237644e780dd01ea276450f8471035a3d8c9d545c580120ccc4da429d92fe1a8c47b8b4683a31d044bf86a303a20a6c14e89eb1cd601744f741d191ee1edc4f582a1125217140e889ee8b8b091439f835b18861ef4193814910d223942e241d18f6e27ac1508929048a1d044bf8d31139e074446c89d883a31ce419e88f70d2e11c41a98291131a0c9c06e895f036a4c1c0b481d08f6f1d044bf88b50d451d061ac88f71d1224a414d82a11b4609143a089ea8ed72d1c4f746a38d4627bc1ad89e706661c5c9fe938f0d2a27643b589291a62273c2f480dd1bb11a8e00488f70ebe1a8c3c887978666292a351c009067a071c47b86a306a62634a0246a380120cf40e38203284d19264f7805d1e823d943c489cf010e12146ea84a713b219244af8ed312fe0cf467687b70b5e3692324c9ef0f1201747b280871e82273c2428dd5094e2764082817f1c4e01bc0d1897f16d214f42c390551f1d145e004888c83c70024a8d81e2865f20ac74d888121c5047600490c90a2e26d40438fa70dae18cc399811d060e167c1b18e5d0d2a551c197841907624c04a429473190a15a42ba8eb91e76199c987883310f60ffc4158345089e2c1406e8a288b8b086413e4517865a0472188cda1062237e2175c0190d4504767cb8517023a021c17589192a8e267423c85c5134249ac426885110a63e9c415881f1102268cad790e28b8b232c2e242eb85d6551c4ce42eb8a2e047432481e9129e0bf404390c9134214dc23a83b105d62144425881f1f4e268c319900d198a45f2324d1b1219219248b8899c8c932684043847505d62134415817b06c6397481a81e48a2f3e5c1ae4419801226b21aec009132d061e2489394823b047447b85c513cd0476043811d134a06fc20c835d030e) (q (ReplayFast.packedGroup 6 0x48410189e7073d07d60c482db010e543423590df12e202641fa410b8b22043c01d858b0e9e07d40c4950d05b6021c0c4846b158a498c8f28ac5051a042a16dc48f090a272a0fac10f0ea21d3c2c8803b0ad207d40e882db045e08ac44642db8c1a2b14931846b026e1bc4056863f0cfa32920fad139021d077e23581e7193e11944ec410f8076162c2c8856503be043c3a781f51796048c16d81e713b2417406841f5aa1a2f2a087c33103be00ec235858b0b221d341a181892a1a07d40878de5038e2b945eb89ca8687077c01d858b0b2215941438a7704fe35fc6b28123025a029c0138df5009627d41e6808720ba276465981e683bf087401d846b0b1616443a782db179634dca868e3b03ce41244ec40d1810e0d0c24189ca8077034405a803b050e034405a803b01ae1d340ef826904e6378416c8c8683bf034405a803b01ae1d3413482731bc2163c50182c71b5900ee06880b50e9e1d440ef803b1796176e117822b111a07420efc74f01a202d42c7859121be2f2a01dc0d10e9e02d45e580d104d21d3c0ef80b50b22372c2ed803b1589176e06882690ea21d3c0ef80b50b16163c2c88ac51bce2da46ee9263079e021c0e884bd29260624a8a85db09ba3e9467641df81a2077c3a782691ba9077e06880b5068d03462c880d10be2077c36c80d10be2077c2c8874f0e75077e2c8950d0ad204c409281de8be31644068950d066617c4410873b026204bc44c833b867613e244cc5910b1e43fc0438899218a1964074938922b228a244cc5910b1e43fca86889914c2257a39dc73b218a2482410c59101a254343a78821025e1b62410c74f0b2203442f883330db21d3c2c8950d0b1e04c4046950d21fe021c8628df513ea28544d481e68be31644068950d0be21d3c36c8131169e023236cc985218a20822f8c0d10b2254342f8812f1c761cea2f8c0d10b225434199858b0b1e17c402490c501b213e439d934d0cce04c40e885170db225e44ba921111b517c6a868921066234dc32c8993046d09ae5f4826b180d03462c7859101a22fd460a80d7158a2f2c3a8803b21be498c6118c1918161b742f881d118422ffc1158b1b17a20f3c02c900724f64a4a068c33301a1299638e81d081a3163c3a7874d01a240c40e8478f98062c5460683f50f1d208641092e683bf05ec0ef459582460a0a284c59523221422530c51703a1293e1af8cde894312840434a4d85fa074251fc1f7031128d612485d8946705a40bf802903120bec80545398f7e14e4856818480674ff43c8803284df09a41378d3c86970d2c47145478a8e021a514d16f168528966768d1d0d9e3492510c48b08fe271a2ecc81104fe40f42f085e50bb20bc445c4a1f8c4e188c2334a1d9a2e34643608ce2943734745f68d289433079c28b8d7a942f18cc0e849f9837e26aa4c4c59113ea2adc53b814f13f2262250ac3cf079a218437589849413191c0434a078b16129a4fcc9851bea0f34043864107e927d698b826b262e09946ae483b879e20ec12c826b1b2927ce1e883cb16ee098c5ac47978f2e26044bd947703a11e5e19b944d067a48543cb89e9062e07424f8c43318991a663608698898b13145aa49ef9b860f3c6e6477f8efe1e424f5c27d050e1d1c06d49e783b6467a4f0c5b70f2125ae4b5897493bf277c32088d293bf16d449788d2885b2b24469842c87ef0fdc04349d9943a272c23889d4939f30b495649c583120a6c14f86d68e4715ac391496791a63e62207c20102690eb613e860d070e19e409b813d0f5e259c116839f118e2f747418201081e0eb43bf49c3870e10c411b80510f611bc609b828d0de1264e30086e709624e2249fc5910cc21d6a257c4af010d17be884879084bb097449f42af8c9617bc157820a92e31e8c090492b9c2e24aa4b4ca570af924fe2f7957a92573b2411b492582722b440c44135826a3aec0c4491b8c3e469248ac5b519b9244e3728601132520ee41d8dc68ffb12f404347998c7e17b22e3c17515810d0620c8477131a11ec043881511a9090e759804084470d043fe87991d8a088c2e38005048522ae5198dbc8f1f0f3c043476b810a021a2f1cf6720750d261da80868313246c0c489130bc622ac49583330691136e38f866709b513f6317863309fa021a1a4c1fd124a05cc48a833d06921e3c493835303a21dac1818971127e36cc3668e02924b0be40e848ab91562d1c1a44913922624ac4b4834892270d240e88925122629b448a833d0b1650dc2358b8512e30c0c1a982f919f124960e89333139d248e1ac8c428693270c1a4891b124a07444e28317122a248c3d18ef69247248c78389c2924707441a4891b05f227143c8892b0e1e270c39c892512e2080c7c081bf124613442c78541254e368ca73835928ea1d5c0578def03fe29d24e7cef71229271648d89c311561e5a4e1c18912350d26980891b06920622474c2f9286520266f688e88a87150c04348079bee199ca3c86ff0f063a741b7870d100e2024784884b11021a5439086d30c6611aca508086924f079c49349c1851a09f24decb711c15087e45c82870506087c26049bba6fe11bcaad884e9373084c108921519a2232a0f3c6d71376268c4dc89e5049626f44f58533012a27342c187330b522134757882b282e1a540f3897d1dda14144e041e784961ccc4de94170d2a) (ReplayFast.packedGroup 6 0x294461840438056021c07e80530086036425f86850de23b24130837681b3010c02980fd0056079c06c84b524c6065c1bb40d9810e227c0e88ec70c660872021c0fd010e00ac02181d10e06079c05ec63301b1014e0e480fd010e00ac009820101b23fdc05e8ec90be6014a0e4c0fd010e38040498ec701b2014e57383cf00a503f6043802b039203f4374874e832f021c76492630f9503f60e4802b0e96065c5f082730456074438e80fc83a7074c0eb42818f121cea139c1c9032e09cc52d802b0e8e021c009803b026e28f41e8875100a23b241b8843303aa1cec1004273810e38040498ec70f95098613083cb0db5065e0158013032e1e242f9813701e223b410041978392021c01592630e76065a0e4c0870392327401580130b6e17cc10ec21d04d2062e6e6818b16c508763c78c05162d07261bb81c9032f004c0158685023a08047008ec71e3a17cc32c860d047230c417888f70f22002c91b90750c32065a0e4c01300560ddc2f9865924c61ba409b80ad01e2094c1008e011de1062e1e68dc481b32bbc6ee405396d209a458d402b81b2062c029802b097a26c49e6402b843a0364029818b0026079c1e1809703f60d0c095802b050209a40e48273188a523c3d28227251a35c2015c1e7068611ac14386950666327401588d486870a0c4818240843b014c2f880d90316035c3a28283140e12ec0f38241051a4f32029c5f1007603640c580d7050e2104009822f00a612ec2da8c9d09de08b47538be680a717c406c818b01ae0a1c420883f045a014c1cf8ea72aa9062e06c82870be218440c582830026021c764826b043a0cec1178343068e0bc401d87390eb216dc37587911d5a094211ac25116dd08761e583cf068e04cc0fd418b81b20a0c143803b0316399c5cc418b850e3274a2891ef03fd036610e80d9018a24fc678818a838325bc4d3907f129d062e009812d046e0bc455c8ab7007603640628661127e032c53b818b084627c4590831b0f621d54756896c831700ec06c80c50cc21d6449f8603002604b41788df50262261455c8a77087227d40a783cd010e1ebc0c58989046a1c1c37c923b1f7e526c4a2418b802604b417880d9026229dc31e855a81b3004c0968123026200ec36c818b014e198486280d916ea1d643ad8df500960ccc4fa83cd010e014c0e084a725f2235416dc41908de0d120e0c013026204b41fa86030e160ccc178812303820e7c11a906905b507069f1898c831709fc02481c105e1023630387988027062c009808c838309fc01d883f1ccd004e0c58013169e004c065818b018a0fec0e0893e87f7062c10ec03b04fe2f142ca41c1907e08720c5c013031610b40628519194e198489c845509ae07041fd8a0088ab03142628938885b004c0c5803f01b21d8c89c803b15562abc72587471a6d062e00980b5007610b40438519014e329ca6f852516ea431422a8cb50316074407485170e9625ec4bb8975270a22144bc44558026146429290c50cb210b44a380872712180422a45258026131428c80a70cc2329c2178685012a032c09d894909ae0704500944b0913122455944c580c635f2216c013098a10d43ae804b0c1635f406c876301520294a3784bd0859131601d8e99002613143008519014e19646538661132604ec14680ed04a244e40538ca70cb208443008cb30c820e7c9c484d32576038450044c58026131428cc0132272350a262c3f5085e431411b4455a60611541328b29079e32da22accbb04ca3392020cd5f04ca3732009c1210cce2eac01d8519002632d474c891f0496021c0e886330a2e26041549453096a01049bd8aa912ee0ff423b869725e90aa6306926327122ea41bb401394a6323c12a85251756183401d85f3026a0a34128813d070e0414618800f00a2013419985db045a18b422a926320e21aec50786e9010e13145c4801305522c9a316cbab1862014420686850f220bb22edc13d0472439437387910f7114965d583870076036c65387470e92003400e85db11e914665d5860d070e00ec2d080f129be04e409a822f0086503c41480bd0a32148c2928a2b0c5a2f8c14a47a1979607443c89075050e021c9e9863317851d461fa8261010d1d3e50b81e6823b047405e41d783aa075c44341e38b4224a40f18a130e9b1464a6742618e9a1e3c1308b5a8e771e0c39d474d981a09846cc473b942e092a2f8c03b0b2b399c17845678d6e1df43d088ae890b062423c8485092226d406989c68913166c2ce8333083211ec46a42db85b60ccc40e847b08e2237216dc333103a239424388d883eb4ff43c8410f973e2b245dc83b5007639b42318c9f10ee1adc2bb860b0c1206dc4bf410b868a122446a40d1831237944e58bd7139900ee085858f0b22043c86f803b01a207d416d808706760f2c135433b94c6210a0fac10b0b2200ec087858f21be034419d81f5218a04b4046433b88d60fd40438343218a27cc42340d183ea042c2c78591021e437c01d858b045e0b6c04380d103ce0cec1a1c26b079a07ee0fd8905131d09ae135826904e6371a19dc22f08d60124862833b01b21b7c87c946e85b7043c0fa810b0b1e164486f803b08d6162c2b28cb303ce07444ec910720ba3c941468595143107d6085858f0b22043c86f803b08d6162c2b381892a1a0b6c04380d7050607d4117863529ba)))) (q (q (ReplayFast.packedGroup 6 0x7ec02a828d00da01e41a3811502322fbc5f886bf049501e6021800d00f201ee2db812080f301b4039c00d00121e42036c04300aa00240098df700e60404090801304050156021800d0012004c0c4803b0c6a3aec2db80550c2217ba02ac0430026002400681890c6a3aec2db807300da15e49a886b700a901b60218013031218d4004800d1d7616dc039859d017e0a0c01d80550e661adc11a857c80ab010c00981890c6a002400689e11d75010e89c8cf10be100c62b88859087100360098af322be2bcc0048013031200ec00692630eb200c4330400d95e601047348af30082083c004803b010e32746c18dd72b2a00346538661168e1d5c0e8824b232a02f2020c0090026062401d81ff07821d5c05686608057065c15440098076002401580410eb21cdc39c84c309f101060158013008654348af80430056002401d8351008227b2021c789005600241998ab700260624a8682f113562354219916925d21064712847d1309010653b87350e6e02344238577193a38ac41d8086805700241438a77007600ac3ac82d30e6a18445768d32805700240fd802b086609ac7d693c3010e0f3c19d402b80120a1c3c4801312e200ec53b88f11c0207443c48013031200ec17883331cce042c3e789af11aa1bfc81782cf0bad002600480e90dca08da004c67f0d0a00ec107802b227230c464e8c4106660034020846b0dd228ac228800918b2198411c82ed0eae0bd40e888d50f9e1bfc19f400986661a140098f6501a6375c043818908320d1400480b7135e041c29540418666327400981890076010402987891bae16e45848545126501060c483f500a60a6c13488670f1d00ce009950c806302b41e0402b8dce1b9410786750cfe004c0c4803b227232741168c410c8e18fc04385ed13ee1be463f8b0904d20b3c0184013807600ac019860100820e1c00986850cea1b9437386470c7e021c2f689f725961be403d911b008601541168c7f04d200c415d82cf17350156019802b10f2004a021c22f046231c2018cbfb17f20f345894013805600cc3008043044200ac02180130cb201b43a58033045a0104300803b001a013490e8253066600c40e889af121e2342018c38706ad004e015806d0e9600cc021822d045e0104009803b012a00c402a820100f2031202ac02b00820e1c021806d0e8e0bc40188bdd02ba296c3a58e0100aa047c40b405580a21ec46c04031812a01040198043045a08bc015801301b208040188bdd1f7900c60198043012a004c020822f01b208040b88e0102fe00ac300805500da1d2c5f08a3d02ba296c0828ec70db617ec01880710f4e204c070840d072a047c0ce93b881c318bc15440d981d6433c0bc8137023a4c72062c0950082057452d802b00da1d1c0198043045e0e1c30080130076074c2e193890856047464e83ac812b0104015806d0e9600cc021822d045e1804009803b03ee088403cc051009a487408f818312b101b60208ac500860104015803b24c601b40ff87570e720bc2036c033045e010401d94a31c8612d4763813725462aa41448ea71489010e0208bcb005600cc300804104fa19649c4803b14ae21740f383870e8e1d2c06d804304660bd40368a05026e037414680f1051203d4076825100f2235c07082b3064901e60e8862f010e14dc23b897713b61c3c393888926560cf420c406d83ce12d425887a0808708c404980891716010a020c02b227200ac019806d008221e45644041805600cc0098131024601b402088770c02119432b887927110106262806d008200ac019862f007602540f386e513ee24ec96586ff066601e204ac02b0066010435d93d280db0104009812d024604c401580330076018c0628685084a032c0e280950ffe12249e98623139d01060198641005644e40208013025a00ac21a87af0d0a0254019860100c6234c06c8131038a1ffc2448a0124760382020c02b0066180406c806d008244e455589132575036601684d48083004c091802b006621dc9e381310c0200ec725804123e6012406c89130dca17649c440d9a94603a40ef892080db00ac01986010e6e1d1c4699389041e03a2020c03b00d900ce0158013006604c40968041128e10d4025860b1212125428d83b71afa00ec469806c80a70fd4043805301b227bc5b040d987960f445af405387ea062c04340418056004c019812d026244e41fa808700a6010406c83cd16c609945a640d99ab63712029c3f5010e014c5a483d11b6e27ba029c3cb079e0892019c02b002600cc13e8bc30cb2014c0438bcb01b204cc37480fd034a0f3c0e48a5e81fb182c213938881b300ac019827d14ae00ec42e80d917961d1c06d8053010e2f0c50283cb034a03f409b80f501da270c4958a26839309941348b0c834b09bc3c58be881fb00cc01580d917961d2c5e48bc301fa29945de40fd805609f452b803b10ba2f2c3a380db00260694044804281b3014c043803317860a045e54053812e00cc11b404384fa19541ac832a8067010c04b80430056014c5628033096212f4931403381b2014c56280430de22d7409b828d03ce0a240194053808600ac07e84bd00a503f6015874b0086183400980fd025612c45159263147a327436d803106ee0f0c08281e706f6186c02b8c31009a047c3d6839281fb00ac029804281b3010c01584bb00a7) (ReplayFast.packedGroup 6 0x504800400980160034143800900261d0c1104013801600341438611001617c2006c00d014e0024009818e801b0034004800b0e86004c01d827f1b1a08bc015959703a2392c3a2822b03e500ae005803b0ada27b2006c00b00761d6439c800d1a7213e2006c0d7001700b4015800d0cb2094c0588b6f0016002401d87470be621744b4402d805600340058301179500ae005827d0be60022006c0090be61ce4006800b070e004c0c4827d178619640158a05005a00cc5a380392712182c30481a525c20f2c04390cb1442092a01cc03b00160e1c0198b47005600b4502800d0e7200240098189007206241258491010e205404c81fc807328145e1827d14ae217435293ef049610c424886c3010e06dca558bbf178d00ce016800b0056281413e8659070e004c0198bcb00721a2c3c888c7101100e600989370ece0404087402d801600ac502827d0076093c52b885d0e72004c342802d00661a941ac8d4714e900b67b28485010d00ae0058469001609f401d8013005600b4263803306b204040f140338016004c49a402d8e7200ec005827d0cb200ac9c4860900821d5a015c00d00162f0c42e8387002610749748935168e12b41258a17010d003600583870012004c01d8601045e217452b827d0cb200ac3739389083a0034127831b25d224d4004801309362d1c93c8faf053100ae004822f10f2002c004822f060a003439c800b001208bc13e86590c024e24502803b14ae21740098757005624d40e386a525d6366c572402b801a1ce401d875700160024117827d0cb218049c48a05002606243c1824b0922021c40a80910e72002c004822f04fa093c1c380130c8228dc04c808503fa009c15b87b2801b002c004822f14ae217401d89eb1795002e00480131726002401f8013031200ec0198685038a10bc21a8425045e08ac391800b2b2e0d340528d1f06321ccc0e8824b053e36fa005c22f005a00e404382590aea15cc56f8ae307962ba2004c00d0026543402180550e961d1c0158783001a002c0048013038a21cc0368087085e166c0c48df1138a092c2488dd315c6320c0f582cb1b5101b602a800d086a10bc00581c500c6010c3a587470056166c0098c35122a537428a83b703d61bf451b40558056003400580090026062413f80a700aa565c199804b1fd601b42568651130901b601d800b001a29f40158043002609fc053959700961d142cd8ab71a1a4afc8c98009010e396439d886080ab00cc0064043801a002c01d8043100a1d62021c00b00763954015800d002600eca86842f084a1c4c2df88352536142c4d2402b801a002c0048013031200ec0158d371a720cc457882110e721d5c304950d09fe109497482032342092a015c00d00160024009803b05e200ac3a580432a1a018c0e2868b084a1e442cf90751b122e7447c4043801a004c33c950c80570bc439c800b002600ec55b827f157200ac33189f90af900ae006800b04fe029c178803b1cce0024009823704fe1e4483a835b13f209c2006c00b050e09f432c8009001a1f749c4400d80160a1c13e8a5710ba00ec00680db0e8e3952006c00b050e003420e885d00264ba449a802b008316dc5d5402b80162f2a006c00b050e1a2c13e80090026062454780ad051a3a14128800d0f220102006c00b050e0034210827d002606245478289148a1a2c0568e85051a09445028659070e002412589c5092202545e58087122a0edc30e400d80160a1c345827d0026062454780ad1d0a0a341288a050cb2295c42e838700124ba41258935053e22cc04a85b5016d002e02a8043001a0024009818904960a7c0058283147a1d1c036802b00f218d404a861700e6076c23f8115064e07bc4ce830b17a501e600680430016015400489e104a900ae036800d0086002c141874700560574009818900aa0024125829f25d601cc24d879080e718d40ea809480db002c021800d05061d1c015801300aa002401d82ff00da126c2008c9d155101b617f806d05fe0a0c0c4824b053e18d404a81fd0b6a2f740ae8a5b05e23ee4ac482c105ca06ba005c02b00860034039800b00f63274220400b80f20034039859b0026062402a800904960a7c0158043041e183433c800b0c6a2924056828d012a07f42da8e01016e001c04680871d8e27bc55493b908025622046c0ad011902de12581890922021c046d04f05821fcc349400b8c1a126c2db8135015a040c005822080f301cc0158043001a00ec03c8747011a10742db8135015a329c14481dc811b003403c874700e6166c009818900aa0024125829f0086292418086a5193a023404acb2f159e04545d3408d83120a7c0298635149218342cd81d90b6a4ee4320867c80f30034039802b008600ec03c875b00f61104028883e80f300ac021800d2b2219842db80ad026901ce03980558056010c006820f0012004c01d87330f0607fc3ad860d0cf2231c02a82ff04062bd409a4055841e1834463805510120c0202ad3e705e100ae0158055001218349c48657193e004c03c808d098e04049a8408d80aa010c0049263005601b4006407980aa010c0049263001a004c17f806d8b6e0952015c055008600249318a5b02ba00ec30693890b86195c64f800d0026062431a80ab2a1e075417f81fd0b6a380401590df29ba441c16040558086002400981890506)) (q (ReplayFast.packedGroup 6 0x6761ce8086832f0e6404341918c8a021a0c7c3ef010d062e1f6808683070f94043407f80fe021a041c083010d023e047808682fb14fc04341798772021a0bbc3b7010d057600c85ec829717841e441378012367a08fc0d30b810476a9184ec822b11dc2a9410f80120e0207ec0fd0dad041e1dd93be81fb26fc4be8009124e092c399878303a227944db853312ba05a417e8e5f2016268c043824506b60c9c0da81070dfe043ca04907d0d2a03f2087c9e50a66092c49381e7139a03447d9905f0b4a275a083c009048a092c399835b064e06d4900892711e61d6c03d868d0cf6273470e8fb327a903f60f395c281d70024339937081d3091419440e18012370206dc0090e720c8c35140d9810e525c0c440d7801219c2062c0870976062205ec70f076218cc29b956f216e20cc425872b09b502ee0048206816f12e4043409381260622054c72b011b002461c407b801216443489108808312b4043403b86ba26bc29487ce80670024525402980121112009c0510082437c764820f002600a4172844d0ade070c3d8889b273500a60048244802700ec02080090066437c1168ec90a7e0f0c00580130b42146c10083f9154e2a0c54d8a4311ee082c2f586e30fca2a7c550884923b9004e02080090066437c028861324b208b4764853f10b2083c00580130ea61c1c05488d3154622e4046802927064c348b28a548053002c107805110b2437c764861324b200cc020822d001200ec05488d300261d4c55187071172023451d81d10a7e0e2405b8521076a0f6c52a80b51c9601ec0138029017625ec4a5897512ee14d42c189ba817706ec816865d05ba1bbc3bf40b78a7e0fe4293891d097a4fac52a408d8a4605f404640a9a1be0144309925900261d4c020822d00663b2429f8859041e002c1db892f214e2c04800839111360b8c0be8177015204d402a845d01563882054c00904ea4594148403b808200cc86f80510c2649641168ec90a7e2164107800b0b3600ec009875301520edc580900107221f6c0be81770e960152054c707001202a45514039807233a2009d0df00a2184c92c80331d9214fc42c820f00121f1452c8a670026400446985e706a900ee004803321be3b2429f80510c26496442c820f007628ec44f85bd160202ea01dc00b0c26437c764805124b200cc004827b1bee166c29f820f03a201ec74c803b0dfe525c05b88ad06ba23449b787ce816f0cb40e040a5934e41fc4b7407ba7d639ec3a29202808300cc86f8ec90a7e0144309925910b2083c005800900f618bc43183dd014a1bfc38386470c8222e42f68795147623dc0588275016e149c38680bd018a06d42bc8e490cca1a543b8879104860ba4020833703a2092c35889970e422224757882b1dfa1da44e889db13020ffc238941508910316005820f00a23b2403d80a50c8e190400490df0e0e184c2f68795147602c413a9259016e216447b8e4b0f8a197414990df1d9214fc1ee885911ee149c4318051041e1dcc17382430296009c9868123294d02fe5b581191bd102f605e934f05ce0c9a05ec7b12626444a05bc85911ee184c3ca8e4b041e014444d40b1a1be0294764807b0c26083c00486410e0e17b4054c8b914a9029603d80510c264964764820f00121904469875b0cf61fcc0288ec90c8e184c86f820f0012190451d88f724b200cc29f885900263a4204cc6cd0d7e36ea046c51f113605dc0bd8e4b07220152042ce1119521b043658e1280f7002c11c40798012239a039c63500db04dc0c4404183a6075498640338016437c76480330081015614180d50269010e2cf87150a4d010629f9402806700cc0c890df0f8a014430992591d9214fc42c820f0012010427d86470eb61d5c47b88e71d210106991803280770b4c3ad85b713bd00e659f8113176500ce8b58ec8801b23dc953400b8016003404c8ec8801b002c022800d013240e2006c00b001a0264a8c400d80160264006402b9abe0b5c716400d801a006400590570b1e4e7c2788f5d16490036004803880170114005800d006600ac1d34039848e09fa019c00d001601140048e6f0b1e003400580450012025c1d490391cae174c733812d19ea4e94400402d85c24f92015c009012e39ba006d51907be0fa402280090d1a4964266867b00160064006874b0f8a2a8c015853f09a22c0404b889f040a1ee2015c74b113e002433d8019154614fc26885eb012e239c580802b040a216c66082df0591003604b80190012239c2f5802b10b64b1c44d400b808a0024107861321be3b2440c925907be002c2f5800d045600ac473885b02f6226ca7682050f721d2c963402b8b3615ac2b6856f0b3a24c46fd40139c0e1d4a006c0971d91002e764809700163b24022861324b2206486f800d002600ac3a2889f0f4500ae498853f27d5004e764800d21be08ac0c4800b07be14fc022861324b2206412191c72446534405484630f721d149f5948d253a0dd2006c00b1d920f7c022861324b2206486f820f24ce0b4c3ad87530ada1ccc469800d0486004c31486ef0f21004e29f8e0710b500364b98e7b2411002e76480971d920f7c022861324b2206486f8859041e499c005800d0e8a227c37980d10f463472006c707050656b43ac853f11ee2bac44d90010a4e2a8c38b865f1719002e29f820f0eb61d4c2b688d302b6) (q (ReplayFast.packedGroup 6 0x2a8a1e8c1d1081a0d741e883df014b02c44d3802312de029427a851c87bf07c41eec0f125e50f461ae853d0b0e01ac00481a30162269c2cd88cb004601bc150889d12de06741e892be833b004c51a819c87a305ec1af853d0b0e3c5c38485cb05e6148403c871903d6369c17385b7141907960f881e4833b06742688237046607040d287f3005a2a8c01488d30df9068e07e878903a203f4069899d0346227c05b83b100460f44037817f123214f42c38f41133611cc1ff80b1134e02a4387835d05fa42dc29c869507b720bc1af901c834703f405889a7004605fc0d1835c87a303f405889a700ba0d721e4c0970f6d0f0e07a83b68353162c5a840df82ee149a058c8cb1015008e05889a1004603f406f9145134d008e05889a101be269c4658023133a162c3c186b701d5008e4a780b1134206a44b783c913360f0c06f89a71196008c2c587830d0237dc07583370cce1a54ad0887b06ba0a8436943c98162268406f80bb134d0f0e4a780b11342008c245847301fa034c4ce40df83a2037c1ae43c18c5e18cc18186ab0471037e06f896f0353253c05886491341037e4a780b113421d7c3878023289a037c35581a91e82034c054899b133a4fec3b241a9929e037c01186ab01fa0a8431983b881bf253c05889a100461d7ca26870f0a8a06a4a0180df01fa54cc150899d077713f41dcc2f91d3d037e4a780b11342008c7a080d30152266c4ce876501be2294418951f14124c8a0d4c17306062bea058c94f0046168c05883b904060c0c86b8d0103510ee60e883b90b460d741bb857b2602269c00488cb0e1e0be47c082e5133e1c2456c87070d462a2c10e82490b4d0ee6011835d133a11f40e8948910a2212c2999301134e232ca9782f9133e44cc4b1879a816302c44cf83b91196168c4b185410012163c2788ad7183e13bc38386a3145e2a2c10e82492832002a058c35d03a23944428884b01610ee698081d10b4625bc0118203119223344d3870f00d61aac87e848f27ba0cdc4268851271a4b449958eaf1dfa207c3b280090aba153c327872d03961f1c9b38eef0b9203f434d820b19950ede1a481d508cd0ed61d884770a6e442a1d6c96512dd0ea619f9024874f07c40788134873f0d343db411d869a03f2011c35d01260e9c1da839f13420744036846b291221444258023133e02c6a9783a880470d740e882f901260e9c1da813503d225bc036839f1342163c1d6930102ae066c4d3831700460d0c15b86ff016204721dac35d03a24c044d3870f073e26840498009019a266c2c180c3016a14cc1d388cb119a232417c9477133e0eb44b18ad512de4c540bc944d004616a42408b950e02213c2a6918f0b9245e21d6c54128050eae35680fc874f0e7c4d080f112de03b407380dd012607441d381d113420d740b983ab133e15040d782f5260213c43c289a687572684728884d0a020ea698089a6874f232c0a68ad51106267a1d2c99d06924da21cfc3a5018a0cac07e839f03a10e9651f94e4873f28fc2a28f550b16269c2dd8115066226721cec009019a09ca1cdc60f03ed0e660bc8526872f151c1a381aa83cb03c40f24395868e04ea1c9c71706c223fc37c8aac872303142dd4385aa8e03d42074381925a009c034c17900d10dee036813d01e208021bbc10120050dd60be81db09dd0dc6043930b03d503f607e81c715ca26fa1b3c34908c50416082950a86b30414ac24357820a497a1aac10509950816082820486a304142634103820a040a101c105040507f608287a2831304140fe413d827a062209cc139031104ee09d818883af075c0c441d583aa0622045c08b03110d363fe8188812f025c0c4407f80fe06221a3c7bd0311033606681888197032c0c44343896e062219fc4b503110cee24f8188866712ac0c4433189520622092c125031104ae0958188826304c40c4412382460622195c4bf031104a60948188826704cc0c4412f825e0622044c089031103d607a818881e303c40c441f183e2062203ec07d031103b6076818881df03bc0c440f381e60622061c0c3031103260648188825b04b40c441e983d20622073c0e70311049e0938188843f004410f4263937a1eda068ca1901a1028605081d0841b098c10643258b0632f2031c06311c10976365825c853b002414e432384222b6a18dc3030d0d0c6600489908627083c4b3430580c60c4a180c5912b2904262c2810885ff17942e842f18012260a176d21510d10096105802485cf002451d42e580120d9a171c009188d00c62b1803085bf00245ed42cf8dee196a165c5f50bf90b260048a988583002458342bb8012177215bc00916fd0aa60048c7a82cb00240b2429f80123502139c20f087909c60048c4284df0024591426b801222e2132c00907090986004866e84b3002462d4253801212ca128c20f1f39093e0048b048497002461b4243801222d211ac009064508860048e28843b002433d420f80121a42105c0090bd5081e004868c840b0f0c26441ff878615220fdc3c3074907de1e183aa83e70f0c1d3408787f2021a0f7c3f1010d07ae1f9808683cf126404341e38946021a0efc3e7010d07761f4808683b70e5c04341d98736021a0ebc4b1010d0756252808683930fac043408b8116021a0e0c3dd010d06de1ed8086812f025c04340918122021a0d2c641010d) (ReplayFast.packedGroup 6 0xf341048b430faa08c43f882a519fd047e02582e703ed045e0538117001203f434486f2822f029c07e806119da0b9400486830222045c09e834d0e22025a08bc06119da044407e82e500121a0c692827904f6032466c8cc1022e095c6664117ab061c42088c1190222045c5a18edf185d029e5128061014e34ac3638cec814f286c1078061234e276435d81d101a245643119257014e025c079813a814f124c23f848b138e047c4e54061841a018413e80a71971085e13f843504f90836004806119aa085c106827b175a24941ae809f051e08bc6818cc91a2a0c2c7a1420d99c600240308cd51a2e08341178cc91a2a0ccc3f6420d80c2335410b81e116720a3c6818cc900b2083210bcce30012346412e827b042e073c116822f19f62d2c664836d2b0d0976671800900c233545d6835d013e08bc11592971a2a33ec761836d0fde4a7a030c06103f224941ae8009051a05820fcc06119722eb4671892506ba27040fc8d1919921f4c310879283f3099c68a82cd046233ea0b0c277045e073a030cce3001209e40308245051a346410b8cc90c4209743bd40a785860b541668cf318ce07e467d4061814e084454a8a9703c2002401f827519720b5c16182d5059a346c6798c6719f60514170802702c213a4030435d959e04f21a6c13d012e0224ac143338d9a3e52175c6bb048a008c0af832d0fbd0b9651286f301f90a6e50480fc84bb0cb401142418c9a097210bca1d18ee33a43668d2683df502401141e596162cbc09e81171671025604a813c83c7029c94741e18fc204ea0cfc145033e42aa0ecc33301f9073e12086ef01f906866688321004505ae1a481d503d5032e5758282814b07bc005808680f30d24250846080d3226c1cc402383a202944d0806900f203f45088851103e212c246835d004614d417e8f510c664034281917d07a6053426e8aa5133d01e6052835d1342232c011817f03a2406c4cf800905d6269ca1d896f02f60d7c48689530af60b940d082350e0e2a8c5458a8c80d302941ae806901fa032c4ce807912de2684011847b207621349e889a710a21efc46581d121d6406c0a6899f02fa1de2065c0cb02d6068e399943082d702941ae806901fa0a84011817f00f208043c88cec81970d2403c896f00d203f41ae80a5134203d40ea83b708c61a5435b8401134e266ca7e816a80f30294011817f00f226741a491d9031a07f40ea4079814a008c0bf835d121a15ec2ba856902f6168403480fd1342232c23d903b10a2212c0d180cb0a4e1c340e8947d0dfe01e43ad40cb80d203f4052802302fe24342bd81cf134211ec81d884d105615e42b4835f12a605ec46583af02f22534775844f133603740ec92f303fa075c065843a839f1a5434b90a3134d068e05289a1004605f40e8901b133d01a605289a1004601a4235903b109a20ac0f1899d095e266c1ff8583109e05fc1a681fd06ba068c19b81e51462078497986e3036a037410b85e90896269c3b08446834702944d0802300d2078c4ce817f069a07f4257899b06ba4e344b7835f25e6293c51880dd05361bac37485e91a0a412c683406986ba02944d0802300d203740d1896f02d207940e78eaf109a39444cf82eb134e0e96a1d81d083cb0cdc79183ac834702941ae89a1004605fc078835f020207f44ce847d19c60dac681406980d20e9203fcd9303a101a605289a1004605fc03481fd08fa4bcc88a896e80d30294465802302fe02c4100817b06be01fc004837b019201a4443407f811601fc443418588020d9a058c097027502961d380b1134e0744052802307a206144ce8349031a25bc5dd835c831b0ddc0809362830b074401182fb03ca02c40d183a70a860f44a7189a703a21c3c011853b014a165c1f3818503e2025c4b78225010e05a436783af031a291c79741858162068c1d3854307a2538c01181d10a7602944d388cb02fe062423f817b06be08943b58091110e0374acf88890f761c6c0c243e7834602c44d38697074e150c1e894e303a21c3c011853b014a1c9c7f68889112625bc4158efd16da07c4849818d08fe482a0f2c62f034602c44d3869703a21c3c011853b014a05fc1f38889112620ac77e8b6d21261da42ac8337132e06347f681670a0a25bc0f2847f08910f9e31780b1134e0744387802307cb14ec17d872687a30f443dd8889074e12844ce802303a214ec0d180b1014a269c0bf871b132e06164cf913309ea06121e8c0b1134e0e9c06284a1133a068c020899b0d2e11ac2a1859b119620ac977959f288a3bac19b80dd12de0ebc97990030e9a05ec2db92db00f2149a1d3c1a3074e0f444cd848307c90f461e880b1134e068c05281d1004614ec7c6899d08020e721f2c3a70162269c0d181d100461c3c1f28e9b11220bec7a843e58346074431980a5004614ec1ec838907a202c44d3870f02fe0f7c4cd901f133e4b8495f86ff029a265c39243df8012033416043d18346074405889a708d60cfc198899b133a1a5c1ff80bc874f068c0e880b1134e1c3c01182fb101d0e465b688232a0507ce02281f282ab150c1c840a5814a267c00481a30162269c01181d10e1e0d7417e871b02aa461458e899d13360e243488fea814b01ac00488cb00460f444cd83df019a07441d380a506b90f7e29e858700d601bc02081db1e2e1edc0d28691210a))))) (q (q (q (ReplayFast.packedGroup 6 0x8e475c80850df20a3c38584e7049a1d14288850f0b22083c00480190af20c7418a843f038a033451c87f9045608b48e2829d054b4d4ca0c8aa2853b1b8c22b8204851f08e4042824d0e8a14342858611038a0a140a4831d1d710a1610790b3050d093637c820f0012096475c8017001e093430192550c220c0412e80cc849b09640118251041e00243858a2f09ce0c04066810503fa09a45a14239810a1644107801905be01ec1698239049a00a43c886eb0dc64d4a11cc20f05a601ec042823904ef12bc3c842398b22083c53d8f2100320b7c13282b9028e003c00b824f0ada1ca40428009049a00a40fb84fb0e320aa429380cd0c56097413a82771d1608e213bc10504564edc8b686390529097611b80750209093610782d300f609343758790849b002410d820f0012398430a40858b22083c00c859b1e8202ec19f80410936093416f8265049e0b4c2d885b705020ae40a3800f002e1cdc394802314f603f412e85cf0d721db40168ee3150a265c303808484bb006401484fb0e32149c315916d020a0cb45c1806f11a109367a080fd00820cfc2cd8591041e006412684d10a7a1c2412e802300423ae448392bf002e05240a3841b05fe4a9c0e88ad90e8a13ec3198105170e09a6037832d11a10976126853d09a2166c2c880090e7209647dc85b704d24afc0a2825d04db09140e2425d8032486c12e815a84d3166c2c8820f0852106c8388282849b3a9c2cd85910012071413484030e6e09343cf4269838a126c05d8f41041e464c6b786b9050e3d0407e859b0b22083c20f8abd0d7a41c43a28aff1d7109761818b2484af0d4c1374255a4360a1211ec049251d023e51f8b848107023c04142298f1203f210ac0c50429089e1ad8022844741cc0e842158a861df2106c6970179034e06980fc83ff07c42dd856501e6118c291901283cb076c97041af925a396c443876b0701020e0418026803f091c9474011803e0044947838682430914011411f8b760184248854282331e2419591a682271aac0d740d782e20e62057c261004502ae004820f019a0b8a04fc7810539019e4ec806080cb2c3c0114039891e275200ec177010d000603380950002027c00e803900ca02ac6738cc302421aec9ff86eb055e3392055c1210d76044c5d88ba316a60d2c375811880cf0194057809480cb007401c809f0002025405593ff00ce02b40328113174a2e8c94386210f221f943af820f1006110c1a840ad801209da033c0ab27fe03f400e8039013e000404a813505060484458806704362e9c673864b0f2202b492b862503c902b60ef885719c102ae00093ff01fa007401c809f001202ac3a5827700ca044c08f8bb5045a0b4447540ab813e002410c821b27fe03f401d801d0072000404a846b026a0e1c14188b100ce02b45448cc3174e4cdc05580590c42192c0098ce1082217dc06b83c710d502ae2cd92650082495c313862513f62de4081406782261b045d8406584aa019201dc09501560074033803b0506144409a93ff0f22079614493fc8077027c03381210432086c00e80390002025435d93ff0dd600ec2a3854103ee54449818113174604661578bae8077019c09a82830512025400e8067013e048410d811927fe1bac0f2828326a60e1c46987810a2614442868b3305e600ec0ff858f0eb61c1c55184c10cc61e7a01dc17d1d4e1d6c2b081d112b2252c3cb8245007623f20f2c09500020074033809f0242086c9ff813505061bac9a9838711a61e04289851100de12bc0be828916660bcc753875b0ac20744122802312d60cb499f89ae82330e1c2d881170c7e0bc2033c09500ce02be37493fe80cf025403380ab8b624ffa033c0950002027c00e803900ce083c1aa406781fa063c004811f04ee01966678cc323e22e9a00ec09f012a04d41c3845703ca1b74004821904ee4ffc1478b33042a019400e8543041e0d4200ec28f0dba00243298457003a2e5c1068faf0d7218ac1fb4065884e004a00ec1a1004600741858a86803b115c0328067003a0462033c7290dba115c15c80270df602ac057842b0afa162c1a840658e52005c0338065005a4ed210ac1350dba115c1078358841b1dbc3b882ed166a0c9a0f2c9ad026904fe2139582823f044c3628bae822f1af437680fc813f027c658828727fe0b5c3a58cea813f0a1c000811317424ffc16b874b1769000600082871652045c9ff40018002027c08f8b2a813f2c2c5978269000209dc596809f012a08b44758b2b06da04fc1558038827f1b9c09a8457051e194c7d78b330ebe0c2c111400196862cf41418b2f012a04d4000828d0dd600e436080fc80032cf45978b0b04d2086410d809516761b2c07e86e300722cac09f84d904d2412c2fc826d10d62cdc1139583200e103400080050cd904fe3258269209617e40fb886b166e089c1148d4c823f2cec5978b0b04d2025413b8b2d1686027c30f8269026a1ba407e86c500720a3c599830b047904668eb8102822f0b5c3a58b40812b01840f28095023204f2088c0970279029e08b80a701fa01840048ced0c8628241068cc1023e34a43448111042a344c2ff83cd007a2d0c09f823111c50856ac180c9069908366768061045e08645a18119079a04f468980cd2b05047e3338a77022e029c07e8a090c7e00243218ced00c20854143811f1a26) (ReplayFast.packedGroup 6 0x8413a8147009a18442c884eb1b0a1fdc02084af030606dc0a0814301be39e43c840dfa3320942026c24f0e560994011807b009a3d0419f80410936035e07e81d101830cb40e1404d841e0b4c03d804d04ed01a60fe8000809b083c169807b009a0d0c3c8404d841e01ec0068009009a324c7308d5318e6005c16987910dd60972026c1d100320b7c2c88009043600a41278021041e099413a82a907120b4c395802300f6003423585370f22127419688d50f9e106438783b1009a0bd42bf830311a10136467806b07aa206c77e8e770ec90086006846b0b22083c0048019038a0084034804d04ca01ec8618f3b0046030410d80d703ee0aa406380df03a214dc11cc32d11aa26bc3e78581226e40bc38791e3115a053419b902d1281037e127872b041e0b4c03d8f4109360a0407e81d103860a8417c80df045a22aa0e1c7cf07ae106206fcddb058e36aa026c1c50c2201a4010820f003246748c988d304a201347a080bb093616dc07e9257211901360e280210c2201a40e180192326234c12880d7001a083c11c815f03fa265c0d0823f045a08ac02680df04830d4c01142398032071430880692326234c38586f5001208640068591122e491a0c7c01911362662034c1c5001a01a429e8541031e13a44cb823901ae08b40fe823e847301a40c78021001a00642a084e9132e14f40e280d703fa08fc1158238847f33bc1628c64847314f42a084e7041e035c0fe81a1145208e4026c04d01f908e629e854109ce083c06b81fd14521d1437182a4831f01a42a0853d004207140068591041e099403d82d32a42008c3c88343050610a42798a67020a037a034c20f00d2063caa040698b22134401081c500120064308870700d2070c063842909de2b540408171047208fc375925711ee463211fc069001200642c881c3018e10a42778ad50102500211cc171041e006412883050ada13ec1b981170c522de20e1c20f050501a6107859101ae01a4277818f88520a0a0a5cc99058a37aa06bc20f001203341414069801a083c2c88255108a4d3c011815b0282008403484d101be0a0c4cb8021001a006406b40df9e8207f41348b3081af4d3c01181d1038a184437f80fd0c66035c2cd90b30e8a13ec18840d783fa336c5bd82a111a101a6107800905060334533810480430714006820f0082075c257802102fa076caa086110e0e01a412c83050046069404286ab045637f491789971c2a363c1208d7480d305f40ed95410e0e0714308859106ea083c12a84d10f2223dc034817d03b655043a281c50b220dd4268820f001200643558157010a2a8c0a584030ee210fc06b8a38810b05dc0d283f680d323dc00c81fd02b621140d0814105fe1dcc06f85ec804312bc020820f007600840c78547095e075c020800d00320714308919311a6094410780fd03fa0684026c775116100862578041001a002401082590bba1e42010c041095e07141078021009a01a43089199010a167c69d8163028642cc14141138282058a042c1c5008212bc034861123321e441284069841e00ee03d879105a500862578041004200ec03d8790807707140048219003246740e28611095e01040108791118e1d1401184af0082075c010879101fa079c0e2800d08d61644107800900320a0c21481d1007608b411583f7065a05e446a89af083228e42c09087205a22b201dcc7f054223544d7902f1266245c0894021838a083c8c48250801b1644107803b001a096401083750472003412c8729007612bc0f386f9008709442b68221041e094c2c8870b2326180c7468116801b00ec11c820f001a05f47538287001208e437c8085007600340be8ea7038a08fc2a3850d0a161d140eb8591019e107c02181fd06f9003611c8745007612bc0428009001a07140e1806911ee42cc1228728849b091475c41c3841e003414340438afa41c489a400d807608e42c8820f001a010c21f81db1d4d010e00681470472184401d84af0df202142c88019080610142f681770f223a9c021921b1135051e2c8820f0ae2216421f400d84721d1401d84af010a002420f8069001a3a9a034c0cf018e00642ba856f029228e448e8068807708e40428591041e002400c803b028e15d42b7857904a6052475c81c3063a071406087b11136093448e8527077a0a0c10280cc849b051c11c81491d720c740e282530af600ec10786e31d4e0a0c214824c828f00ec11c8591041e002413687390e6e1d140108eb9002e003c0a3830109de03348c98ea71ade09720a3c20f04da1ce411c8eb9028e1d1401d86f90032183c18284fb0e325514315811684db08e40428251050a10a420d8d8504da0e84953800d0b420d0c10181651d72254400b8105000109b611c860f001207dc007805104da3ae2142c28f04a208e404282af04720a1412b85ca850b0a3c07e8251047223dc0e8919d23263a9c3198d6f050a29e416a8ab4851f00ec00c828f00661ca2147c2510dc60d0c11c8085041e0934753828721662b4c2d082030bbd093637c8591041e002400c870909de369c2e5814502b6219456c84c1283100ee11c86f9010a142c286824d0e8a0a3c3858541053a005c007814921660abc1a181fd020a00ea157c01905ee1e42155c9d52076255a14ec085047209343a2850d0a163ae414e90b325d602ac0b28204853b)) (q (ReplayFast.packedGroup 6 0x83c14389b100e6025c11586ab132e01da015c04103a203f4006820f0032010c03d824f05a60e0c3c8804d069e0c4c0cb86130c0a18cc248802a809b0034107824f00f60b4c3c883830e560994011801905be01040e880fd0b2201341968651038603940f29030809b03f4302802901820692021c1d1001a164410780090032354c02182f5132e0be4980886502e601342ce84011ff603fc21c80c71472183c26b8063029227f41748521231501363e781d101fa00342c8820f003210640268403233a10e40ed83890769013635c81cf0c061fcc6b782ee8087083c0048d530dfe01040e880fd001a164400c804d070610e42008403080a01d431786030e4222244498efd10aa0264021822d038a0914011832d083222f41c987ce8133180c00486231f5e2a8c29780bb0bba008c1968651135e44fc46a4075841e164421c84050802053c0048d530dfe03f40e78e8f0d2a01d43db822b0d560714122832300460624196834100c101d631994c90e420a844448891065e1062026c20f0012354c37f804103a203f400680190712183c69d804d039e3a3c34a8075013214dc0fb87071e1a061c3c887cf0e8a0ed47b584190e6216240114099841e00246a98075001a073c30783890dfe00640ed9193233a1c2c4d788d30a5e1bd412880ab038a08ac04c86b90176137c46a40ab8012091c1458aac81330d2435b80870a861e4203ac20f001a073c07e860f1a7601040e8859100120064150832d00461ce412c824505c623dc211857d0f6203fca6481db232604dc2ee919d0d710136307820f0012354c020800d00ea08b40e28a35048a008c04c832d0462183c02080fd001a083c02692570922393c037886511a10136116860f1a760104006801903b606940e0870b11a614bc02686f504a22f6447b81948133188c14692570a5e061419686510d722b2c5ec40758c5e183c69d83890dfe01040e880fd001a083c00c8043059e188c12892571d5223dc0e4818b0382467438587210a5e1bd444585270c76044c63f82a1017e26bc29682c509c9010e70680990085013607e84930ca2520446a40439c1e36d2020c0fd001a083c00480cd073a0f7c20190c30c1e02ac1418287008201cc1468289039e08b40d982e880830a1c115822f0126265c747402183fa0182006c00d0b22002401080411e820d0c730804d008655240a54043809a008410780090082354c02186eb068612bc00c807514ce041411b40758012083c14380c715aa020411b404d801a008410780090082354c03a80430dd601343a282871e820d0c06b830318e208ec6e88199057a42ca06bc15f029501d6a4a8870808700841078041009a003400c82511aa21cd4021815f0e16180c03a40438e122bb4173404183a20084026800d08d6083c00480190082094c12c82510442008c6a880431b0a14dc85480cd018e033c06b849b022e13a406f411783a203ee00c823881bf1cf438482e7020e1ad407d8117028213ea06bc22104a21cac12c80d70045010e020800d0042354412887350ae6013410780090032079c02181db0e1213a417390a9034a05dc04280cf022e1aac0ad8629106d01060268021001a16441078009050e354c06680c7083e037c0a3804101760c0c0a5c1fd18c501060268021041e0a1c20f8591001a00246a980cd018e037c17a81d10dfe11ac3c8804109360a0429b87211122224c74d814b0c060bd4181823700d63f141c88956829701340068021041e0a1c0048d53018e1e44020849b028e398495f91930b6221c447b80190e16495c37a889b0a4e0f8c11b41478b2200340268021041e0a1c0048d53018e107c06f88f70e8a52542be83031089037e47b8745003231c4a4a857d1ba2050c4228b25221e08ca010c14b01be0d0c19f833b03ae01343088021001209d437f846b02ae051c5178250828f013437f8021001209d406f833f03ae0d0c07e81d10c6608640a3859100321d1447b879115d6057439082f5113650fa0aec02101be002419f846b03ae074444988550a6e164c0d388d482af03f40e886330a6e164410789970e422224448889310563a6c440885505560ec41e98389215210fc164888f07fa15e43c8869520b20374347840e8297037c1a180fd03ae08bc1158093026607444cb8cfc81bf01340ae822b045e083c010800904ea164406f843f080215e42b582c922320864308800d02ae265c0c1804105020414533814a8307063c0c184ae82af006404080272632055c8c9870b07c61bd40c94183820a265c0fe8a67047d05761078021001209d42c880df087e100c2bc82c9223208640268611003209540c18041095e151c042815d0f221bd457a8135132a080a0d3c32d0241060e010800904ea037c1648255041e164421f8401001a060c10286eb000209a40d392e484d34c8ca01425580d2060e2db800081bf002410c802104ea051c02686110dfe0034235820f00320e2420d80df030607dc27381d10a6e09547a0849b01fa18cc1349403132e1c844488e9b07b20f4c03783b112ad09a600c822f04560afc0a5865f15b2265a12ac00904ea06dc115825503fa265c11f4255801208ac10c8275028e020418d8591040616840e9922b192906dea018068830701040c181db036e07740348055040616840b78c3b0a4d015688281ab02da015206fc41b0012) (q (ReplayFast.packedGroup 6 0x46fc01141bbaa72008a0dbc4c1004506ce621802283431e740114015802a008a0ccca230045065e35d8598832b0c6401141938d760f82087c10f0045063e83c80fc83170c1c4b14137826e008a0c3d4e70045061635d8acc83071aec56341619222008a0afc6bb12390576783802282b74b2401141578fd2008a0a9c3c50045053e138802282974f2401141479fba03f20a2cf2d004505068138022827f1ec40114131a402008a08bced30045044e44b802282233e3c011410584de008a081c739004503fe39f802281ef1e0407e40ef8f0e03f206bc6eb01f9035637180fc819b1b8407e40c78dbe03f205bc6a901f9028e0df802281331b9c07e40958dca03f203dc3270045019e194802280bf0acc011404b8562008a022c6bb0f21010e1008110803f151c1a381ea802f150c0f5400f877a03bc23140018176035c0098a35003e29cc18f80130176035c00f82930532315c03380450002003c00b8287009607dc504807a802f004c11980bb04f20c0c04c400f8176035c00f8a7318ae019c0098293053201141198001001e166c00b804b009e0a1c10781fb039207040d284d3005a324a00bc2ad03ee0694189400f802628d40078017001a0ab200bc0bb0026012c143820f03f607243a5869c801f004c007804b009e0a1c10781fb034a282429787911aa1003e15681f7034a28242f687910dee0942000c013146a02ec06b801f14e6019c00b8001001e010cac18038808702dc0ed4039834a2a8a000c067002628d405d80d7003e0a4c539829918ae011400b84e7048e00042cd889f0146009c0258a5c80030a645398293007243bc06a8a41000203b402181da8073139c275804b036e03c44a8837a802f004c05d801f052629cc14c8c5700ce01141198247002e017c5b992190392150401c804b013100e687780d51482080401c80ec80bf013c87780d5148203b402f8eb30002076c01cc03900c1017e0cd8188800343bc06a80ed04064a3c0004017802628d405d80d7003e0a4c539829918ae019c0228247001e017c00b9583039203da00bcb73002e16347908f050a1e254c1009037012a040c066405f828a05043f982f2808b01140c5823100be02dc15a4067802608dc033800a80f71e4403d40a389a21fcc5bc401f86be007a033c0bb0d22073a00fc0bb01ae004c00f80c70512019c022926f03ee0ab40e786ab012e10d40c4892480cf004c0638289017608dc03382331a9e012c06681f701fe028c34f40678176004c143810504f9007e05d8013003e08cc0338217051200a406680ff1d66028e181818880cf004c00f8233046e134405d80d700ce0a2408280290156012c09d958302fa070418182010b362b0a033c23701ae09f414a804b0146560c9478a09024603d407e8eb300cd041613c82890051007e0058013003e083c143401f801a011405d80d72b06488c04b801f052903fe10181e081f7025c03640f7a4b23c8206fc0f7048e0a5a06bc60b0c0a073a067c7b104dd030616682d7189d02ee00980bb0181031e13f875d04f903060ef81dd046d02ee00980bb0076031c09881331cc209f412280fb02620a1c060804f001e182c0fd81330fae037c3a5879109e20e12063c0131cc2031c05d835503f61a0c06740c78176004c06b804b07420adc1aa403b8026398401d8013018e012c02280fa818f004c06080cf204a030406340e591aa22b451988d0807702ec00980e5018200ec1aa9025018f031c143403b81ca02ec06080b7007503ee57e823681cb011402580bb0026398409a835501ea1f5a06fc43706f1035e06080cf8026398405540c7825e08da060c60b027d02ee0098e61001602ec055828701920ea411b40bf92ca22b205dc0131cc2182cac181fb001e012c027827d16e629741268d50816f183c006958281570a1c13f804b03c500760d2801c813301a41bd40818402018203dcab101f901ce07a8072802700340094077868a11cc20c40758402029a031c5470a860802028c0b701f901360b080728063084c1089215004600c418583091b1500c61098211242a3644011402b9246008a014ca8f00d900360158029001a083c31f86a7039d00a60158f41001a16441078009003200c416f824f21863cec014959107060e741d186130c0a031c0cb81c5039e342c191804380720106101806080630034107801900620104160827308062a8c1cd8051050d0106015800d041e01040e786a1041e00340208009019e031c06680310b2200ac7a0801915460e6c0a781d10496342c01c8043004601347538eb9002e0972026c53701f5010e3798745001200641228261053e04dc021832906421f8c1018dd12a86020469a91048083002406780310056003410780190c06234c12886df009a35bc551804103ee053c074404d841e002412494188083008c01580190c06234c12886df1e8200c400481d10a6e033c06380cd0b22092c006820f1ade2a8c0a981f7029e08e401cc479007100c60158a09005600341078019039e1a8455180090082033c063802b1e82083c00681cf003200c40e2828d051608dc0d786ab0c6e0baa018c0090082033c066802b041e003437987451e82164400c803104ea010c3558547122e1edc04384230a3605e42be8a391ba206ec10181aa80873a9c4cb815f03fa08fc0d0822b2a860782020c02b001a) (ReplayFast.packedGroup 6 0xd1446a858307fe0194038818f0f9e165c00d80250e6201f406e941f09ee140c223830d23c501f61af90031cb606d4041855f044a29a40868ae080e30034012800900220d1403888d500824eec426882b011610641ff92ed00fa01fa045c3ab011304048fb407f801a00441a2807111aa00940208065003608e403f80dd135e061c0c590030ad25522038c22900e101fe08494e080e3003400880d308320d14012889f1baa04244d74065801a063c00887cf068a009401080d3015210641ff8065076200240e8870f216e1a540008229113e0542032c0250442008202cc5730aea01ea021c00d04fe08f4141403f824209040b983030376077a01dc24103650046006802500220cb40194025807e03dc05b809f11c600ec01f822b03ae04bc1188024807700ec14d803f00760474012403b801200fc3af804300760164009823680b300fc021809f01ee344a01dc09f00762cdc6708d13012a031c6878d1100b2331a01dc00d0076181409e80c92b0501761b5930280870e2404f804300c201740328071019a035c6954071945203546904065871218bc1e78a2901aa2cfa02ec09f071200fc02e862f00e1017604f804300c20e2401f875f00ba0194038c0f71451019604f809901ae34a46768ccd00b3016434c405d9686035c59d4043813e00fc23580f7014d00fe00680b7007e017406e80e513d2272c032897b067a010c038895b0f9a03d44ea4071801a02240388043016e00fc07289e911de272c02e80dd013e03d407380ed13aa4c7c01383ff2a3e4014416883113ba209c45285850716105405a807e8113003402e8129008600fc07289cb013e018407a931e80e302240068043016e00fc07289e91396017406e807103b204944ea951f1062229403fc16525e20742038c09f00e1010e04f811d0086022c038c13d00120322021c00d023a02dc01f80e513d201944bd833d11de017406e80e701da009c038895b00864d949118d870fa20a6c454823b00fe01f634a800080e3003401f80e5139627a405b809f068e05b4802839713ba05342c290bf03a10196078805d807e027c02e811913d1017604f92f300b9003e2bc800e80bb00fc05b805d12f602dc02e809f00ca27540ec813b00d6024c077895a80cb003405b805d13960cf404f807108da0184196809f0296090406a8d08807f003405b806513a200fc4e3807d016225d40388475299a3f6407140b180fa027c979407d81ba03c4006806513a2237c4ba81d110ea00ca01fc0f5001a076403289d111be02dc04f8139027600fc035809300fa2554058897501df2eec0e840b1a18e171a032c09f00ca0764058813b00c2120404b40b181ea019605880650b0602dc4bb89db01de0374280884d24620742077c0b70b0644dc0388481299a038e34a814a8163027c1ee4071823a027c058406580ca071400480b7034e0a0a032c13501ba038c23783ff0b0602dc04f80b501de047409793bb07622134427882b104e112473e84170d2a0e341c786670c9629dc0b8806500e2252a032c1d11dfa168c5198981001206c4978833700c906c677e9061006505c604f9531026b11bc04f823904a1038e2378583013e038c06e8239023a0d1c09e80b50b5608e42378583109a213c4158827283e39f41d78389003d038e23783ff0b06027c129853127760ec4426884f10a220ac413884b0892073c12a8e7d082e0dfc1c58135025e038c0b8816f24e1038e04f8253039e11bc9dd884d109e209c2c182551cfa0ffc20b8135025e0ec441584490c960e3c1c6823902fe01c6071809f001219ac437845f0f521fd403882a7165d05c63338a77013e22fc4c08979001240142a080c90186009c0b881b105ea07443878727286a44ca12ac09f016a04d60498134839f14c409c80b5039d094e04f811d0729094608e8060839f4eec428881f109e209c426882b0902160c1ff823921ea105c06e86950cce04eca7b81ce849b0d1c02142399922547a0fac00d1d9d03be2378060816f027c1ee80b7003600ca072c09f023102de0e8824d01de235405b811d2602039205bc00d068a027c03081f5090202dc1e140ef813e08e407780a6849b00340fd88ad068a027c3e780bf0e6249fc08c88d483eb003416d415182a226ba0e9c00d03e9033e0e99002813f027c06781d1001a027c4cb824d03e203c40c7824f1702071419687cf068a160c80192311dc23cea127c32d11a9093604f818f065a23443e7936f1159027e006801903d228fc126832d013e0d143e788ad256a2352126c0090032048412081b300be077a0fac3450f9e3eec46a40cf819e070410040cf81e20442014c279051a00a205fc307017d008e067802281fb1aec0fa40a9815203f2125c6bb06a9091e35d87d681b7008c35d80da8233046407e42458d760d42121c257004503a60748022847f1aec92b423b873e03f211cc32b01f908862e280fc843f087c01142178d763eba068c6bb01a1084635d8316813f027c07e4033804600cc07e420f968e008a105c78d004508161838c1e83f70c1c3f541f794ea008a0f3c8c501f9079635d898c80bb017407e41e3a3f2008a0f0c67d0045077e33b80fc83bb0aec01140e181c2008a0edcda30045075e15b80fc8393393407e41658046059407e41c5841603f20e0c023048603f2046c08d01f9009601280fc837f)))) (q (q (ReplayFast.packedGroup 6 0x9fc023c04705aa0b5c646874b1915011e6a4874b18dd01060048219008e069c13e40319c960952008c01100822584018862f00020744034832d005a02bc4ab8165129501060088031000207440348543116e51e46fb87831eaa18244c38188805b150c250811680230084063800103a20bf429d8011267e00b44f1832d113a02bc4bc402d803200040e882fd0b1600c403485430b3600242688041240a1c243838071005a0b740bc81770f2a09ac6d3832d00960662038c0010056031c99d4041865a002401d403183a20004015832d00620504020870f0a06141c01081030012076c1208105031226040da8061028e3dec25089da8083074429d82fd02060024063932901ca2254333880d06de0cdc00a8121008500c61968001116e083c4b0832d0206002406381db03a2026c74f894a8023162c3c18251066e00c4340400183a20be4020808b2912214c4408085049e07f400480c7030e0cdc008862f00d21aac3db801300021a54038866700190046a44885311022144425853303be012439387210cce1a5438686ff00220b4a042c24b048a0d241278203001202ec0fe85470d560fdc31780c70082022c0e8948910a62204024869501f22144425853303be199c0c8808500860cb417c81b70e421bfc0b0424f8082022c030824b049e02ae2a380aa84b305f45519540849f01040458061048a031c676824f2a8e0112127c041018e33b40458061048a09644a5824f06c209047ec896084b301040458061048a031c5268ced0bc60cdc127c14b008a1adc0084041849e010208bc349014902ae35592aa8083040c01580af048225ec1018041048a50c44f480452841008601080ab037602d408b81d7a0f600fa08bc0c7022e00cc0b2807d03a208f41dc4117865a045a055c021016a4c04015803f0156522c0e840ab807e064c2d1802b01b602dc0eb8851109654bc0e8400d801a02aa07ec00d1a9d004607e8010817b02f4008424b801a092c00842478022003412340db81b6004212bc3c100210916008800d04890956006928e841b083400841c3838600420f9c00d03e5029600680a4847f08fc0084253801a0dc2005c00d00150676006819c84a3201c0084249801a4c2a10bc217002108f627e801081a3003406880108477004400689d884630efc008421184220042114c011001a35ea112c00d1c4507de00681f683cb004400681e48443386c0084205907a00420f3c00d2b31077e205801083b3096c00841d7801a1f0a0e9cabf0021073e4a180108393003418741c5a83a00420e0ceef002106ee00689ca836713840084197832e00420d8cff5002106b696c80108327003446f4115822a00420c7c1ad002106360c98010831746dc00841879e0200420c2c1850021060e0c1801082e355bc0084165aa6600420afd2cd0021054640780108297057c00841478f82004209dd4bf002102ce00680b2826b4f44008412fa03e004208fd30f00210476508801082333c64008410d9e8a0042085ca0b00210426a15801081ef403c00840ef9f820042073d2f7002103967e1801081c73c6c00840df9e9e004206bcf5100210356419801081a7403400840cd8d8a0042063c2a1002102de00689c8816b00344aa40b188e20042054c4830021029e3678010813f1b2400840998d86004204ac4870021023624580108117124c008407d801a271a03cc6d1002101c6369801080d318cc0084065891a0042028c00d0689012636a8010808b0114008403f801a2742010c1d1001a008402490c9007e2742024c011054200cc006889d266205044e8402180420044006824502fe07444e581fd23b225d472f82110d6e07ba010c17f00560084006804913a200ac030817f21920622024c1d1007f004415094fb113a02bc019c00d12e900ae008800d006600ac0c4849114420d24235818c80670044006848b0926272c1a282a1144200ac0f68975006627440e88011001a0eec1a2403380220034248848b0926272c03c8a2080570044006848b08d6124c4e5858b023d009697880ae8023003400880710832019401f818f0f9e0d140128033005622b4101805120820702015c009001a063c008806500e210640248025068a2354881884d01161a541af801b01be01a4015812100be07240214069801a0d7c0c7801100ca01c420c8049006600941a288d522062134045869501be1f3c0e881fd00361cc40e981c50086092410289af061a133a024c1d1001a019401f8051004a004401981ed11a201bc0388419076216bc2d9818f0f9e02a41a283ff0e1e42dc34a933f05f626bc29c83da806700cc858857b011a0034008801b006628340bd807100ca00fc01288d506ae0244024898b0a8e06ac4d7814d205e0742024c00d004a004400d8033141a01c4032803f06ae02440348049053608da019c011115a01c420c80250066074411081470aae15144684077a3b222b2038c3ab01a600cc080902880670034008834511aa160c0c787cf003622b489b803280cb003400880250216034c03b403f80220094038803f0832034c1a481e7008100fe0388025007e0884020403f80ca00fc0f689b30ad242c201fc011031e01f4426808b0d2a00fa045c00d0f9e0d14a60807f8e6202ba03ec00d002223541a29103004900fe42780090022019400d835f01be00fc006882b0022) (q (ReplayFast.packedGroup 6 0xf40fe88d50402025429a922d109a20ac77e804f2056011c088404f80420374079818f0831011e3988222807f23540e880210b061d7c0e7813b008a173201ec0210ebe166c01e803f032e10641ff8047075e14547758831114a00242c581d10a761c3c07390730216040c2aa83370a1200540b481f7014622b2023c021005e00f43af803f032e10640e8804f00a216cc1ff801b02fe002405e80bb018a062403f9073008e22941fb8831031e1dac04880dd019d014601083ff0d3a02f42a1404f8042074429d803f08320ffc3af8197007a006c46188bb005e16dc2da8009017a029431780470a9e1cbc3968731009e199c10e874b00f2035410b8e3710fa0ecc413833508261fec2fd885e809f1cc4395862f00121c3c53586ff0e3e222477e81ad0ed2037419b804d82420a42023c0210c5e1c3c29d81b103a62224333871f0dfe06940c88bd4807f00fc19884a102fe0744387899702a100fe023802f02fe00fc0448188807f011c01781f101ea22b4232803f03a1011e34a81d1004200f40178047115a07c403f90731146212c40f87bf009a16bc250806f021a060409789ae809b011c456807f20e6228c40f8101005e07c401e804d0af20dda026c36708c601bc1d781c0808f00bc0bf81c702d240240c480f5001200d201fc57902d24024121403d804200bc0bf846b011a02a40f281f10a8622b40b480090b1600b40e8870f2012040c01e8579080e03d450f80e9230635bc90289ae807b0084054808d08d603d41b340338042023405481e50a8603d4019402f805e22b40b4803d2012074201ec021048200f40bf80090b16053c0e881210e1e460c4d792350a7a3acc90280bb0236240495f403d804200bc456875f11aa160c04a8535245a44dc42682411d5e00f4082803f036a0374a17403f848204140a785690af2017c0838045032900f6010875f11aa02540cb8419290e002401bc0dd006b04840f1402fa3b200ba019c4a10b7615941b3402581e600942bc83310c6207fa017c0af0e621d7c0cb841900424bcc06e818f106222941114025866203cca6d81fe8043014401080248053151c12940258052009405a81e907b9009601280290376064c0bf802f007e074417e80f106ca396c4868569203602dc08c817d05ee480a017c029005e00940dd80af01e208c403e837703aa15e41b3402f804a06ec0e882fd0e1e037a012c02900660744010802f016a162c17e815500d200ac01f870f01ae222477e8024806700a401081f0805300a4019402b9bee51e40d488af0cce1bfc235869501dd00a60148001037600bc05a802b028200fc99981d0805f162c51f94370a8a05544ff833103a200fc08a807c80573c4c3e888a9067200a40dd81d120c2075a014c5a3005205fc01982010056073406881d0805700a4019816902fe168c100819300120e9401f81ef044e0744068903b10a21efc765806b01c2077409086af00be04c409b87b504bd00a605a8029016e3944428884b03a2095c47440298326168c19680da802305bc0f48144801b025c0b54005800a002401b85f5001a010413c802b0e96305405d8c0b007a00445e84005806e0b3400480370bea00340208279005600a460980bb000900a616b8036800b002401b85f5000a0034020827905862ff45fb8c0904120b743ea8c010fe20dac151400d805e003401b8133025230bc3a5812905aa0b0c16b80c1184e067c625400d800a00dc2fa80cd001200ac023805504ce00d43ec87ab005200340268b7c8053001406680090056013c0148e1e809f001401b80cd005607d4027804d05aa328202ac00904f200ac0268c10808f00dc056802b00aa31543a582d718a500de017800b000a002413c80ad0056011c5e08d591a5a015c01b8c3280af00ac0568047005e015609381f8808f00bc099800b015a32dc0178133000a002413c80ad008e32b401b8ba0808f02b40178133025230a2017c62f005d00de01b84970fcd0016056862f046e0014056802b1a7e04cc6584005801209e4002802b17d6011c5888133174d011e004800504f200ac5f580bb17d20f3c9548057171e04ac5d340058c5e0014017c0ad046d001600480350056011c002809d123635b4094802e808f00242fa80b88083027405c402f826630aa015c0a70082011c056802b0016372c69e82d70e963722015c047001209e405680a7013211ac015804d17e235145b3957f000a00ba026c0090051011e053809f008e01046e3801310d9011e0538041013e371c009828708d600ac096804700ca07cc0548eb30375011e0158096808300ac1e5846b0c5e0e241e4401180b6246a006c93d01710006000858b008e0034196815a801b00341968102801b01c400081d105f2011c020858b0022166c00480c70eb60034026830315b9013601880ca801b00342a2859b04aa010c143821b1d4e34ec38586f5009a31fc116822b00a616dc02a404d82c605b40a185270afa02cc22c845b08a60132038c00103a20be40088047001a0064020858b004202342cd80c709a24b8495f874500620a0c5758303265a2c92006c0130019011e0008021011a004406380470e96074417c83030f9222ac6de801305b24b845018c80808f00242a2869d01763d4c0e882f926763e940cd82d9058a4afc0238de71d4e36c2020c0090432031c020832d0242) (ReplayFast.packedGroup 6 0x16ec51f804b83a2258400dc957005a0832009c009002e010c2c5854300e603140aa8a3f03a2258411089570e1e001c02b801b005a019c02888250aa206e41d78097024207ac0098058802f010c10a80430b161e0c04788b71bee087439982070eee1a5433381d128f21bfc00c804b023e256443f853d002d01ce250800080bb0cc4000400380ba000a038c1cd000501be108800280db02840014021864a0082035c7cd0041019e010818b00050196518800280c70614010405faa9e008202dcd550041016663e802080af53f400140559e26000a029c135000501460858020809f0da4001404b81ee0082023d3610041010674f800280774cfc0104039a666000a017d2f1000500b61ff80208053160c010402785fa000a00fc3390005006e0588020803302a4010400f865a000a005c2f90005001e19e80028003000c0008021001e001c0f8800b015203d40e88069003201147179159009d0066aa380078006003c00580f50012001c00c820112960744034856713021c3c99488891dfa4bc401a4019804228fc4bd93bb10a200644bc8e7f0e0a074200cc58f0a82074400bc021000602a417c8108801f008400d800b81ea0d9c2b2800f01b2005c09c803b0015005e01080f506ce159400780d90012005c39e80fb04f2006410988ef037e02546f9401981ea0d9c204800f002e03ec0f3873d001209ec0648a2d00320b741194019800603d41b3801701f61cf400482790af215dc1968066802f003c07a83670aca03641db86b70089003e07a83670aca0d2400480070b3a2304007802d0a86025c07d8017033a03f2007c0f5076e0d2407d86b7008a0062005c00712f6002406480c3004a05d44778027001e152a003c0210086002c00380a900c2048c006c00300120cb401a4007800e002c021859d0692150c04b8009010e1df434e816b0192162c009824903a2538c51f8123076e0d9c34a88110aee00343a59385029a007c453802911f60672014c003067a364a00fc00300122db487588b70339003653b803914d5001e0058043038e001c1a4800d0033025c00480c900ea151c00f8029005e0074302801905cd00361a481c70012074400680a5005e018c0688080801b010c04b800903a2032402287330692071c2ce8191034a003404080610a8e007c014812324b213441db80190ee238d4293400d8042010c00480c90e660d240e3859d012a034447782010246007c01483b724b2134471a87710305001e01080a9038e020418180210152018401080430016002406181c70152020411281230466086c0098007009e011a005c0430016012c07d400b801a010c025802101520a1c103827d000a0024036800b009e38bc6af8c0d18a21d2c1658040809f287c11f404b808603d2006c0130019011e001805306da098a006c00d008601cc010800303a201a4054822f045637341b68e0a801b011c02181c700c60032023c0210086071c09e8061015209342a194e280870004001403d840a008201dc021012a018200dc0a900c1000e01080030f9e00ec46a80950b0600f400d80090e663974a1881d10d2a1abc3598419239a35544268061105602ec86c8259260214144d78ee711a100f600187cf007a41ec46a403d8042011c01e80030f9e168c10081fd0096529434a8d550085012e01080dd01e608e420c404780064c043e7403d804200ec46a8095007a151c0be81d111a2425c4d7403d8076235400187cf0e661c5c2cf803d06c6428c0bd8695007e010eaa38418807f0084102884d105602542f48eeb01ba0ebc3a68526807b00ec00187cf2602080201dc00320f61f3a019c0c900d900c607f8121044e01ea017c5470d5600f2001c0210ebe000c398803111aa160c01788ad017e07ec772402f805e23440b780030062235400a841900660d242a3859d003650341bb85690aea15ec549852704d6052c3ac40338042000c01888d5002a10642c1802f11a254944298881006622b48ec835f020207a401f824b237100ce0108003006223542c193752a4900c601080030ebe00bc468803103da02fc0fd85ad0076072c28381670b16011c3a080dd006610642a2859b00361cc42cb87651142010c250834906ce50341fe8577080e10240e493090bda08d44d74043838a074201dc003006200bc46885ad0fa222a49ad81d08067057c87b40318b16011c01788d100061cc43af81d10062070c055403180420744018883910362224004802f11a215142c585bb01761c3c11e84a101ae14dc17a871f03661bfca9189ae8063008400187311dfa06c49ad807708310056010858307fe038a001c01b0006010c0ae81d10066005406d8003008605740e88033002a163c00480610176548c0819549048615bc0ac84d10242011c91a8031023500ce01980d0802b1d7c001804303a226bc387801b009e15140108585020600240b982410076095c00a804b2246020c38284e30355013e010800900c202ec4d780451a260e2c0554043805e2342001c02f11a2013c01080090242074451f808d0a8a166c0b982410076095c02c805f00862194001918d2062348a021c10300120054090801b04d6010a027c02111aa0814428884b005e23443af824103a21c3c299825727ea043a023c02f11a2151451f81d102aa16ec08a8331083100f604380bb07ed00be010802f02fe))) (q (ReplayFast.packedGroup 5 0x4cba001c1d1000a0054005801900d2000c00b800d1301005e000801300160014013878328f237dc37f86670e4203bc44486951d5e03ac02a88c0802b010c02e8000800700040a08009006a001402180090016260447d81210006037409180f501da09f44ed821900d60cdc0114003800a00040048043001600640e8802700d200ac4c0806101760cc44ed80150242005c06e8125025201ac13e8337000608b40274017801200d400ac0050002010c00581d1004e01a4015898100320184198800d93b6007c03580dd0019004e2c580018002001600780ae8003003c00882010002011412080648003010c00880090002001404080bb040207443998015002650c412340138026002c01e884d10563abc399836127b61abc35989b90d2a096401d897913a601c4089800c802b0044004800b0002001404080bb03a21ccc47781a327b61abc359824704b200ec4ee40058016004400081d10e66428c1b18695002a50c4486820b01e2254c14889d50ad23214016803b1bc6277479d92030cce00140be83b101a9005600580110e66428c34a817b06c60744013803d10a2214c4258881002a073c06986670dfe3cec48540158022002439990a30baa05ec1b187170b3e025c48680f10d6600542ba81bd0322063401981ae802b00440048097121a03c411b81bd043206ba000c46b000208ea008c17f0017004400b806312b600a4005894b0086006c0098957015e00544b081d1239a214442583650b4205ec72e87170d2a00fc02f817d132e3dc44ac401b83a2004400b895b0016252c00d89611cba1a5402d954712ad006e008801712b604744268efd0016252c01780ae802f0044005894b0086162c00b81f102aa25840e880250032006a008c00b0086004451f801707ba010c0088a3f0b1650dc19881d102aa15144c0811512ed0046007801112f6230401081d101b6011c4bc4021801e00444bd82290086004c4bb802903a24734427882700422604004802d0052040c0908031044e077402c8149006e03b410c8156806f0024113804c8043002401491cd109a00dc0d6401180860042009c1d50001002e009800b004201044ea823b03a24c044f481d9008a014c036887b04ae0122020c1d1260201ba010c04112b2004c005895712b600f4426805312c21ccc0e893db0d2a265c382802080830024009800b12ae256c01e884d00a6258411d81c70402018405d8247116e163c0be82f71e2d002e0098001008607540d181d100d20114037806d13d2002c02040138086004c2a2805d0095004e009804300a20cc40258a3f01264aaa025c0130032005c02540518032005c021858b0002) (q (ReplayFast.packedGroup 2 0x2c0e880150006001c00c88c1012e0074007803b020604844bc823503c607840a9812301da087c09f401983a200e40054001802a0004003869c802f00543348000802b000c00080430189003600180130002010c0aa40078006150c0004003802a0014005800303a201a438783e51112212c0b88977000e) (ReplayFast.packedGroup 1 0x5c00181d10016000401d89e28003004c008800700020024021800d001e040c09082410342046c09181e280070024021800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34692 : (runProg 6 (evenMask 217) (s34692,get4 s34692 0) p34692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h26 h30 h64 h78 h84 h87 h88 h90 h91 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3612,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z826 u78 78),Z5484,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u109 Z1918 109),Z7014,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2549 113),Z7742,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3829,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1144 u88 88),(R Z6236 u16 16),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2060,(R Z7228 u88 88),Z2060,Z2060⟩,Z2772⟩,⟨⟨(R u87 Z346 87),Z4338,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1445 91),(R Z6688 u64 64),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2221 43),(R Z7370 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u26 Z2950 26)⟩,⟨⟨Z573,(R (R Z5072 u14 14) u78 78),Z573,Z573⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6873 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2330 45),(R Z7572 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z934 u90 90),Z5769,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1975,(R Z7035 u64 64),Z1975,Z1975⟩,⟨(R u49 Z2588 49),(R Z7822 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1221,(R Z6284 u16 16),Z1221,Z1221⟩,⟨Z2080,Z7280,Z2080,Z2080⟩,(R u87 Z2817 87)⟩,⟨⟨Z380,(R (R Z4761 u14 14) u78 78),Z380,Z380⟩,⟨(R Z1513 u94 94),Z6742,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2238 107),(R Z7389 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z606,(R (R Z5143 u14 14) u78 78),Z606,Z606⟩,⟨Z1775,(R Z6917 u16 16),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7626 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1065 u23 23),(R Z5966 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1995,(R Z7112 u88 88),Z1995,Z1995⟩,⟨(R u84 Z2664 84),(R Z7848 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4122 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1311 26),(R (R Z6400 u64 64) u83 83),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2096,(R (R Z7306 u16 16) u64 64),Z2096,Z2096⟩,Z2844⟩,⟨⟨(R u65 Z434 65),Z4878,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z6777 u16 16),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u107 Z2272 107),(R Z7429 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z663 109),(R (R Z5161 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1833,Z6940,Z1833,Z1833⟩,⟨Z2486,(R Z7661 u88 88),Z2486,Z2486⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 Z1103 30),Z6086,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2043,(R (R Z7176 u16 16) u88 88),Z2043,Z2043⟩,(R u113 Z2725 113)⟩,⟨⟨Z315,(R (R Z4160 u14 14) u78 78),Z315,Z315⟩,⟨(R u91 Z1390 91),(R Z6469 u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2177,(R (R Z7336 u16 16) u88 88),Z2177,Z2177⟩,Z2872⟩,⟨⟨(R Z509 u90 90),(R (R Z4920 u14 14) u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6823 u88 88),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2313 109),Z7475,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3226⟩,⟨⟨Z773,(R (R (R Z5180 u14 14) u78 78) u124 124),Z773,Z773⟩,⟨Z1869,Z6969,Z1869,Z1869⟩,⟨(R u113 Z2515 113),(R Z7683 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5712,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1931 109),Z7020,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2553 113),Z7748,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3858,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1188 87),(R (R Z6246 u16 16) u88 88),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2064,(R Z7235 u88 88),Z2064,Z2064⟩,Z2776⟩,⟨⟨Z356,Z4592,Z356,Z356⟩,⟨(R u30 Z1467 30),Z6714,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2225 43),(R (R Z7376 u16 16) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z588 u16 16),(R (R Z5094 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1731,(R Z6882 u64 64),Z1731,Z1731⟩,⟨(R u109 Z2357 109),(R (R Z7577 u64 64) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R (R Z960 u20 20) u27 27),Z5791,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1982,(R Z7053 u16 16),Z1982,Z1982⟩,⟨(R u113 Z2612 113),Z7833,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1226 u20 20) u23 23),Z6298,(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2084,Z7287,Z2084,Z2084⟩,Z2821⟩,⟨⟨Z386,(R (R (R Z4765 u14 14) u78 78) u124 124),Z386,Z386⟩,⟨(R Z1517 u94 94),(R Z6764 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z7394 u16 16) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3078 u64 64)⟩,⟨⟨Z612,(R (R Z5148 u14 14) u78 78),Z612,Z612⟩,⟨Z1780,(R Z6922 u16 16),Z1780,Z1780⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7637 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1072 87),(R Z5982 u88 88),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2017,(R (R Z7117 u64 64) u88 88),Z2017,Z2017⟩,(R Z2675 u124 124)⟩,⟨⟨Z285,(R (R Z4145 u14 14) u78 78),Z285,Z285⟩,⟨(R u26 Z1315 26),Z6410,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2100,(R (R Z7314 u16 16) u83 83),Z2100,Z2100⟩,Z2852⟩,⟨⟨(R u65 Z449 65),Z4894,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1602,Z6786,Z1602,Z1602⟩,⟨(R Z2294 u124 124),(R (R Z7433 u64 64) u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z746 u16 16),(R (R Z5166 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1847,Z6944,Z1847,Z1847⟩,⟨(R u49 Z2499 49),(R Z7671 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3462⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3800,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u30 Z1109 30),Z6145,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2048,(R Z7183 u16 16),Z2048,Z2048⟩,Z2750⟩,⟨⟨Z330,(R (R Z4166 u14 14) u78 78),Z330,Z330⟩,⟨(R u91 (R Z1407 u83 83) 91),(R Z6476 u88 88),(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨Z2197,(R (R Z7340 u16 16) u88 88),Z2197,Z2197⟩,Z2880⟩,⟨⟨(R u43 Z519 43),Z5023,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1626 30),(R (R Z6828 u64 64) u88 88),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2317 109),(R Z7487 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z808,(R (R Z5186 u14 14) u78 78),Z808,Z808⟩,⟨Z1876,(R Z6975 u88 88),Z1876,Z1876⟩,⟨(R u113 Z2519 113),Z7691,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5746,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1962,Z7024,Z1962,Z1962⟩,⟨(R u113 Z2557 113),Z7759,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3862,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u88 88),(R Z6266 u16 16),(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R u87 (R Z1195 u83 83) 87) u88 88)⟩,⟨Z2068,Z7242,Z2068,Z2068⟩,(R u126 Z2780 126)⟩,⟨⟨Z363,Z4720,Z363,Z363⟩,⟨(R u30 Z1471 30),(R Z6719 u88 88),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2229 107),(R Z7380 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z592,(R (R Z5098 u14 14) u78 78),Z592,Z592⟩,⟨Z1754,Z6891,Z1754,Z1754⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7611 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1035 84),Z5806,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1986,Z7069,Z1986,Z1986⟩,⟨Z2636,Z7837,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z237 65),Z4032,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u91 Z1292 91),Z6306,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2088,(R (R Z7295 u16 16) u88 88),Z2088,Z2088⟩,(R u87 Z2829 87)⟩,⟨⟨Z394,Z4806,Z394,Z394⟩,⟨(R u30 (R u26 Z1524 26) 30),(R Z6768 u16 16),(R u30 (R u26 Z1524 26) 30),(R u30 (R u26 Z1524 26) 30)⟩,⟨(R u43 Z2247 43),(R Z7411 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z616,(R (R Z5152 u14 14) u78 78),Z616,Z616⟩,⟨(R u43 Z1789 43),(R Z6928 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2478,(R (R Z7642 u64 64) u88 88),Z2478,Z2478⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1083 87),(R Z6038 u16 16),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2022,Z7158,Z2022,Z2022⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z294 u78 78),(R (R Z4149 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 (R u26 Z1320 26) 30),Z6430,(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7321 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2861 u64 64)⟩,⟨⟨Z463,(R (R Z4911 u14 14) u78 78),Z463,Z463⟩,⟨(R u87 Z1606 87),(R Z6792 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2301 45),(R Z7443 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u126 Z3201 126)⟩,⟨⟨Z750,(R (R Z5171 u14 14) u78 78),Z750,Z750⟩,⟨Z1856,(R (R Z6958 u64 64) u83 83),Z1856,Z1856⟩,⟨(R u113 Z2507 113),(R Z7675 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3816,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1113 30),Z6174,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2052,Z7191,Z2052,Z2052⟩,(R Z2759 u62 62)⟩,⟨⟨(R u87 Z334 87),(R (R Z4172 u14 14) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 (R Z1411 u83 83) 91),(R (R Z6490 u64 64) u88 88),(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨Z2204,(R Z7345 u16 16),Z2204,Z2204⟩,(R Z2891 u88 88)⟩,⟨⟨(R u107 Z547 107),(R (R Z5063 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1658,Z6842,Z1658,Z1658⟩,⟨(R u109 Z2322 109),(R (R Z7508 u83 83) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3242⟩,⟨⟨Z812,Z5268,Z812,Z812⟩,⟨Z1884,(R Z6979 u88 88),Z1884,Z1884⟩,⟨(R u49 Z2524 49),(R Z7711 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z921 84),Z5761,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1969,(R Z7030 u64 64),Z1969,Z1969⟩,⟨(R u49 Z2576 49),(R Z7765 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3868,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u88 88),(R Z6274 u16 16),(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R u87 (R Z1199 u83 83) 87) u88 88)⟩,⟨Z2076,Z7252,Z2076,Z2076⟩,(R Z2809 u23 23)⟩,⟨⟨Z372,(R (R Z4757 u14 14) u78 78),Z372,Z372⟩,⟨Z1506,Z6727,Z1506,Z1506⟩,⟨(R u107 Z2234 107),(R Z7385 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z602,(R (R Z5139 u14 14) u78 78),Z602,Z602⟩,⟨Z1769,(R Z6905 u88 88),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7618,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u88 88),Z5819,(R (R u84 (R Z1040 u83 83) 84) u88 88),(R (R u84 (R Z1040 u83 83) 84) u88 88)⟩,⟨Z1990,(R (R Z7094 u64 64) u83 83),Z1990,Z1990⟩,⟨(R Z2653 u20 20),(R Z7841 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4052 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1305 u90 90),Z6336,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2092,(R Z7301 u16 16),Z2092,Z2092⟩,Z2834⟩,⟨⟨(R Z403 u88 88),Z4869,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1575,(R Z6773 u16 16),Z1575,Z1575⟩,⟨(R u43 Z2251 43),(R Z7422 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u45 Z634 45),(R (R Z5157 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1819 107),Z6933,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2482,(R Z7648 u88 88),Z2482,Z2482⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1097 30),Z6050,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2034,(R Z7169 u64 64),Z2034,Z2034⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z4153 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 (R u26 Z1326 26) 30),(R Z6446 u64 64),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨Z2155,(R (R Z7331 u16 16) u64 64),Z2155,Z2155⟩,Z2867⟩,⟨⟨Z500,(R (R Z4915 u14 14) u78 78),Z500,Z500⟩,⟨(R u87 Z1612 87),Z6811,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2309 45),Z7468,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨Z755,(R (R (R Z5175 u14 14) u78 78) u124 124),Z755,Z755⟩,⟨Z1863,Z6964,Z1863,Z1863⟩,⟨(R u113 Z2511 113),(R Z7679 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3825,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1131,Z6214,Z1131,Z1131⟩,⟨Z2056,(R Z7201 u64 64),Z2056,Z2056⟩,(R u126 Z2768 126)⟩,⟨⟨Z341,(R (R (R Z4180 u14 14) u78 78) u124 124),Z341,Z341⟩,⟨(R u26 Z1426 26),(R Z6672 u64 64),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2213 43),(R Z7354 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z556 107),(R (R Z5067 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1673 u88 88) u94 94),Z6869,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z7560 u64 64) u83 83),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3260⟩,⟨⟨Z822,Z5272,Z822,Z822⟩,⟨Z1888,Z6994,Z1888,Z1888⟩,⟨(R u49 Z2529 49),(R Z7726 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z827 u78 78),Z5489,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1924 109),Z7016,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2550 113),Z7744,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z176,Z3830,Z176,Z176⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z6240 u16 16) u83 83),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2061,(R Z7232 u88 88),Z2061,Z2061⟩,Z2773⟩,⟨⟨Z348,Z4352,Z348,Z348⟩,⟨(R u91 (R u84 Z1447 84) 91),Z6690,(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u43 Z2222 43),(R Z7371 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u26 Z2961 26)⟩,⟨⟨Z579,(R (R Z5091 u14 14) u78 78),Z579,Z579⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6874,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2331 45),(R Z7573 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z5770,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1976,(R Z7036 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2602 113),Z7825,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z6286 u16 16),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2081,Z7283,Z2081,Z2081⟩,Z2818⟩,⟨⟨Z381,(R (R Z4762 u14 14) u78 78),Z381,Z381⟩,⟨(R Z1514 u94 94),(R Z6747 u64 64),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2239 107),(R Z7390 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z607,(R (R Z5144 u14 14) u78 78),Z607,Z607⟩,⟨Z1776,(R (R Z6918 u16 16) u83 83),Z1776,Z1776⟩,⟨Z2435,Z7628,Z2435,Z2435⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1068 u23 23),(R Z5968 u16 16),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1996,(R Z7113 u88 88),Z1996,Z1996⟩,⟨(R u84 Z2667 84),(R Z7850 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z276,(R (R Z4124 u14 14) u78 78),Z276,Z276⟩,⟨(R u30 (R u26 Z1312 26) 30),(R Z6402 u88 88),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨Z2097,(R (R (R Z7308 u16 16) u83 83) u88 88),Z2097,Z2097⟩,Z2846⟩,⟨⟨(R u65 Z437 65),Z4879,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1599 91),(R (R Z6778 u16 16) u64 64),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u107 Z2273 107),(R Z7430 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5162 u14 14) u78 78) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1837,Z6941,Z1837,Z1837⟩,⟨(R u49 Z2490 49),(R Z7667 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1104 30),(R Z6100 u64 64),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2044,(R Z7177 u16 16),Z2044,Z2044⟩,(R u113 Z2726 113)⟩,⟨⟨Z318,(R (R Z4162 u14 14) u78 78),Z318,Z318⟩,⟨(R u91 Z1392 91),(R Z6470 u88 88),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2178,(R (R Z7337 u16 16) u88 88),Z2178,Z2178⟩,Z2874⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4960,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u91 Z1617 91),(R Z6824 u88 88),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2314 109),(R Z7478 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z774,(R (R Z5182 u14 14) u78 78),Z774,Z774⟩,⟨Z1870,(R Z6970 u64 64),Z1870,Z1870⟩,⟨(R u113 Z2516 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5719,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1939,(R Z7021 u64 64),Z1939,Z1939⟩,⟨(R u113 Z2554 113),Z7754,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z180,Z3859,Z180,Z180⟩,⟨(R u87 Z1189 87),(R (R Z6248 u16 16) u88 88),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2065,(R Z7236 u88 88),Z2065,Z2065⟩,(R u126 Z2777 126)⟩,⟨⟨Z357,Z4692,Z357,Z357⟩,⟨(R u30 Z1468 30),(R Z6715 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2226 107),(R Z7377 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z589,(R (R Z5095 u14 14) u78 78),Z589,Z589⟩,⟨Z1742,(R Z6885 u16 16),Z1742,Z1742⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7587 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1029 84),Z5792,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1983,(R (R Z7056 u16 16) u88 88),Z1983,Z1983⟩,⟨(R u113 Z2613 113),Z7834,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z3978 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1227 u20 20),Z6300,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2085,(R Z7292 u64 64),Z2085,Z2085⟩,(R u87 Z2822 87)⟩,⟨⟨Z388,(R (R Z4767 u14 14) u78 78),Z388,Z388⟩,⟨Z1518,(R (R Z6765 u16 16) u83 83),Z1518,Z1518⟩,⟨(R u43 Z2244 43),(R (R Z7396 u16 16) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3105⟩,⟨⟨Z613,(R (R Z5149 u14 14) u78 78),Z613,Z613⟩,⟨Z1781,(R Z6924 u16 16),Z1781,Z1781⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7638 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z6006,Z1076,Z1076⟩,⟨Z2018,Z7126,Z2018,Z2018⟩,(R u49 Z2682 49)⟩,⟨⟨Z286,(R (R Z4146 u14 14) u78 78),Z286,Z286⟩,⟨(R u26 Z1317 26),Z6418,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2101,(R (R Z7316 u16 16) u83 83),Z2101,Z2101⟩,Z2853⟩,⟨⟨Z455,(R (R Z4904 u14 14) u78 78),Z455,Z455⟩,⟨(R u91 (R u87 Z1603 87) 91),Z6787,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2297 45),Z7434,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z747 u16 16),(R (R Z5167 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1849,(R Z6945 u64 64),Z1849,Z1849⟩,⟨(R u49 Z2500 49),(R (R Z7672 u64 64) u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3463⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨(R u30 Z1110 30),(R Z6168 u64 64),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2049,(R Z7186 u16 16),Z2049,Z2049⟩,(R Z2756 u62 62)⟩,⟨⟨Z331,(R (R Z4167 u14 14) u78 78),Z331,Z331⟩,⟨(R u91 (R Z1408 u83 83) 91),(R Z6478 u88 88),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨Z2201,(R (R Z7341 u16 16) u88 88),Z2201,Z2201⟩,Z2883⟩,⟨⟨(R u43 Z521 43),Z5024,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1627 30),Z6829,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2319 109),(R Z7488 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3237⟩,⟨⟨Z809,(R (R (R Z5187 u14 14) u78 78) u124 124),Z809,Z809⟩,⟨Z1877,(R Z6976 u88 88),Z1877,Z1877⟩,⟨(R u113 Z2520 113),Z7692,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5753,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1964,Z7025,Z1964,Z1964⟩,⟨(R u113 Z2558 113),Z7760,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3863,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u88 88),(R Z6269 u16 16),(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R u87 (R Z1196 u83 83) 87) u88 88)⟩,⟨Z2069,Z7246,Z2069,Z2069⟩,Z2783⟩,⟨⟨Z365,(R (R Z4733 u14 14) u78 78),Z365,Z365⟩,⟨Z1503,Z6721,Z1503,Z1503⟩,⟨(R u107 Z2230 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z593,(R (R (R Z5099 u14 14) u78 78) u124 124),Z593,Z593⟩,⟨Z1755,Z6895,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7612,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 (R Z1036 u83 83) 84) u88 88),Z5807,(R (R u84 (R Z1036 u83 83) 84) u88 88),(R (R u84 (R Z1036 u83 83) 84) u88 88)⟩,⟨Z1987,Z7076,Z1987,Z1987⟩,⟨Z2645,Z7838,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u91 Z1293 91),Z6328,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2089,(R Z7296 u16 16),Z2089,Z2089⟩,(R u87 Z2831 87)⟩,⟨⟨Z397,Z4808,Z397,Z397⟩,⟨(R u30 (R u26 Z1530 26) 30),(R Z6769 u16 16),(R u30 (R u26 Z1530 26) 30),(R u30 (R u26 Z1530 26) 30)⟩,⟨(R u43 Z2248 43),Z7413,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z617,(R (R Z5153 u14 14) u78 78),Z617,Z617⟩,⟨(R u43 Z1801 43),(R Z6929 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2479,(R Z7644 u88 88),Z2479,Z2479⟩,Z3375⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨Z1093,(R Z6040 u16 16),Z1093,Z1093⟩,⟨Z2023,Z7161,Z2023,Z2023⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z4150 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1323 26),Z6434,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7324 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u26 Z473 26),(R (R Z4912 u14 14) u78 78),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z6800 u83 83),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2306 45),Z7449,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 Z3205 126)⟩,⟨⟨Z751,(R (R Z5172 u14 14) u78 78),Z751,Z751⟩,⟨Z1858,(R Z6959 u88 88),Z1858,Z1858⟩,⟨(R u113 Z2508 113),(R Z7676 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3817,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 Z1115 30),Z6182,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2053,Z7192,Z2053,Z2053⟩,(R Z2760 u62 62)⟩,⟨⟨Z335,(R (R Z4174 u14 14) u78 78),Z335,Z335⟩,⟨(R u91 (R Z1412 u83 83) 91),(R (R Z6492 u64 64) u88 88),(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨Z2206,(R Z7347 u16 16),Z2206,Z2206⟩,(R Z2892 u88 88)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z5064 u14 14) u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1661,Z6857,Z1661,Z1661⟩,⟨(R u109 Z2323 109),(R (R (R Z7511 u64 64) u83 83) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3244⟩,⟨⟨Z813,Z5269,Z813,Z813⟩,⟨Z1885,(R Z6980 u88 88),Z1885,Z1885⟩,⟨(R u49 Z2525 49),(R Z7722 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z922 84),Z5763,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1970,Z7031,Z1970,Z1970⟩,⟨(R u49 Z2577 49),(R Z7802 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z189,Z3875,Z189,Z189⟩,⟨Z1215,(R Z6276 u16 16),Z1215,Z1215⟩,⟨Z2077,Z7255,Z2077,Z2077⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z375 u16 16),(R (R Z4758 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1507,(R Z6730 u64 64),Z1507,Z1507⟩,⟨(R u107 Z2235 107),(R Z7386 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3061⟩,⟨⟨Z603,(R (R Z5140 u14 14) u78 78),Z603,Z603⟩,⟨Z1770,Z6906,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7619,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5828,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1991,(R Z7095 u88 88),Z1991,Z1991⟩,⟨(R Z2654 u20 20),Z7843,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z270,Z4088,Z270,Z270⟩,⟨(R u30 (R u26 Z1308 26) 30),(R Z6346 u64 64),(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,⟨Z2093,(R Z7302 u16 16),Z2093,Z2093⟩,Z2840⟩,⟨⟨(R Z404 u88 88),Z4871,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1576,(R Z6774 u16 16),Z1576,Z1576⟩,⟨(R u43 Z2252 43),(R Z7424 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z5158 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1827 107),(R Z6934 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2483,(R Z7649 u88 88),Z2483,Z2483⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1098,Z6052,Z1098,Z1098⟩,⟨Z2035,(R Z7171 u64 64),Z2035,Z2035⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z299 u78 78),(R (R Z4154 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1327 26),(R Z6448 u64 64),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2173,(R (R Z7332 u16 16) u88 88),Z2173,Z2173⟩,Z2868⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4916 u14 14) u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u87 Z1613 87),Z6812,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2310 45),Z7469,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z758,(R (R Z5177 u14 14) u78 78),Z758,Z758⟩,⟨Z1864,Z6966,Z1864,Z1864⟩,⟨(R u113 Z2512 113),(R Z7680 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩⟩,⟨⟨⟨Z172,Z3826,Z172,Z172⟩,⟨Z1140,Z6226,Z1140,Z1140⟩,⟨Z2057,(R (R Z7214 u64 64) u83 83),Z2057,Z2057⟩,(R u126 Z2769 126)⟩,⟨⟨(R u87 Z342 87),(R (R Z4186 u14 14) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1429 26),Z6674,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2214 43),(R Z7356 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z5068 u14 14) u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R Z1675 u88 88) u94 94),Z6870,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 Z2327 109),(R Z7568 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3261⟩,⟨⟨Z823,Z5273,Z823,Z823⟩,⟨Z1889,Z6995,Z1889,Z1889⟩,⟨(R u49 Z2530 49),Z7727,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z828,Z5494,Z828,Z828⟩,⟨(R u109 Z1925 109),Z7017,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2551 113),Z7746,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3831,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1146 u94 94),(R Z6242 u16 16),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2062,(R Z7233 u88 88),Z2062,Z2062⟩,(R u126 Z2774 126)⟩,⟨⟨Z353,Z4576,Z353,Z353⟩,⟨(R u84 Z1456 84),(R Z6708 u64 64),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2223 43),(R Z7372 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u26 Z2962 26)⟩,⟨⟨(R Z586 u16 16),(R (R Z5092 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6875,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2334 45),(R Z7574 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z5782,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1979,(R Z7037 u16 16),Z1979,Z1979⟩,⟨(R u113 Z2603 113),(R Z7826 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1223 u20 20) u23 23),(R (R Z6289 u16 16) u64 64),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z2082,Z7284,Z2082,Z2082⟩,Z2819⟩,⟨⟨Z383,(R (R Z4763 u14 14) u78 78),Z383,Z383⟩,⟨(R Z1515 u94 94),Z6758,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2240 107),(R (R Z7391 u16 16) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3076⟩,⟨⟨Z608,(R (R (R Z5145 u14 14) u78 78) u124 124),Z608,Z608⟩,⟨Z1778,(R Z6919 u16 16),Z1778,Z1778⟩,⟨(R Z2456 u64 64),(R Z7629 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1070 87),Z5978,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2006,(R Z7114 u88 88),Z2006,Z2006⟩,(R u84 Z2670 84)⟩,⟨⟨Z277,(R (R Z4130 u14 14) u78 78),Z277,Z277⟩,⟨(R u30 (R u26 Z1313 26) 30),(R Z6404 u88 88),(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨Z2098,(R (R Z7312 u16 16) u83 83),Z2098,Z2098⟩,Z2847⟩,⟨⟨(R u65 Z440 65),Z4884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1600 87),Z6780,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2275 107),(R Z7431 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 Z3185 126)⟩,⟨⟨(R Z665 u78 78),(R (R Z5164 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1840,Z6942,Z1840,Z1840⟩,⟨(R u49 Z2491 49),(R Z7668 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z1106 30),(R Z6106 u16 16),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2046,(R Z7178 u16 16),Z2046,Z2046⟩,Z2731⟩,⟨⟨Z328,(R (R Z4164 u14 14) u78 78),Z328,Z328⟩,⟨(R u91 Z1393 91),(R Z6472 u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2179,(R (R Z7338 u16 16) u88 88),Z2179,Z2179⟩,Z2877⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4961,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u87 Z1618 87),(R Z6825 u88 88),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2315 109),Z7479,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z775,(R (R Z5183 u14 14) u78 78),Z775,Z775⟩,⟨Z1874,(R Z6972 u88 88),Z1874,Z1874⟩,⟨(R u113 Z2517 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5720,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,Z7022,Z1943,Z1943⟩,⟨(R u113 Z2555 113),Z7755,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3860,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1190 87),(R Z6252 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2066,(R (R Z7237 u64 64) u88 88),Z2066,Z2066⟩,(R u126 Z2778 126)⟩,⟨⟨Z359,Z4696,Z359,Z359⟩,⟨(R u30 Z1469 30),Z6716,(R u30 Z1469 30),(R u30 Z1469 30)⟩,⟨(R u107 Z2227 107),(R Z7378 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2999⟩,⟨⟨(R Z590 u16 16),(R (R Z5096 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1743,Z6888,Z1743,Z1743⟩,⟨(R u109 Z2360 109),Z7593,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1030 84),Z5797,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1984,(R Z7062 u16 16),Z1984,Z1984⟩,⟨(R Z2626 u83 83),Z7835,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3980 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1261 26),(R Z6302 u88 88),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2086,(R (R Z7293 u16 16) u83 83),Z2086,Z2086⟩,(R u87 Z2823 87)⟩,⟨⟨Z390,Z4804,Z390,Z390⟩,⟨(R u30 (R u26 Z1520 26) 30),(R Z6766 u16 16),(R u30 (R u26 Z1520 26) 30),(R u30 (R u26 Z1520 26) 30)⟩,⟨(R u43 Z2245 43),(R Z7405 u83 83),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u45 Z3117 45)⟩,⟨⟨Z614,(R (R Z5150 u14 14) u78 78),Z614,Z614⟩,⟨Z1782,(R Z6926 u16 16),Z1782,Z1782⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7639 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z6008,Z1077,Z1077⟩,⟨Z2020,Z7131,Z2020,Z2020⟩,(R u49 Z2688 49)⟩,⟨⟨Z289,(R (R Z4147 u14 14) u78 78),Z289,Z289⟩,⟨(R u30 (R u26 Z1318 26) 30),Z6422,(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,⟨Z2102,(R (R (R Z7319 u16 16) u64 64) u83 83),Z2102,Z2102⟩,Z2856⟩,⟨⟨Z459,(R (R Z4906 u14 14) u78 78),Z459,Z459⟩,⟨(R u91 Z1604 91),Z6788,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2299 45),Z7438,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u126 Z3196 126)⟩,⟨⟨(R Z748 u16 16),(R (R Z5168 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1850,(R (R Z6947 u83 83) u88 88),Z1850,Z1850⟩,⟨(R u49 Z2505 49),(R Z7673 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩⟩,⟨⟨⟨Z156,Z3811,Z156,Z156⟩,⟨Z1111,(R Z6170 u16 16),Z1111,Z1111⟩,⟨Z2050,(R (R Z7187 u16 16) u64 64),Z2050,Z2050⟩,Z2757⟩,⟨⟨(R u87 Z332 87),(R (R Z4168 u14 14) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 Z1409 91),(R Z6480 u88 88),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2202,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2202,Z2202⟩,(R Z2888 u88 88)⟩,⟨⟨(R u107 Z542 107),(R (R Z5058 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1636 30),Z6833,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2320 109),(R (R Z7506 u83 83) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3238⟩,⟨⟨Z810,(R (R Z5189 u14 14) u78 78),Z810,Z810⟩,⟨Z1879,(R Z6977 u88 88),Z1879,Z1879⟩,⟨(R u113 Z2521 113),Z7695,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z5754,Z883,Z883⟩,⟨Z1965,(R Z7026 u64 64),Z1965,Z1965⟩,⟨Z2574,(R Z7762 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z185,Z3864,Z185,Z185⟩,⟨(R (R u87 (R Z1197 u83 83) 87) u88 88),(R Z6270 u16 16),(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R u87 (R Z1197 u83 83) 87) u88 88)⟩,⟨Z2074,(R Z7247 u64 64),Z2074,Z2074⟩,Z2787⟩,⟨⟨Z366,(R (R Z4751 u14 14) u78 78),Z366,Z366⟩,⟨Z1504,Z6725,Z1504,Z1504⟩,⟨(R u107 Z2232 107),(R Z7383 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z594,(R (R Z5101 u14 14) u78 78),Z594,Z594⟩,⟨Z1756,(R Z6900 u64 64),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7614,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 (R Z1037 u83 83) 84) u88 88),Z5810,(R (R u84 (R Z1037 u83 83) 84) u88 88),(R (R u84 (R Z1037 u83 83) 84) u88 88)⟩,⟨Z1988,Z7078,Z1988,Z1988⟩,⟨(R Z2651 u20 20),(R Z7839 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z247,Z4048,Z247,Z247⟩,⟨(R u91 Z1296 91),Z6330,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2090,(R Z7299 u16 16),Z2090,Z2090⟩,(R u87 Z2832 87)⟩,⟨⟨(R Z400 u88 88),Z4863,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u30 (R Z1543 u14 14) 30) u62 62),(R Z6771 u16 16),(R (R u30 (R Z1543 u14 14) 30) u62 62),(R (R u30 (R Z1543 u14 14) 30) u62 62)⟩,⟨(R u43 Z2249 43),Z7417,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z618,(R (R (R Z5154 u14 14) u78 78) u124 124),Z618,Z618⟩,⟨(R u107 Z1815 107),(R Z6930 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2480,(R Z7646 u88 88),Z2480,Z2480⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z1095,Z6042,Z1095,Z1095⟩,⟨Z2026,(R Z7162 u64 64),Z2026,Z2026⟩,(R u113 Z2712 113)⟩,⟨⟨Z296,(R (R Z4151 u14 14) u78 78),Z296,Z296⟩,⟨(R u30 (R u26 Z1324 26) 30),Z6438,(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7326 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u26 Z475 26),(R (R Z4913 u14 14) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u91 Z1610 91),(R (R Z6805 u64 64) u83 83),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2307 45),Z7451,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨Z752,(R (R Z5173 u14 14) u78 78),Z752,Z752⟩,⟨Z1859,Z6961,Z1859,Z1859⟩,⟨(R u113 Z2509 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3818,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1127,Z6190,Z1127,Z1127⟩,⟨Z2054,Z7196,Z2054,Z2054⟩,(R u126 Z2762 126)⟩,⟨⟨(R u87 Z336 87),(R (R Z4176 u14 14) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1413,Z6562,Z1413,Z1413⟩,⟨(R u43 Z2211 43),(R Z7351 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z551 107),(R (R Z5065 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1670,Z6863,Z1670,Z1670⟩,⟨(R u109 Z2324 109),(R (R Z7530 u64 64) u83 83),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3246⟩,⟨⟨Z820,Z5270,Z820,Z820⟩,⟨Z1886,(R (R Z6981 u64 64) u88 88),Z1886,Z1886⟩,⟨(R u49 Z2526 49),Z7723,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3653,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z925 84),Z5764,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1972,Z7032,Z1972,Z1972⟩,⟨(R u49 Z2578 49),(R Z7816 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1216,(R Z6278 u16 16),Z1216,Z1216⟩,⟨Z2078,(R Z7256 u64 64),Z2078,Z2078⟩,(R Z2813 u23 23)⟩,⟨⟨(R Z377 u16 16),(R (R Z4759 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1509,(R Z6732 u16 16),Z1509,Z1509⟩,⟨(R u107 Z2236 107),(R (R Z7387 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3067⟩,⟨⟨Z604,(R (R Z5141 u14 14) u78 78),Z604,Z604⟩,⟨Z1771,Z6911,Z1771,Z1771⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7622 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1063 u23 23),Z5843,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1993,Z7103,Z1993,Z1993⟩,⟨Z2660,(R Z7845 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R Z271 u14 14),Z4100,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u26 Z1309 26),(R Z6348 u64 64),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2094,(R Z7303 u16 16),Z2094,Z2094⟩,Z2841⟩,⟨⟨(R Z405 u88 88),Z4872,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1582,(R Z6775 u16 16),Z1582,Z1582⟩,⟨(R u107 Z2269 107),(R Z7427 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z5159 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1828 107),Z6936,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2484,(R Z7650 u88 88),Z2484,Z2484⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1099,(R Z6054 u88 88),Z1099,Z1099⟩,⟨Z2038,(R Z7173 u16 16),Z2038,Z2038⟩,(R u113 Z2719 113)⟩,⟨⟨Z300,(R (R Z4156 u14 14) u78 78),Z300,Z300⟩,⟨(R u91 Z1387 91),(R Z6454 u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2175,(R (R Z7333 u16 16) u88 88),Z2175,Z2175⟩,Z2869⟩,⟨⟨(R Z507 u78 78),(R (R Z4917 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1614,Z6814,Z1614,Z1614⟩,⟨(R u45 Z2311 45),Z7470,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z761,(R (R Z5178 u14 14) u78 78),Z761,Z761⟩,⟨Z1866,Z6967,Z1866,Z1866⟩,⟨(R u113 Z2513 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3827,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z6232 u64 64),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2058,(R Z7215 u88 88),Z2058,Z2058⟩,Z2770⟩,⟨⟨(R u87 Z343 87),(R (R Z4188 u14 14) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1432,Z6677,Z1432,Z1432⟩,⟨(R u43 Z2216 43),(R Z7357 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2942⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5069 u14 14) u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R Z1677 u88 88) u94 94),Z6871,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 Z2328 109),(R Z7570 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3262⟩,⟨⟨(R Z824 u78 78),Z5474,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1890,Z6999,Z1890,Z1890⟩,⟨(R u49 Z2531 49),(R Z7729 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3616,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z829 u78 78),Z5709,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u109 Z1930 109),Z7018,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2552 113),(R Z7747 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z178,Z3854,Z178,Z178⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z6244 u16 16),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2063,(R Z7234 u88 88),Z2063,Z2063⟩,(R u126 Z2775 126)⟩,⟨⟨Z354,Z4588,Z354,Z354⟩,⟨Z1466,Z6713,Z1466,Z1466⟩,⟨(R u43 Z2224 43),(R Z7373 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z587 u16 16),(R (R Z5093 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6877 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2356 109),(R Z7576 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z5789,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1981,Z7051,Z1981,Z1981⟩,⟨(R u113 Z2604 113),(R Z7831 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R Z6292 u16 16) u64 64),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2083,(R Z7286 u64 64),Z2083,Z2083⟩,(R u87 Z2820 87)⟩,⟨⟨Z384,(R (R Z4764 u14 14) u78 78),Z384,Z384⟩,⟨(R Z1516 u94 94),(R Z6763 u64 64),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2241 107),(R Z7392 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3077 u64 64)⟩,⟨⟨Z610,(R (R Z5147 u14 14) u78 78),Z610,Z610⟩,⟨Z1779,(R (R Z6920 u16 16) u88 88),Z1779,Z1779⟩,⟨(R Z2457 u16 16),(R Z7633 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1071 87),(R Z5981 u88 88),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2008,(R Z7115 u88 88),Z2008,Z2008⟩,(R u84 Z2673 84)⟩,⟨⟨Z283,(R (R Z4132 u14 14) u78 78),Z283,Z283⟩,⟨(R u30 (R u26 Z1314 26) 30),Z6406,(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨Z2099,(R (R Z7313 u16 16) u83 83),Z2099,Z2099⟩,Z2850⟩,⟨⟨(R u65 Z446 65),Z4885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1601,(R Z6781 u88 88),Z1601,Z1601⟩,⟨(R u107 Z2277 107),(R Z7432 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u126 Z3186 126)⟩,⟨⟨Z724,(R (R Z5165 u14 14) u78 78),Z724,Z724⟩,⟨Z1841,Z6943,Z1841,Z1841⟩,⟨(R u49 Z2495 49),(R Z7669 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z6118,Z1107,Z1107⟩,⟨Z2047,(R Z7182 u16 16),Z2047,Z2047⟩,Z2734⟩,⟨⟨(R u87 Z329 87),(R (R Z4165 u14 14) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1399 91),(R Z6474 u88 88),(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨Z2195,(R (R Z7339 u16 16) u88 88),Z2195,Z2195⟩,Z2878⟩,⟨⟨Z512,Z5007,Z512,Z512⟩,⟨Z1625,(R Z6826 u88 88),Z1625,Z1625⟩,⟨(R u109 Z2316 109),(R Z7485 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z776,(R (R (R Z5184 u14 14) u78 78) u124 124),Z776,Z776⟩,⟨Z1875,(R Z6974 u88 88),Z1875,Z1875⟩,⟨(R u113 Z2518 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5731,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1955,Z7023,Z1955,Z1955⟩,⟨(R u113 Z2556 113),Z7756,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z182,Z3861,Z182,Z182⟩,⟨(R u87 Z1194 87),(R Z6256 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2067,Z7238,Z2067,Z2067⟩,Z2779⟩,⟨⟨Z360,Z4708,Z360,Z360⟩,⟨(R u30 Z1470 30),Z6718,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2228 107),(R Z7379 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z591 u16 16),(R (R Z5097 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1744,(R Z6889 u88 88),Z1744,Z1744⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7596 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1031 84),Z5798,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1985,(R (R Z7067 u16 16) u64 64),Z1985,Z1985⟩,⟨Z2628,(R Z7836 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z4016,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1280 u27 27),(R Z6304 u88 88),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2087,(R Z7294 u16 16),Z2087,Z2087⟩,(R u87 Z2828 87)⟩,⟨⟨Z392,Z4805,Z392,Z392⟩,⟨(R u30 Z1521 30),(R (R Z6767 u16 16) u88 88),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2246 43),(R (R Z7410 u64 64) u83 83),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3119 45)⟩,⟨⟨Z615,(R (R Z5151 u14 14) u78 78),Z615,Z615⟩,⟨Z1784,(R Z6927 u16 16),Z1784,Z1784⟩,⟨Z2476,(R Z7640 u88 88),Z2476,Z2476⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1082 87),(R Z6028 u64 64),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2021,Z7135,Z2021,Z2021⟩,(R u49 Z2692 49)⟩,⟨⟨Z292,(R (R Z4148 u14 14) u78 78),Z292,Z292⟩,⟨(R u30 (R u26 Z1319 26) 30),Z6426,(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7320 u16 16) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2859⟩,⟨⟨(R u26 Z462 26),(R (R Z4910 u14 14) u78 78),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u91 Z1605 91),Z6789,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2300 45),Z7442,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5169 u14 14) u78 78) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1853,(R Z6955 u83 83),Z1853,Z1853⟩,⟨(R u113 Z2506 113),(R Z7674 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩⟩,⟨⟨⟨Z159,Z3813,Z159,Z159⟩,⟨(R u30 Z1112 30),(R Z6172 u16 16),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2051,(R Z7190 u88 88),Z2051,Z2051⟩,(R Z2758 u62 62)⟩,⟨⟨Z333,(R (R Z4170 u14 14) u78 78),Z333,Z333⟩,⟨(R u91 (R Z1410 u83 83) 91),(R Z6482 u88 88),(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨Z2203,(R Z7343 u16 16),Z2203,Z2203⟩,(R Z2889 u88 88)⟩,⟨⟨(R u107 Z545 107),(R (R Z5062 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6838 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),(R (R Z7507 u83 83) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3239⟩,⟨⟨Z811,(R (R (R Z5191 u14 14) u78 78) u124 124),Z811,Z811⟩,⟨Z1880,(R Z6978 u88 88),Z1880,Z1880⟩,⟨(R u49 Z2523 49),(R Z7696 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z906 u20 20),Z5756,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1967,Z7027,Z1967,Z1967⟩,⟨Z2575,Z7763,Z2575,Z2575⟩⟩,⟨⟨(R u84 Z186 84),Z3866,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6272 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2075,Z7249,Z2075,Z2075⟩,Z2795⟩,⟨⟨Z369,(R (R Z4753 u14 14) u78 78),Z369,Z369⟩,⟨Z1505,Z6726,Z1505,Z1505⟩,⟨(R u107 Z2233 107),(R Z7384 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z597,(R (R Z5138 u14 14) u78 78),Z597,Z597⟩,⟨Z1768,Z6904,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7617 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1038 u83 83) 84) u88 88),Z5818,(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R u84 (R Z1038 u83 83) 84) u88 88)⟩,⟨Z1989,(R Z7090 u83 83),Z1989,Z1989⟩,⟨(R Z2652 u20 20),Z7840,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z263,(R (R Z4050 u14 14) u78 78),Z263,Z263⟩,⟨Z1299,Z6334,Z1299,Z1299⟩,⟨Z2091,(R Z7300 u16 16),Z2091,Z2091⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z402 u88 88),Z4868,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1572,(R Z6772 u16 16),Z1572,Z1572⟩,⟨(R u43 Z2250 43),Z7419,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u45 Z633 45),(R (R Z5156 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1818 107),(R (R Z6931 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2481,(R Z7647 u88 88),Z2481,Z2481⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z6044,Z1096,Z1096⟩,⟨Z2032,(R Z7166 u64 64),Z2032,Z2032⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z297 u78 78),(R (R Z4152 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 (R u26 Z1325 26) 30),Z6442,(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7328 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2866 u64 64)⟩,⟨⟨Z489,(R (R Z4914 u14 14) u78 78),Z489,Z489⟩,⟨(R u91 Z1611 91),(R Z6806 u88 88),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2308 45),(R Z7467 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨Z753,(R (R Z5174 u14 14) u78 78),Z753,Z753⟩,⟨Z1862,Z6963,Z1862,Z1862⟩,⟨(R u113 Z2510 113),(R Z7678 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3823,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1128,Z6194,Z1128,Z1128⟩,⟨Z2055,Z7200,Z2055,Z2055⟩,Z2764⟩,⟨⟨(R u87 Z340 87),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1425 26),(R Z6652 u64 64),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2212 43),(R (R Z7352 u16 16) u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z5066 u14 14) u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z1672 u88 88) u94 94),Z6865,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z7551 u64 64) u83 83),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3258⟩,⟨⟨Z821,Z5271,Z821,Z821⟩,⟨Z1887,Z6990,Z1887,Z1887⟩,⟨(R u49 Z2528 49),Z7724,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z928,Z5767,Z928,Z928⟩,⟨Z1973,(R Z7033 u64 64),Z1973,Z1973⟩,⟨(R u49 Z2579 49),Z7820,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1217,(R Z6280 u16 16),Z1217,Z1217⟩,⟨Z2079,Z7270,Z2079,Z2079⟩,Z2815⟩,⟨⟨(R Z378 u16 16),(R (R Z4760 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1510,(R Z6736 u88 88),Z1510,Z1510⟩,⟨(R u107 Z2237 107),(R Z7388 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z605,(R (R Z5142 u14 14) u78 78),Z605,Z605⟩,⟨Z1772,Z6913,Z1772,Z1772⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7623,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1064 u23 23),Z5903,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1994,(R Z7108 u88 88),Z1994,Z1994⟩,⟨(R u84 Z2661 84),(R Z7847 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4121 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1310 26),(R Z6350 u83 83),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2095,(R Z7305 u16 16),Z2095,Z2095⟩,Z2843⟩,⟨⟨Z406,Z4876,Z406,Z406⟩,⟨Z1588,(R Z6776 u16 16),Z1588,Z1588⟩,⟨(R u107 Z2270 107),(R Z7428 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z660 109),(R (R Z5160 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u107 Z1830 107),Z6939,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2485,(R (R Z7651 u64 64) u88 88),Z2485,Z2485⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1100 30),(R Z6056 u88 88),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2041,(R (R Z7174 u16 16) u83 83),Z2041,Z2041⟩,(R u113 Z2720 113)⟩,⟨⟨Z309,(R (R Z4158 u14 14) u78 78),Z309,Z309⟩,⟨(R u91 Z1389 91),(R Z6466 u88 88),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2176,(R (R Z7335 u16 16) u88 88),Z2176,Z2176⟩,Z2871⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (R Z4918 u14 14) u78 78) u124 124),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6822 u88 88),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2312 45),Z7474,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩,⟨⟨Z772,(R (R Z5179 u14 14) u78 78),Z772,Z772⟩,⟨Z1867,Z6968,Z1867,Z1867⟩,⟨(R u113 Z2514 113),(R Z7682 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3500⟩⟩,⟨⟨⟨Z174,Z3828,Z174,Z174⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z6234 u16 16),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2059,(R Z7227 u88 88),Z2059,Z2059⟩,(R u126 Z2771 126)⟩,⟨⟨(R u87 Z345 87),Z4232,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 (R u84 Z1444 84) 91),Z6678,(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨(R u43 Z2219 43),(R (R Z7361 u16 16) u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z2946⟩,⟨⟨Z565,(R (R (R Z5070 u14 14) u78 78) u124 124),Z565,Z565⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6872,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2329,(R Z7571 u88 88),Z2329,Z2329⟩,Z3263⟩,⟨⟨(R Z825 u78 78),Z5476,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u45 Z1892 45),(R Z7000 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2532 49),(R Z7732 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34692 ok34692)
