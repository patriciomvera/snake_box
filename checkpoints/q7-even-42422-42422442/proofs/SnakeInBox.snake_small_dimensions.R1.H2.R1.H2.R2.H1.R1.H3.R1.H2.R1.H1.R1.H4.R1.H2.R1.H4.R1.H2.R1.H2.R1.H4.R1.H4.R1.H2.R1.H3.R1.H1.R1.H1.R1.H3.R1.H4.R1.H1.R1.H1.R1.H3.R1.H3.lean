import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s23325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264898028930557345808) (lf 57349) (lf 57349)) (node (lf 4094009381) (lf 136355548954736) (lf 4094009381) (lf 4094009381)) (lf 6510288969) (lf 16980599019)) (node (node (lf 7379454317793297612932) (lf 8264916047727113371672) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228325427) (lf 8560117987306438590472) (lf 4228325427) (lf 4228325427)) (lf 1013431976714764496) (lf 3211569)) (node (node (lf 12013723795) (lf 15033171996) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 90169885884436) (lf 1630403) (lf 1630403)) (lf 136905372803241) (lf 3441023)) (node (node (lf 15100747921) (lf 94569274638376) (lf 15100747921) (lf 15100747921)) (node (lf 8781650092016033906830) (lf 8560118003799113007142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057856721) (lf 900827139401121836))) (node (node (node (lf 1597587) (lf 113259361976336) (lf 1597587) (lf 1597587)) (node (lf 846771849111306380) (lf 9372081019704308629600) (lf 846771849111306380) (lf 846771849111306380)) (lf 761931) (lf 1139548160517701820)) (node (node (lf 80999653353768227677749252) (lf 9298086838244058185752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3825541145) (lf 6567779557548658819084) (lf 3825541145) (lf 3825541145)) (lf 8929278100447367282850) (lf 3424585)) (node (node (lf 253975) (lf 1117015860944044060) (lf 253975) (lf 253975)) (node (lf 13893181639) (lf 104463537258516) (lf 13893181639) (lf 13893181639)) (lf 16040943787) (lf 878288798956634136)) (node (node (lf 8412490009117514285188) (lf 9372080988917983051816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132505178595473) (lf 8560136020396645777450) (lf 132505178595473) (lf 132505178595473)) (lf 68727329300565) (lf 15033983072))) (node (node (node (lf 11074183301) (lf 9298275985030361579536) (lf 11074183301) (lf 11074183301)) (node (lf 7449436199) (lf 14161477688) (lf 7449436199) (lf 7449436199)) (lf 1728667) (lf 3350935)) (node (node (lf 81605370651179753903570950) (lf 774706000279355420) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16845889707) (lf 93467883945996) (lf 16845889707) (lf 16845889707)) (lf 16443547845) (lf 3440993)) (node (node (lf 14564139161) (lf 7379472335485979164702) (lf 14564139161) (lf 14564139161)) (node (lf 128106595147913) (lf 7010528450110397169700) (lf 128106595147913) (lf 128106595147913)) (lf 1135039063399415980) (lf 107213926793244)) (node (node (lf 57727112241161) (lf 9150539918246993887276) (lf 57727112241161) (lf 57727112241161)) (node (lf 102762974726248130400632852) (lf 8781695112063214223410) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523817079) (lf 1144052856904466556))) (node (node (node (lf 22541666230281) (lf 7379409281792660979736) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094058533) (lf 6936615357632695353352) (lf 4094058533) (lf 4094058533)) (lf 794719) (lf 3490073)) (node (node (lf 79724190736521) (lf 1134999473395925020) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564735) (lf 6272631653468280750094) (lf 1564735) (lf 1564735)) (lf 66528037642313) (lf 3375481)) (node (node (lf 10478164998020038557708) (lf 138549069316126) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1695823) (lf 101166076067876) (lf 1695823) (lf 1695823)) (lf 1080995317913796814) (lf 1008913529518686238)) (node (node (lf 128105521160329) (lf 9298167929425630068808) (lf 128105521160329) (lf 128105521160329)) (node (lf 974871) (lf 104466221613116) (lf 974871) (lf 974871)) (lf 136905775554793) (lf 927820693310242832)))) (node (node (node (node (lf 1138821) (lf 9371702673355143708688) (lf 1138821) (lf 1138821)) (node (lf 7315365933) (lf 139654889193596) (lf 7315365933) (lf 7315365933)) (lf 5973286937) (lf 2089211)) (node (node (lf 2885787659) (lf 9371720692151699734552) (lf 2885787659) (lf 2885787659)) (node (lf 11437260579666500304918) (lf 104462731952136) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 1990885) (lf 3359031)) (node (node (lf 46731190542357) (lf 17046683676) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681115941660810297348) (lf 6789203541226405904404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9150666052579048063144) (lf 878285499884830736)) (node (node (lf 303139) (lf 136350717116456) (lf 303139) (lf 303139)) (node (lf 44535523123217) (lf 8781505954281794551846) (lf 44535523123217) (lf 44535523123217)) (lf 132506990739664) (lf 1008913530458210348))) (node (node (node (lf 2483101701) (lf 136349106503696) (lf 2483101701) (lf 2483101701)) (node (lf 352295) (lf 1004393985495842824) (lf 352295) (lf 352295)) (lf 679963) (lf 14093884496544902398014)) (node (node (lf 9887652997286160605188) (lf 9371900836136794882072) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16711622825) (lf 8560027917512914272268) (lf 16711622825) (lf 16711622825)) (lf 7852630117) (lf 3539279)) (node (node (lf 711652314142883974) (lf 1135039055815114780) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13893165191) (lf 129752305074196) (lf 13893165191) (lf 13893165191)) (lf 68727060930605) (lf 954852741401444376)) (node (node (lf 335911) (lf 9298059827641410191404) (lf 335911) (lf 335911)) (node (lf 1008921229322158224) (lf 104465013653546) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 139104664576213) (lf 17047249022))) (node (node (node (lf 1006706695) (lf 756688302966538264) (lf 1006706695) (lf 1006706695)) (node (lf 925741) (lf 12617146428) (lf 925741) (lf 925741)) (lf 9224371956932425629850) (lf 3293449)) (node (node (lf 927820697673220230) (lf 954849988058529820) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1126004373065121946) (lf 8781478918390379118604) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 7047274535) (lf 3539297)) (node (node (lf 2080612379) (lf 8855211861385427648542) (lf 2080612379) (lf 2080612379)) (node (lf 128106595131529) (lf 8707628904894762926116) (lf 128106595131529) (lf 128106595131529)) (lf 69826572574823) (lf 123158389325852)) (node (node (lf 57727112224777) (lf 9298167914032467279916) (lf 57727112224777) (lf 57727112224777)) (node (lf 9003002018649834406084) (lf 9002857885863061717048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114800375) (lf 83572547584016))) (node (node (node (lf 79791760605864921497911300) (lf 8855148807692109463576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7852154917) (lf 6272631650169745866760) (lf 7852154917) (lf 7852154917)) (lf 1843423) (lf 3440925)) (node (node (lf 114908697059465) (lf 927836086473162780) (lf 114908697059465) (lf 114908697059465)) (node (lf 8523341855) (lf 101164599672846) (lf 8523341855) (lf 8523341855)) (lf 108807456308923179341512744) (lf 3506553)) (node (node (lf 10551960982613777399822) (lf 9150539910550412492830) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100949364644900102929432590) (lf 8560136017098110894116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1974385) (lf 900827139132686376)) (node (node (lf 8560118005452542083208) (lf 116562057658446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1777815) (lf 129754989428796) (lf 1777815) (lf 1777815)) (lf 136905641238713) (lf 1116971880478375952)))) (node (node (node (node (lf 1138823) (lf 8855211853688846254096) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 9298167936022699835476) (lf 95119232770189) (lf 95119232770189)) (lf 16711885013) (lf 14020088513050675347548)) (node (node (lf 13624254603) (lf 113259898847256) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544167936022) (lf 6936615359831718608908) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 1990887) (lf 3195197)) (node (node (lf 83572884127876) (lf 1135020364117164060) (lf 83572884127876) (lf 83572884127876)) (node (lf 125908377182341) (lf 97866467393556) (lf 125908377182341) (lf 125908377182341)) (lf 9150666052578913616040) (lf 878294295977984016)) (node (node (lf 1400995) (lf 8265096200508301541416) (lf 1400995) (lf 1400995)) (node (lf 62128917192777) (lf 129753513033766) (lf 62128917192777) (lf 62128917192777)) (lf 16443662515) (lf 1144008874291871788))) (node (node (node (lf 4630814725) (lf 9150539902853831098384) (lf 4630814725) (lf 4630814725)) (node (lf 516135) (lf 14161117196) (lf 516135) (lf 516135)) (lf 1827037) (lf 1148555360443678942)) (node (node (lf 774698310208405636) (lf 9371954879332323426328) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819341491) (lf 6936723446222775697420) (lf 12819341491) (lf 12819341491)) (lf 6778560549) (lf 3490133)) (node (node (lf 10330573011789929414664) (lf 1144052852273938460) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259986953) (lf 6789149506826970382372) (lf 57729259986953) (lf 57729259986953)) (lf 139104127639725) (lf 1134996726496591896)) (node (node (lf 1035920284480454790) (lf 123156845821996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 696403) (lf 129753781469226) (lf 696403) (lf 696403)) (lf 139104664461525) (lf 1135023667417153620))) (node (node (node (lf 10134610055) (lf 954846689523630104) (lf 10134610055) (lf 10134610055)) (node (lf 7583670289) (lf 14161526846) (lf 7583670289) (lf 7583670289)) (lf 6510321693) (lf 3244301)) (node (node (lf 9346855575561) (lf 1134993975837704220) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094009373) (lf 103363488743436) (lf 4094009373) (lf 4094009373)) (lf 15638257831) (lf 3228009)) (node (node (lf 1302683) (lf 109961766567966) (lf 1302683) (lf 1302683)) (node (lf 7969930299079227113608) (lf 8707664933691781955620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8523735119) (lf 138551552344092)) (node (node (lf 101716168335525) (lf 9372026947921477763116) (lf 101716168335525) (lf 101716168335525)) (node (lf 9003002017000365523092) (lf 114361557975096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1144050661371822310) (lf 9150269686876188377104))) (node (node (node (lf 110512261111943) (lf 92369177608216) (lf 110512261111943) (lf 110512261111943)) (node (lf 7852236857) (lf 90169080578056) (lf 7852236857) (lf 7852236857)) (lf 1843297) (lf 3440927)) (node (node (lf 14026940557) (lf 13422362652) (lf 14026940557) (lf 14026940557)) (node (lf 17114325151) (lf 130851414065166) (lf 17114325151) (lf 17114325151)) (lf 136904835915945) (lf 3375485)) (node (node (lf 10671546511) (lf 9298167906335885885470) (lf 10671546511) (lf 10671546511)) (node (lf 131405666967751) (lf 127554355527716) (lf 131405666967751) (lf 131405666967751)) (lf 7584211025) (lf 1080956280485314600)) (node (node (lf 15772000427) (lf 131955623329876) (lf 15772000427) (lf 15772000427)) (node (lf 2023647) (lf 130854635290686) (lf 2023647) (lf 2023647)) (lf 1121531563521933496) (lf 6346391609265000529936)))) (node (node (node (node (lf 1204363) (lf 109960827043856) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 9150666047623862812768) (lf 130303739125901) (lf 130303739125901)) (lf 16711885001) (lf 139104664527037)) (node (node (lf 11476885643) (lf 136349643374616) (lf 11476885643) (lf 11476885643)) (node (lf 991289) (lf 8707529812508821061644) (lf 991289) (lf 991289)) (lf 1925283) (lf 3227973)) (node (node (lf 116558434312324) (lf 1117009263874179100) (lf 116558434312324) (lf 116558434312324)) (node (lf 1026937276495052932) (lf 101165002326036) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906726091) (lf 1008913528579162128)) (node (node (lf 95119098552453) (lf 9371954888128416448552) (lf 95119098552453) (lf 95119098552453)) (node (lf 123709085573321) (lf 8707691958588081111082) (lf 123709085573321) (lf 123709085573321)) (lf 2007157) (lf 1135017070347386952))) (node (node (node (lf 13221568645) (lf 9371954874934276915216) (lf 13221568645) (lf 13221568645)) (node (lf 909375) (lf 14966620196) (lf 909375) (lf 909375)) (lf 1810587) (lf 9408965512754617893054)) (node (node (lf 2080514063) (lf 9298275989428408090648) (lf 2080514063) (lf 2080514063)) (node (lf 12684976283) (lf 7010528436916257636364) (lf 12684976283) (lf 12684976283)) (lf 15638241445) (lf 3490135)) (node (node (lf 12416393367) (lf 8264898036627138740254) (lf 12416393367) (lf 12416393367)) (node (lf 57729796874249) (lf 91270471270436) (lf 57729796874249) (lf 57729796874249)) (lf 139104127590573) (lf 107212987154460)) (node (node (lf 57727112241189) (lf 139649520484396) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728659) (lf 101167015591986) (lf 1728659) (lf 1728659)) (lf 1117027414004498644) (lf 1135030264486920288))) (node (node (node (lf 13356032135) (lf 1134990677302804504) (lf 13356032135) (lf 13356032135)) (node (lf 4094107699) (lf 6051162634893771505672) (lf 4094107699) (lf 4094107699)) (lf 15101305045) (lf 3358995)) (node (node (lf 1140957193) (lf 954855485616750620) (lf 1140957193) (lf 1140957193)) (node (lf 1548461) (lf 129751768203276) (lf 1548461) (lf 1548461)) (lf 16577781927) (lf 3309933)) (node (node (lf 10478020865789331144716) (lf 116558836432926) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8560262142083443753096) (lf 7010591500505180471332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192058063) (lf 774708756708950046)) (node (node (lf 128104447402121) (lf 113263120072776) (lf 128104447402121) (lf 128104447402121)) (node (lf 974931) (lf 8781713129760258621496) (lf 974931) (lf 974931)) (lf 13872496543863466033208) (lf 756683904920027152))) (node (node (node (lf 110512261243017) (lf 9371702677753190219800) (lf 110512261243017) (lf 110512261243017)) (node (lf 4093943829) (lf 8560036922513145774088) (lf 4093943829) (lf 4093943829)) (lf 1585320401457348688) (lf 3195173)) (node (node (lf 82814444134824463330082835) (lf 1117002666804314140) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548473) (lf 6936714443421567451156) (lf 1548473) (lf 1548473)) (lf 132506789388457) (lf 3506557)) (node (node (lf 15100797081) (lf 9372026940224896368670) (lf 15100797081) (lf 15100797081)) (node (lf 8781650092566125297862) (lf 6936741474914936373286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584161873) (lf 1144006675268616232)) (node (node (lf 4094009387) (lf 131956428636256) (lf 4094009387) (lf 4094009387)) (node (lf 9076798002143725928598) (lf 129757942218856) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1121530463204868280) (lf 8855148803294062952464))))) (node (node (node (node (node (lf 90119) (lf 8855193839290336739344) (lf 90119) (lf 90119)) (node (lf 3020201997) (lf 139654083887216) (lf 3020201997) (lf 3020201997)) (lf 8120967257) (lf 2072827)) (node (node (lf 7379454317793767399558) (lf 8855211858086892765208) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825623079) (lf 101164197019656) (lf 3825623079) (lf 3825623079)) (lf 106994141370981130044981282) (lf 3244337)) (node (node (lf 12013756563) (lf 16107044892) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 91269397528596) (lf 1663171) (lf 1663171)) (lf 132506789159081) (lf 3473791)) (node (node (lf 1843353) (lf 109962437656616) (lf 1843353) (lf 1843353)) (node (lf 1712209) (lf 101166210285606) (lf 1712209) (lf 1712209)) (lf 132507124990184) (lf 13087637548))) (node (node (node (lf 7158066364012550996100) (lf 116557896908816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 9298276037806919712880) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1007709) (lf 1139544861982818492)) (node (node (lf 9887580933094851559428) (lf 8265096191712208519192) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8120639529) (lf 6789140486433576091660) (lf 8120639529) (lf 8120639529)) (lf 7315726437) (lf 3359055)) (node (node (lf 10268893331) (lf 1135030259721961500) (lf 10268893331) (lf 10268893331)) (node (lf 15503794375) (lf 8707908119275567382548) (lf 15503794375) (lf 15503794375)) (lf 15772246187) (lf 878294296514854936)) (node (node (lf 1026913085091496068) (lf 109962706092076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 132506252353737) (lf 8707709972986590625834) (lf 132506252353737) (lf 132506252353737)) (lf 8389566549) (lf 16107724912))) (node (node (node (lf 13221666949) (lf 9372062961325334003728) (lf 13221666949) (lf 13221666949)) (node (lf 7449436175) (lf 14966784056) (lf 7449436175) (lf 7449436175)) (lf 2056395) (lf 3547567)) (node (node (lf 113809185431687) (lf 900806791724777500) (lf 113809185431687) (lf 113809185431687)) (node (lf 855787295240175770) (lf 8707664920497642422284) (lf 855787295240175770) (lf 855787295240175770)) (lf 16443547813) (lf 3473761)) (node (node (lf 119309428007049) (lf 94568603549726) (lf 119309428007049) (lf 119309428007049)) (node (lf 128107132035269) (lf 7231889378995314442276) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413930598572) (lf 1597468)) (node (node (lf 3825541157) (lf 9298113870836938735660) (lf 3825541157) (lf 3825541157)) (node (lf 134704738771093) (lf 8781713126461723738162) (lf 134704738771093) (lf 134704738771093)) (lf 991351) (lf 684626310076760080))) (node (node (node (lf 40133852274697) (lf 86871619387416) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094058517) (lf 78074452492296) (lf 4094058517) (lf 4094058517)) (lf 778319) (lf 3522841)) (node (node (lf 9731956877) (lf 1144006672784883740) (lf 9731956877) (lf 9731956877)) (node (lf 516127) (lf 90169483231246) (lf 516127) (lf 516127)) (lf 66528037642281) (lf 3408249)) (node (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (node (lf 61028197523471) (lf 7010609514903689986084) (lf 61028197523471) (lf 61028197523471)) (lf 1144046262788374734) (lf 1134996726899245086)) (node (node (lf 828755251310133384) (lf 9298239987019668127816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 103367511432038938879508502) (lf 107764756545596) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905775554745) (lf 954842291477118992)))) (node (node (node (node (lf 1204357) (lf 7379472327789397770256) (lf 1204357) (lf 1204357)) (node (lf 7315234829) (lf 9298167932724164952142) (lf 7315234829) (lf 7315234829)) (lf 8120901657) (lf 2056435)) (node (node (lf 9597722763) (lf 109961363914776) (lf 9597722763) (lf 9597722763)) (node (lf 11437512784544570687526) (lf 127552476479496) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 1876163) (lf 3424567)) (node (node (lf 5704458261) (lf 1008919572671741980) (lf 5704458261) (lf 5704458261)) (node (lf 11953940565910645915652) (lf 7010564470111323176980) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8855486620552901755048) (lf 107212047613968)) (node (node (lf 417827) (lf 138549740404776) (lf 417827) (lf 417827)) (node (lf 62128917192783) (lf 104464745218086) (lf 62128917192783) (lf 62128917192783)) (lf 7852679219) (lf 1116987273641295907))) (node (node (node (lf 4630585349) (lf 138548129792016) (lf 4630585349) (lf 4630585349)) (node (lf 516139) (lf 1004406080123928584) (lf 516139) (lf 516139)) (lf 1007691) (lf 14093884496544365527102)) (node (node (lf 95117487743109) (lf 8855446045267516456984) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711622809) (lf 8707601870102859120652) (lf 16711622809) (lf 16711622809)) (lf 7315693637) (lf 3375445)) (node (node (lf 1253401) (lf 1144046255204073500) (lf 1253401) (lf 1253401)) (node (lf 8486430125394151096454) (lf 130851816718356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13429734148749317144620) (lf 954870333587488792)) (node (node (lf 92370185240710) (lf 9371846803936382615596) (lf 92370185240710) (lf 92370185240710)) (node (lf 1080978823360086160) (lf 107763548586026) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 139104933028069) (lf 1008922877850550356))) (node (node (node (lf 2617319431) (lf 774702701744455704) (lf 2617319431) (lf 2617319431)) (node (lf 335889) (lf 14161510460) (lf 335889) (lf 335889)) (lf 1810525) (lf 3326217)) (node (node (lf 927828394321764490) (lf 1008893184392282140) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1126003272882405530) (lf 101164465455116) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 16040927463) (lf 3162467)) (node (node (lf 1946378259) (lf 9150359766565317345310) (lf 1946378259) (lf 1946378259)) (node (lf 128107132035209) (lf 9002776810074652622884) (lf 128107132035209) (lf 128107132035209)) (lf 69826572574799) (lf 131954482479132)) (node (node (lf 3825541129) (lf 9371954890327439704108) (lf 3825541129) (lf 3825541129)) (node (lf 8117540287063797563540) (lf 103366441533496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16712130791) (lf 7822104113566684741648))) (node (node (node (lf 79791760605869320014209030) (lf 9150296712871999160344) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7852154901) (lf 6936714436824497684488) (lf 7852154901) (lf 7852154901)) (lf 1827023) (lf 3522845)) (node (node (lf 14026940559) (lf 1080958476085461020) (lf 14026940559) (lf 14026940559)) (node (lf 1564831) (lf 103363622961166) (lf 1564831) (lf 1564831)) (lf 136905372803303) (lf 3539321)) (node (node (lf 10551960982613777367054) (lf 9298113863140357341214) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100949364644899552838074382) (lf 8707709969688055742500) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129856946281) (lf 954870334661230632)) (node (node (lf 1044936279962468488) (lf 131955220676686) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728711) (lf 130854501072956) (lf 1728711) (lf 1728711)) (lf 136905641107641) (lf 1134986279256293392)))) (node (node (node (node (lf 1204359) (lf 9150359758868735950864) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 9371954912317672259668) (lf 130303739125925) (lf 130303739125925)) (lf 14564368537) (lf 14020088513050675216444)) (node (node (lf 10403045515) (lf 116558433779736) (lf 10403045515) (lf 10403045515)) (node (lf 1515577) (lf 78074720927756) (lf 1515577) (lf 1515577)) (lf 1892547) (lf 3350935)) (node (node (lf 954846693886673028) (lf 1144027563506122780) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1026937276696404162) (lf 6936804515414115024916) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7449976939) (lf 774708755769425936)) (node (node (lf 1466531) (lf 8855446054063609479208) (lf 1466531) (lf 1466531)) (node (lf 53331750363153) (lf 134151559610406) (lf 53331750363153) (lf 53331750363153)) (lf 16577880243) (lf 1144021519279570988))) (node (node (node (lf 9463472261) (lf 8855446040869469945872) (lf 9463472261) (lf 9463472261)) (node (lf 319503) (lf 14161182740) (lf 319503) (lf 319503)) (lf 1810643) (lf 1148555360443547838)) (node (node (lf 94567664820362) (lf 9150666008041444212760) (lf 94567664820362) (lf 94567664820362)) (node (lf 12819341483) (lf 6567806579146423091212) (lf 12819341483) (lf 12819341483)) (lf 15906709733) (lf 3539285)) (node (node (lf 10330573028832560988180) (lf 7379454321087469649950) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57729796874309) (lf 6936723459416915230756) (lf 57729796874309) (lf 57729796874309)) (lf 139104396091621) (lf 1135014318682636312)) (node (node (lf 126455045701766) (lf 131952938975276) (lf 126455045701766) (lf 126455045701766)) (node (lf 1745107) (lf 134151828045866) (lf 1745107) (lf 1745107)) (lf 9298276040563618513108) (lf 1144030866671910996))) (node (node (node (lf 11208351879) (lf 1008889885857382424) (lf 11208351879) (lf 11208351879)) (node (lf 1369155862324903952) (lf 14966833214) (lf 1369155862324903952) (lf 1369155862324903952)) (lf 8389369941) (lf 3293453)) (node (node (lf 1140973581) (lf 1144001175226662940) (lf 1140973581) (lf 1140973581)) (node (lf 8389107741) (lf 104463000387596) (lf 8389107741) (lf 8389107741)) (lf 16577847527) (lf 3309929)) (node (node (lf 1269907) (lf 8855337962174994251806) (lf 1269907) (lf 1269907)) (node (lf 8560226109437932765320) (lf 9002812838871671652388) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203907735787) (lf 139651063988252)) (node (node (lf 92919941079177) (lf 9298276000423524368428) (lf 92919941079177) (lf 92919941079177)) (node (lf 729159) (lf 8707908139066776682552) (lf 729159) (lf 729159)) (lf 2039929) (lf 9297843639466133225488))) (node (node (node (lf 92918464454789) (lf 8264898033328603856920) (lf 92918464454789) (lf 92918464454789)) (node (lf 3825508373) (lf 6272640657369000624136) (lf 3825508373) (lf 3825508373)) (lf 12986944728738600517712) (lf 3473695)) (node (node (lf 14026940553) (lf 954873077803057180) (lf 14026940553) (lf 14026940553)) (node (lf 12819341497) (lf 6272631656766815633428) (lf 12819341497) (lf 12819341497)) (lf 128108608430249) (lf 3391869)) (node (node (lf 12819095695) (lf 9371954882630858309662) (lf 12819095695) (lf 12819095695)) (node (lf 131405666967695) (lf 9003074047650059616292) (lf 131405666967695) (lf 131405666967695)) (lf 62129722695761) (lf 1080971124227833896)) (node (node (lf 1053936882281627786) (lf 136353669906516) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 2023623) (lf 134153170223166) (lf 2023623) (lf 2023623)) (lf 1121531563521802424) (lf 7379409277394614468624)))) (node (node (node (node (lf 1335435) (lf 8855337954478412857360) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 9298240000213807661152) (lf 130304812884133) (lf 130304812884133)) (lf 14564270233) (lf 1139548161054703836)) (node (node (lf 13624500363) (lf 138548666662936) (lf 13624500363) (lf 13624500363)) (node (lf 3825541145) (lf 81373255860236) (lf 3825541145) (lf 3825541145)) (lf 1990851) (lf 3293509)) (node (node (lf 1237015) (lf 1135023662652096540) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 7010609506107596963860) (lf 1630279) (lf 1630279)) (lf 15906726059) (lf 1080971122617221136)) (node (node (lf 125905692598437) (lf 9372026945722454507560) (lf 125905692598437) (lf 125905692598437)) (node (lf 132505178595529) (lf 101166478721066) (lf 132505178595529) (lf 132505178595529)) (lf 68727597867093) (lf 1144024269602144328))) (node (node (node (lf 10000375941) (lf 9150666003643397701648) (lf 10000375941) (lf 10000375941)) (node (lf 909327) (lf 1004406082137194534) (lf 909327) (lf 909327)) (lf 2056415) (lf 3162371)) (node (node (lf 43432789811215) (lf 9372062965723380514840) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819259563) (lf 8707628891700623392780) (lf 12819259563) (lf 12819259563)) (lf 16443613413) (lf 3318163)) (node (node (lf 10268876937) (lf 9150341752166807830558) (lf 10268876937) (lf 10268876937)) (node (lf 99135754527527676485877828) (lf 6567806592340562624548) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1135039063399416036) (lf 92369915805724)) (node (node (lf 3825541159) (lf 7822347323339725979692) (lf 3825541159) (lf 3825541159)) (node (lf 1744981) (lf 103366038880306) (lf 1744981) (lf 1744981)) (lf 1135041812513980628) (lf 1144037463741677664))) (node (node (node (lf 1122313) (lf 1143997876691763224) (lf 1122313) (lf 1122313)) (node (lf 3825623077) (lf 6936606350433440595976) (lf 3825623077) (lf 3825623077)) (lf 16980386013) (lf 3375385)) (node (node (lf 44531361882121) (lf 1008898681950502940) (lf 44531361882121) (lf 44531361882121)) (node (lf 2072765) (lf 130851279847436) (lf 2072765) (lf 2072765)) (lf 15503777959) (lf 3342701)) (node (node (lf 10478164980977407000588) (lf 123155906297886) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15772278987) (lf 8560118002699601379364) (lf 15772278987) (lf 15772278987)) (lf 140203907735759) (lf 878296495940796446)) (node (node (lf 101716168319113) (lf 116561655005256) (lf 101716168319113) (lf 101716168319113)) (node (lf 778263) (lf 129754720993336) (lf 778263) (lf 778263)) (lf 113643491687329514818043960) (lf 774698303697944592))) (node (node (node (lf 6198790635083801870468) (lf 7379472332187444281368) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7852236837) (lf 91268592222216) (lf 7852236837) (lf 7852236837)) (lf 1585320401457315920) (lf 3227941)) (node (node (lf 10134659219) (lf 1144024264971190300) (lf 10134659219) (lf 10134659219)) (node (lf 12752224440) (lf 7010501419716539875348) (lf 12752224440) (lf 12752224440)) (lf 136904835899561) (lf 3359103)) (node (node (lf 1302673) (lf 9298275992726942973982) (lf 1302673) (lf 1302673)) (node (lf 8191291231262545068174) (lf 93469628776486) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192107241) (lf 1144021519011135528)) (node (node (lf 3020251149) (lf 136354475212896) (lf 3020251149) (lf 3020251149)) (node (lf 6510288981) (lf 134156257230956) (lf 6510288981) (lf 6510288981)) (lf 8523849851) (lf 9150296708473952649232))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150341744470226436112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315234853) (lf 138555109113976) (lf 7315234853) (lf 7315234853)) (lf 6510288921) (lf 17114816755)) (node (node (lf 7379454317793767399556) (lf 9150359763266782461976) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7986470969) (lf 7010609499510527197192) (lf 7986470969) (lf 7986470969)) (lf 1892581) (lf 3309873)) (node (node (lf 1220629) (lf 16643981340) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 8707628896098669903892) (lf 1613893) (lf 1613893)) (lf 136904835670185) (lf 3506559)) (node (node (lf 1843345) (lf 9298059825442386935848) (lf 1843345) (lf 1843345)) (node (lf 53331750412361) (lf 7010609516003201613862) (lf 53331750412361) (lf 53331750412361)) (lf 132507124990160) (lf 954857689941966892))) (node (node (node (lf 872488965) (lf 123154966773776) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674252) (lf 9372081032898448162936) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 761883) (lf 2089087)) (node (node (lf 9887652990688889487364) (lf 9150539907251877609496) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8120639513) (lf 6936714439023520940044) (lf 8120639513) (lf 8120639513)) (lf 7047258181) (lf 3440975)) (node (node (lf 10671546515) (lf 1144037459110920220) (lf 10671546515) (lf 10671546515)) (node (lf 13490512007) (lf 8781695095570539806740) (lf 13490512007) (lf 13490512007)) (lf 9224444023324234301610) (lf 878296495538143256)) (node (node (lf 1026915284114751620) (lf 7822320301741961707564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 132505178546321) (lf 8781496949281563050026) (lf 132505178546321) (lf 132505178546321)) (lf 139104933028083) (lf 16644595832))) (node (node (node (lf 13221798021) (lf 9372080975723843518480) (lf 13221798021) (lf 13221798021)) (node (lf 4228177935) (lf 1004407183125233724) (lf 4228177935) (lf 4228177935)) (lf 1663131) (lf 3211529)) (node (node (lf 711647915559436422) (lf 10603446300) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1126004373065187498) (lf 97865930522636) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 15369543845) (lf 3490145)) (node (node (lf 7969822186296669536392) (lf 7822194193255813709854) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 114912455598217) (lf 7674611236765148987428) (lf 114912455598217) (lf 114912455598217)) (lf 1135039063399366828) (lf 116559171977244)) (node (node (lf 2751766537) (lf 9371900847131911159852) (lf 2751766537) (lf 2751766537)) (node (lf 134705007206597) (lf 129754318340146) (lf 134705007206597) (lf 134705007206597)) (lf 1040503) (lf 5829855753602429288464))) (node (node (node (lf 40134926082057) (lf 7822131139562495524888) (lf 40134926082057) (lf 40134926082057)) (node (lf 7852236851) (lf 81372987424776) (lf 7852236851) (lf 7852236851)) (lf 1040479) (lf 3375389)) (node (node (lf 114908697059469) (lf 900814488306286620) (lf 114908697059469) (lf 114908697059469)) (node (lf 1040447) (lf 6936741461720796839950) (lf 1040447) (lf 1040447)) (lf 66527500509225) (lf 3424633)) (node (node (lf 10551960965571011592206) (lf 9298086841542593069086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100948774286038799349235726) (lf 7231970443788607258660) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144046262788341966) (lf 1135014319085289502)) (node (node (lf 1044936279962468516) (lf 9372026963314640552008) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1777863) (lf 114361826410556) (lf 1777863) (lf 1777863)) (lf 136905775456441) (lf 1008885487810871312)))) (node (node (node (node (lf 1335429) (lf 7822194185559232315408) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 9298276019115222040654) (lf 59926403915789) (lf 59926403915789)) (lf 15101272277) (lf 2056427)) (node (node (lf 10403029131) (lf 9298059816646293913624) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544570687510) (lf 129751499767816) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 1876131) (lf 3506487)) (node (node (lf 5704491029) (lf 1080977167783411740) (lf 5704491029) (lf 5704491029)) (node (lf 125908377215173) (lf 8707664924895688933396) (lf 125908377215173) (lf 125908377215173)) (lf 9150634525732254580904) (lf 734173610343907344)) (node (node (lf 1351843) (lf 139649252048936) (lf 1351843) (lf 1351843)) (node (lf 53331750412305) (lf 114360350015526) (lf 53331750412305) (lf 53331750412305)) (lf 16577896691) (lf 1116987273641484332))) (node (node (node (lf 2483134469) (lf 139647641436176) (lf 2483134469) (lf 2483134469)) (node (lf 352271) (lf 1004392886252634124) (lf 352271) (lf 352271)) (lf 614427) (lf 14093884494345342271550)) (node (node (lf 774698310208405636) (lf 9150593950447406153752) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 136901614182553) (lf 90169349013516) (lf 136901614182553) (lf 136901614182553)) (lf 7315693605) (lf 3391829)) (node (node (lf 31337759285257) (lf 1135043453861691420) (lf 31337759285257) (lf 31337759285257)) (node (lf 1646665) (lf 134150351650836) (lf 1646665) (lf 1646665)) (lf 139104396091627) (lf 1008913529116033048)) (node (node (lf 126455112851618) (lf 113261241024556) (lf 126455112851618) (lf 126455112851618)) (node (lf 1080987069898670224) (lf 114360618450986) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 139104933028053) (lf 1080980471888609364))) (node (node (node (lf 9597689991) (lf 10200776728) (lf 9597689991) (lf 9597689991)) (node (lf 925737) (lf 12617244732) (lf 925737) (lf 925737)) (lf 6510321749) (lf 3178765)) (node (node (lf 927828394321764486) (lf 1080950779503951900) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1126004372394033306) (lf 8560136003903971360780) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 16577798375) (lf 3195235)) (node (node (lf 1946378251) (lf 9297933719155262193694) (lf 1946378251) (lf 1946378251)) (node (lf 128107668906121) (lf 93469494558756) (lf 128107668906121) (lf 128107668906121)) (lf 8523751535) (lf 136352529055772)) (node (node (lf 7046897705) (lf 9150666019036560490540) (lf 7046897705) (lf 7046897705)) (node (lf 9003002018649834406036) (lf 104465953177656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783987) (lf 8264825971336519286800))) (node (node (node (lf 79791760605869320014209028) (lf 9297870665461944008728) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 4094107685) (lf 8560027915313891016712) (lf 4094107685) (lf 4094107685)) (lf 2089183) (lf 3359007)) (node (node (lf 9731940489) (lf 1116987273641295900) (lf 9731940489) (lf 9731940489)) (node (lf 2089151) (lf 9002866869972572291086) (lf 2089151) (lf 2089151)) (lf 132506789404873) (lf 3187075)) (node (node (lf 86441664369572064459407374) (lf 8855446048566051340318) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 131405666967755) (lf 9002857874867945439268) (lf 131405666967755) (lf 131405666967755)) (lf 7584211053) (lf 1008898686447255592)) (node (node (lf 1044936279962452104) (lf 136353267253326) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 2023635) (lf 134153036005436) (lf 2023635) (lf 2023635)) (lf 136904835801273) (lf 1143993478645252112)))) (node (node (node (node (lf 1335431) (lf 9297933711458680799248) (lf 1335431) (lf 1335431)) (node (lf 103915460059277) (lf 9298276022413756923988) (lf 103915460059277) (lf 103915460059277)) (lf 15101272265) (lf 14020088513050138345532)) (node (node (lf 11476787339) (lf 123155503644696) (lf 11476787339) (lf 11476787339)) (node (lf 466985) (lf 6272559594774731063308) (lf 466985) (lf 466985)) (lf 1990891) (lf 3547567)) (node (node (lf 116558434312338) (lf 1008922871206674460) (lf 116558434312338) (lf 116558434312338)) (node (lf 1026930679425286276) (lf 8707691946493453205524) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040960235) (lf 878296495001272336)) (node (node (lf 3020234789) (lf 9150593959243499175976) (lf 3020234789) (lf 3020234789)) (node (lf 62127843385361) (lf 8560090984400371990570) (lf 62127843385361) (lf 62127843385361)) (lf 16846315699) (lf 13423370312))) (node (node (node (lf 10000343173) (lf 9150593946049359642640) (lf 10000343173) (lf 10000343173)) (node (lf 909351) (lf 1004393987374891044) (lf 909351) (lf 909351)) (lf 1810635) (lf 1148555359906676926)) (node (node (lf 94567463469188) (lf 9298239960631389061144) (lf 94567463469188) (lf 94567463469188)) (node (lf 12685041835) (lf 6789167508031340363788) (lf 12685041835) (lf 12685041835)) (lf 16443580645) (lf 3359063)) (node (node (lf 10330573028832560988168) (lf 92369580261406) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 44535120437257) (lf 8560036937906308562980) (lf 44535120437257) (lf 44535120437257)) (lf 132507057823917) (lf 1144003925751349272)) (node (node (lf 1384489) (lf 136350985551916) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 8707691962986127622194) (lf 1728707) (lf 1728707)) (lf 1135043461982863588) (lf 1080987068958376032))) (node (node (node (lf 13355835527) (lf 1080947480969052184) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 14161576004) (lf 1466419) (lf 1466419)) (lf 6241820701) (lf 3326221)) (node (node (lf 1140973577) (lf 11274616860) (lf 1140973577) (lf 1140973577)) (node (lf 68723570745373) (lf 107761535320076) (lf 68723570745373) (lf 68723570745373)) (lf 16040911047) (lf 3342697)) (node (node (lf 1269899) (lf 9298059819944828796958) (lf 1269899) (lf 1269899)) (node (lf 8560262138234951729288) (lf 97867541135396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192090831) (lf 756694358199435294)) (node (node (lf 128104447402149) (lf 9372062976718496792620) (lf 128104447402149) (lf 128104447402149)) (node (lf 974937) (lf 8781695115361749106744) (lf 974937) (lf 974937)) (lf 13872496543863466164312) (lf 9371630615761105649680))) (node (node (node (lf 110511187435657) (lf 9150341748868272947224) (lf 110511187435657) (lf 110511187435657)) (node (lf 7852204069) (lf 6789149491433807593480) (lf 7852204069) (lf 7852204069)) (lf 12986944728738600517712) (lf 3490079)) (node (node (lf 936828446616682632) (lf 1008916274136809500) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564861) (lf 6567779561946705330196) (lf 1564861) (lf 1564861)) (lf 136905372803301) (lf 3416479)) (node (node (lf 8191210140077751713934) (lf 9150666011339979096094) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 113813078204559) (lf 129753378816036) (lf 113813078204559) (lf 113813078204559)) (lf 7584194665) (lf 1116985077504344104)) (node (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (node (lf 1630359) (lf 129755526299716) (lf 1630359) (lf 1630359)) (lf 9187586568371679461560) (lf 86871082516496)))) (node (node (node (node (lf 1597579) (lf 9298059812248247402512) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 9298276029010826690656) (lf 130303739076749) (lf 130303739076749)) (lf 16711884953) (lf 1139548161054703804)) (node (node (lf 1155085) (lf 139648178307096) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 6125057699778824273932) (lf 8120639529) (lf 8120639529)) (lf 1990819) (lf 3342661)) (node (node (lf 2080579607) (lf 1144030862041055260) (lf 2080579607) (lf 2080579607)) (node (lf 5302198343) (lf 9002857866071852417044) (lf 5302198343) (lf 5302198343)) (lf 16846282987) (lf 1144021517400522768)) (node (node (lf 774711505958748292) (lf 9298275998224501112872) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 132506252353743) (lf 7231970447087142141994) (lf 132506252353743) (lf 132506252353743)) (lf 8389599349) (lf 13826023502))) (node (node (node (lf 11074117765) (lf 9298239956233342550032) (lf 11074117765) (lf 11074117765)) (node (lf 4228210727) (lf 14966734898) (lf 4228210727) (lf 4228210727)) (lf 1826971) (lf 3227907)) (node (node (lf 5301739535) (lf 9372080980121890029592) (lf 5301739535) (lf 5301739535)) (node (lf 12819259547) (lf 8781415867995595816972) (lf 12819259547) (lf 12819259547)) (lf 15906676933) (lf 3375457)) (node (node (lf 12416393365) (lf 9297915704756752678942) (lf 12416393365) (lf 12416393365)) (node (lf 128106595147973) (lf 6789167521225479897124) (lf 128106595147973) (lf 128106595147973)) (lf 9298240007368016167084) (lf 107213658325020)) (node (node (lf 2751782921) (lf 9371873825534146887724) (lf 2751782921) (lf 2751782921)) (node (lf 64327135043605) (lf 8560145031993947045938) (lf 64327135043605) (lf 64327135043605)) (lf 1135043461982748884) (lf 1144046259834699888))) (node (node (node (lf 13745036271623) (lf 6198817661073102192664) (lf 13745036271623) (lf 13745036271623)) (node (lf 3825623061) (lf 8707493781512778776584) (lf 3825623061) (lf 3825623061)) (lf 16980353237) (lf 3408153)) (node (node (lf 5435957261) (lf 1080956277062172700) (lf 5435957261) (lf 5435957261)) (node (lf 16980091053) (lf 134149814779916) (lf 16980091053) (lf 16980091053)) (lf 9076870068535266164902) (lf 3482023)) (node (node (lf 10478164998020038606868) (lf 131951999451166) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13893197963) (lf 8707691955289546227748) (lf 13893197963) (lf 13893197963)) (lf 9372026984762366017742) (lf 13087522846)) (node (node (lf 128105521160357) (lf 131954818023496) (lf 128105521160357) (lf 128105521160357)) (node (lf 974919) (lf 134152767569976) (lf 974919) (lf 974919)) (lf 13872496543862660726840) (lf 900799095143366672))) (node (node (node (lf 7379382255801213173892) (lf 94568200896536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7852236821) (lf 6936741458422261956616) (lf 7852236821) (lf 7852236821)) (lf 15101305041) (lf 3309861)) (node (node (lf 10403094675) (lf 13825064988) (lf 10403094675) (lf 10403094675)) (node (lf 565315) (lf 8707601874500905631764) (lf 565315) (lf 565315)) (lf 128108474212521) (lf 3383707)) (node (node (lf 1843359) (lf 9372062969021915398174) (lf 1843359) (lf 1843359)) (node (lf 8781650092566125297806) (lf 8560090982201348735014) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192107217) (lf 900814488306286627)) (node (node (lf 7315234859) (lf 138553498501216) (lf 7315234859) (lf 7315234859)) (lf 8120901717) (lf 17114833147) (lf 9297870661063897497616))))) (node (node (node (node (node (lf 1106053) (lf 9297915697060171284496) (lf 1106053) (lf 1106053)) (node (lf 4094009357) (lf 139654620758136) (lf 4094009357) (lf 4094009357)) (lf 8120901705) (lf 17114816747)) (node (node (lf 1006739467) (lf 9297933715856727310360) (lf 1006739467) (lf 1006739467)) (node (lf 4228276263) (lf 103363220307976) (lf 4228276263) (lf 4228276263)) (lf 1925349) (lf 3326257)) (node (node (lf 1946361877) (lf 16912449564) (lf 1946361877) (lf 1946361877)) (node (lf 11953940559313576148996) (lf 93468420816916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9150666052579048063176) (lf 3539327)) (node (node (lf 123155906756752) (lf 123156577386536) (lf 123155906756752) (lf 123155906756752)) (node (lf 62127843434569) (lf 103365233573926) (lf 62127843434569) (lf 62127843434569)) (lf 132507124957392) (lf 954870334929666092))) (node (node (node (lf 1409359877) (lf 131951059927056) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763625100) (lf 1004392885984198664) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 680011) (lf 14093884496544902529118)) (node (node (lf 9887652997285959254020) (lf 9298113859841822457880) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416524441) (lf 7010501415318493364236) (lf 12416524441) (lf 12416524441)) (lf 7047258149) (lf 3457359)) (node (node (lf 10671546503) (lf 1117024657037197340) (lf 10671546503) (lf 10671546503)) (node (lf 15503843527) (lf 8781713109969049321492) (lf 15503843527) (lf 15503843527)) (lf 1941613) (lf 13087473688)) (node (node (lf 1368103) (lf 9150485875051465343020) (lf 1368103) (lf 1368103)) (node (lf 1080987069898670280) (lf 103365502009386) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 136905641320661) (lf 16913031292))) (node (node (node (lf 7231862348606289805445) (lf 711652306021744664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 368657) (lf 1044957721713770556) (lf 368657) (lf 368657)) (lf 2056347) (lf 3227913)) (node (node (lf 7600770206283894702214) (lf 927828389891653660) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1126004373065187482) (lf 8707691942095406694412) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 7449944167) (lf 3514795)) (node (node (lf 1269787) (lf 8264916051025648255006) (lf 1269787) (lf 1269787)) (node (lf 128107668906181) (lf 8560054952304818077732) (lf 128107668906181) (lf 128107668906181)) (lf 1957999) (lf 116561319460892)) (node (node (lf 7046766629) (lf 9150593961442522431532) (lf 7046766629) (lf 7046766629)) (node (lf 134704470204565) (lf 134152364916786) (lf 134704470204565) (lf 134704470204565)) (lf 16712130803) (lf 6346364587667236257808))) (node (node (node (lf 79790579942186610048679940) (lf 8264852997332330070040) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3422855189) (lf 6125057697579801018376) (lf 3422855189) (lf 3422855189)) (lf 778271) (lf 3391773)) (node (node (lf 9731956873) (lf 11543085084) (lf 9731956873) (lf 9731956873)) (node (lf 8523341855) (lf 97866064740366) (lf 8523341855) (lf 8523341855)) (lf 108807751488355205487820840) (lf 3449251)) (node (node (lf 10551960982613777399830) (lf 8265096195010743402526) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100949364644900102929465358) (lf 7674692301558441803812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144045712696983758) (lf 1144021518340046878)) (node (node (lf 1044928033423917192) (lf 9298276015816687157320) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 2023641) (lf 127555966140476) (lf 2023641) (lf 2023641)) (lf 136905641238745) (lf 1080943082922541072)))) (node (node (node (node (lf 1597573) (lf 8264916043329066860560) (lf 1597573) (lf 1597573)) (node (lf 103915460059301) (lf 9150593983432754987092) (lf 103915460059301) (lf 103915460059301)) (lf 14564368585) (lf 2072701)) (node (node (lf 11476770955) (lf 9371846792941266337816) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544570589206) (lf 6789041407241773760524) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 1925351) (lf 3522871)) (node (node (lf 117108257235077) (lf 1117005965339246620) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111478853765) (lf 9002812830075578630164) (lf 117111478853765) (lf 117111478853765)) (lf 9150666052579047833768) (lf 878288798419763216)) (node (node (lf 1368227) (lf 9371873823335123632168) (lf 1368227) (lf 1368227)) (node (lf 62127843434513) (lf 127554489745446) (lf 62127843434513) (lf 62127843434513)) (lf 16846332147) (lf 1116999921515298860))) (node (node (node (lf 4630618117) (lf 9298086833846011674640) (lf 4630618117) (lf 4630618117)) (node (lf 909355) (lf 1004406080392364044) (lf 909355) (lf 909355)) (lf 1007643) (lf 115457101795695841518534718)) (node (node (lf 79174300680324) (lf 9298167903037351002136) (lf 79174300680324) (lf 79174300680324)) (node (lf 136351858360472) (lf 6272640659568023879692) (lf 136351858360472) (lf 136351858360472)) (lf 7852564517) (lf 3424597)) (node (node (lf 10330428896601853558792) (lf 1144050653250650140) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 40136939708425) (lf 6272640672762163413028) (lf 40136939708425) (lf 40136939708425)) (lf 132507057873069) (lf 1080971123154092056)) (node (node (lf 1035920284480454790) (lf 116559775957036) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1080987069898621072) (lf 9003074050948594499626) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 136905641205973) (lf 1117009268907638868))) (node (node (node (lf 11208302727) (lf 927825091356753944) (lf 11208302727) (lf 11208302727)) (node (lf 925713) (lf 14966816828) (lf 925713) (lf 925713)) (lf 8389402717) (lf 3195149)) (node (node (lf 1187857) (lf 1116979577059786780) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 8707709956493916209164) (lf 1548349) (lf 1548349)) (lf 15638257863) (lf 3211625)) (node (node (lf 10671579283) (lf 9371720695450234617886) (lf 10671579283) (lf 10671579283)) (node (lf 8560262142083443769540) (lf 6789203550022498926628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584211023) (lf 138549404860444)) (node (node (lf 7046766601) (lf 9298239971626505338924) (lf 7046766601) (lf 7046766601)) (node (lf 9002984002601856041108) (lf 107764488110136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783975) (lf 8855121781696298680336))) (node (node (node (lf 92918464454791) (lf 9371657641756916432920) (lf 92918464454791) (lf 92918464454791)) (node (lf 4094107669) (lf 8707601867903835865096) (lf 4094107669) (lf 4094107669)) (lf 1826975) (lf 3408159)) (node (node (lf 114908697043081) (lf 1144008871808172060) (lf 114908697043081) (lf 114908697043081)) (node (lf 17114325151) (lf 104463134605326) (lf 17114325151) (lf 17114325151)) (lf 132506789404841) (lf 3219847)) (node (node (lf 10671579279) (lf 9150593953745941037086) (lf 10671579279) (lf 10671579279)) (node (lf 114912858300559) (lf 103365099356196) (lf 114912858300559) (lf 114912858300559)) (lf 7584211049) (lf 1008913530189774888)) (node (node (lf 11611234443) (lf 123159530176596) (lf 11611234443) (lf 11611234443)) (node (lf 1827015) (lf 127556100358206) (lf 1827015) (lf 1827015)) (lf 1121531563521933528) (lf 6198817656675055681552)))) (node (node (node (node (lf 1597575) (lf 9371720687753653223440) (lf 1597575) (lf 1597575)) (node (lf 130304812884139) (lf 9372062998708729348180) (lf 130304812884139) (lf 130304812884139)) (lf 16711950553) (lf 139105067245805)) (node (node (lf 13624270987) (lf 131951596797976) (lf 13624270987) (lf 13624270987)) (node (lf 466969) (lf 6936642381429482881036) (lf 466969) (lf 466969)) (lf 1925315) (lf 3178821)) (node (node (lf 116558232961156) (lf 1080980466318344220) (lf 116558232961156) (lf 116558232961156)) (node (lf 8412670170696942895236) (lf 9002839851673342902292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846266603) (lf 13087408144)) (node (node (lf 88255274378863047984037892) (lf 9298167911833444024360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192721) (lf 8707664936990316838954) (lf 62128917192721) (lf 62128917192721)) (lf 9224480056519836713138) (lf 954873085252239432))) (node (node (node (lf 11074084997) (lf 9298167898639304491024) (lf 11074084997) (lf 11074084997)) (node (lf 516111) (lf 1004406082002976804) (lf 516111) (lf 516111)) (lf 2056413) (lf 1148553160883421374)) (node (node (lf 94567664820356) (lf 9372026936926361485336) (lf 94567664820356) (lf 94567664820356)) (node (lf 12685041819) (lf 6936741460621285212172) (lf 12685041819) (lf 12685041819)) (lf 15638241477) (lf 3424599)) (node (node (lf 10330573028832560971784) (lf 7600815249972386922526) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 57729259970569) (lf 9002758795676143108132) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091565) (lf 1144021517937393688)) (node (node (lf 2751782949) (lf 138550008840236) (lf 2751782949) (lf 2751782949)) (node (lf 1990867) (lf 9002839868166017318962) (lf 1990867) (lf 1990867)) (lf 1135043461982863572) (lf 1135030262339436640))) (node (node (node (lf 11208417415) (lf 1116976278524887064) (lf 11208417415) (lf 11208417415)) (node (lf 133052920774802) (lf 16376291444) (lf 133052920774802) (lf 133052920774802)) (lf 8389369885) (lf 3162383)) (node (node (lf 5435957263) (lf 927833887449874460) (lf 5435957263) (lf 5435957263)) (node (lf 1423205656064000028) (lf 127552744914956) (lf 1423205656064000028) (lf 1423205656064000028)) (lf 16040911015) (lf 3195245)) (node (node (lf 33537050976269) (lf 9371846796239801221150) (lf 33537050976269) (lf 33537050976269)) (node (lf 8560262142083443769480) (lf 6936804524210208047140) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203907735783) (lf 878294296917508126)) (node (node (lf 128105521160359) (lf 9372080991117006307372) (lf 128105521160359) (lf 128105521160359)) (node (lf 729111) (lf 127555697705016) (lf 729111) (lf 729111)) (lf 13872496543863466164280) (lf 711647907975233552))) (node (node (node (lf 110512261177481) (lf 9297915701458217795608) (lf 110512261177481) (lf 110512261177481)) (node (lf 7852204053) (lf 7010510420318724866056) (lf 7852204053) (lf 7852204053)) (lf 1585320401457348696) (lf 3522847)) (node (node (lf 3422773267) (lf 1080973869248479260) (lf 3422773267) (lf 3422773267)) (node (lf 1564857) (lf 6789140490831622602772) (lf 1564857) (lf 1564857)) (lf 132506789388489) (lf 3441021)) (node (node (lf 1302681) (lf 9298239963929923944478) (lf 1302681) (lf 1302681)) (node (lf 131405532717199) (lf 134151425392676) (lf 131405532717199) (lf 131405532717199)) (lf 7584194641) (lf 1134999476013858856)) (node (node (lf 3020251173) (lf 139652204838996) (lf 3020251173) (lf 3020251173)) (node (lf 2023575) (lf 130855843250256) (lf 2023575) (lf 2023575)) (lf 1121531562716496056) (lf 8264852992934283558928)))) (node (node (node (node (lf 1335443) (lf 9371846788543219826704) (lf 1335443) (lf 1335443)) (node (lf 130304812884109) (lf 9372063005305799114848) (lf 130304812884109) (lf 130304812884109)) (lf 9150593986187708924056) (lf 1139548161054572732)) (node (node (lf 24740957921293) (lf 7822347312344609701912) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639513) (lf 6272631652368769122316) (lf 8120639513) (lf 8120639513)) (lf 1597603) (lf 3342663)) (node (node (lf 204823) (lf 1080987063388209180) (lf 204823) (lf 204823)) (node (lf 98531217785703672605851654) (lf 103364025614356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943819) (lf 107212584484888)) (node (node (lf 1026915284316102818) (lf 9372062974519473537064) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 123709085573265) (lf 7674692304856976687146) (lf 123709085573265) (lf 123709085573265)) (lf 8121131093) (lf 14228676692))) (node (node (node (lf 13221601413) (lf 9372026932528314974224) (lf 13221601413) (lf 13221601413)) (node (lf 2886000655) (lf 1004406083345154104) (lf 2886000655) (lf 2886000655)) (lf 2056403) (lf 3326211)) (node (node (lf 5301854223) (lf 756691601501437980) (lf 5301854223) (lf 5301854223)) (node (lf 12819194011) (lf 9002776796880513089548) (lf 12819194011) (lf 12819194011)) (lf 15906676901) (lf 3408225)) (node (node (lf 12416393353) (lf 9371702681051725103134) (lf 12416393353) (lf 12416393353)) (node (lf 114912455614601) (lf 6936741473815424745508) (lf 114912455614601) (lf 114912455614601)) (lf 1080994218402152620) (lf 94568939094044)) (node (node (lf 7046766631) (lf 8265096202707324796972) (lf 7046766631) (lf 7046766631)) (node (lf 102762089264516544363790356) (lf 8707908135768241799218) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023543) (lf 1135043458626453624))) (node (node (node (lf 13745036271621) (lf 6346391613663047041048) (lf 13745036271621) (lf 13745036271621)) (node (lf 7852204083) (lf 76974940848136) (lf 7852204083) (lf 7852204083)) (lf 138553499295956) (lf 3424537)) (node (node (lf 5435957257) (lf 1116985074618007580) (lf 5435957257) (lf 5435957257)) (node (lf 16980091053) (lf 81373390077966) (lf 16980091053) (lf 16980091053)) (lf 1908841) (lf 3252619)) (node (node (lf 10478164998020038606860) (lf 136350046027806) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1053955576127045770) (lf 9002839860469435924516) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1144046262788374758) (lf 1008895937332641822)) (node (node (lf 128104447385737) (lf 9298086864632337252424) (lf 128104447385737) (lf 128104447385737)) (node (lf 581655) (lf 8560145037491505184828) (lf 581655) (lf 581655)) (lf 13872496542763149099064) (lf 9663905808))) (node (node (node (lf 7379454313395251101828) (lf 7822194189957278826520) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7852040213) (lf 7010528434717234380808) (lf 7852040213) (lf 7852040213)) (lf 15101272273) (lf 3326245)) (node (node (lf 12013707411) (lf 14227767324) (lf 12013707411) (lf 12013707411)) (node (lf 1614019) (lf 9002749779680795328532) (lf 1614019) (lf 1614019)) (lf 136905372803273) (lf 3408255)) (node (node (lf 1253521) (lf 9372080983420424912926) (lf 1253521) (lf 1253521)) (node (lf 8781650092566125265038) (lf 7010591501604692099110) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192074449) (lf 900814494413422636)) (node (node (lf 59926403964965) (lf 139653010145376) (lf 59926403964965) (lf 59926403964965)) (lf 5973385241) (lf 16980599027) (lf 9371657637358869921808))))))
set_option maxRecDepth 524288 in
private def p23325 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x335e1d98cd69a5f0f5c1ea828e9a5b0ec41fe810d0b3e11541e04d2b8b9613ac2f74d29823e333a693c1071919349630e8d250be5335e2d68cd699e30ffc6784d258a6614b46644d2383520a3a37ac10902b91bce2ec86f50de531de22b810719be31dc0994c1588ca3052690c2a5020e167468bc40b1a2d342e68585d89a3f166430f4d1d8bf6307a687c3b10212343a60fc2d30b3a307a68dc5d904fa04ca68cc4031812167c63f4ce988c2113c2fd8ce89a2f04cc63485d89a2b043422a859f19051bd637a86e29a271154084811d1919305660a816699ef11b467b4d11886e10e41634d0f8b360f02686c3730195342e61286e2991f17046474c1f88c2100c2278c1e8d131bf43444d098dc61762623cc470d11341e65386e08d6b1bf435a83e29a0b17342e784a09a07187c3108515097614fa680c255051933fe2178c9c879b104c1e64cfd88d20e8c20a84808dbb1c0c353c6dd0d4d33ee084859b191933e62cc8cc499ef17f43194cf580c604d2679c45b198933be0a4846719dd33c60848132998f119c1738cc699df114423b86bd0dfa19b4676c2e3180d33ae201845108ed33a63148ca908ed339e20384e10bb918ae23282e90c5511ce200839108e53396268850a99c70e841bf4ce18bf63272662c2db1989337e08382d302b93376031813099b712e40cf4cc78bf6331c6034cd988020e4c23a4cd788ba0f3264cc4511931315e1d98c568d93326408e86c902ce19de34a867699ab09ec5aa4cd38ce20a34668c6e70d15333e2288405193204cc666c6c10cbf1b9c32f4ccb8b463232664c5cb0b8e1282663c2c519393316301861e9987099437e8689051932b6656866c8c0f0dcc2b046058c0e18142504cc18076044400c80b4997f0ecc1e64cbd87660f2265dc6c70d89318628a857b18c132e608f8132996f057463bc6670cb9305e0a4811d18ee059a042cc170265020e0418007010906c626584b3036132d623380b902d532c62e4846d0b4a16ac2fe8cb099670424641c3b1190532c63188caf8aa6155c2504c8b88ca322a656c6fd0d79322e23b86bd0dfa19b437d8c8a991b0ffc1d88c8c8d1f1a543474cab883213fc2fb4ca98d7a329e37e86fa994b13fc2c44ca38bf6302435e8ca18dfa1bec64e4c9f81a2056a649c10d1925327623285c505ce18a264dc4ff0b0d326620284768c5715343154c978b8a323a64ac32106ad1bde37a86f28d5f1bdc35783c08d631ac436386f90c251abe37386ae99271154648c3b107f60f046138c08991f11942fd8c790c521bcc37a86fe991b0f0409986ad8d5a1bd432e4c8b82ce0f843144c898c121724643c46d05da18ca642c6ad0dea19ba641c3c10d5e1b9c334815c983f184c23b8c1f0de532062d285ab094119d636386748ccf1bd43334c7f8bb231f636286c70dd131ee23685c90c6531e62fd861298ef057433686fd0cc931d620885f2832f00c40cb4c73811e1512638c4db09b20fe2637c5210abd31b662785910042128202cc18f09b60162635c03b016931a637486618d8e1982633c08f01593196259850898c712d42844c61896614fa36dc6db0cf131262688c48816f186425d8542816702cc00480b693d7135c29089eb0365317e1fb814498bb13042da4c5b818a01441fc447f87ca0f9c23f4c598996157a62bc4590799315620c85050be9314e04a81f286170bf41854c51800e0312627c1930b22095a34dc6bb0d35313604380d3014130ae02183c7022d0cf619e850a836315ec285405980b206c22fcc043185517c62f883e70bf11b4636f86d0989705540a980229893014c0d9464f8dde193a623c6fd0dc1311624a855e8c7718ec0024c4380a607cc24781b29803054c16346638a32150a321c18d1801188e32186628c3b187421b862286330bfc18c4c4180b20fe261fc4cb0a1530f626585089877014c0d746db8dde1a02320c6410db530e60c68045098a068a61bc53b0a33145c28c8448986b06342618591034a002c12b4c338a3607ca53fc2ff008a131418a431785fe0114262831694ef146c29f49eb802207ca329c6bb0ca5277632886998dbe1a624ecc18d008a13140d0467b8dbe19ea2a2c52103e515062a084870a89209e37e866c904312f430d40cd87c619c437386b68197032c00880cc872b16442dc438790420e541c34821870e27741c789d8903320c42d18840872b0e541c489ea870f20844138387103129ce53b8a73046229fa53bc229045629da618c1eb03c612e42834c2f81361122430c4a10ab214fa23fc46908fe18c422183788a23218443484e110d5143e28884850a1d30b623483b3081a0fe2536c1bf036e29b219ec347067a0fe2305c5210ac10d66306860b09410c96191832503650d4e1ac83e506a530ae17f83c709820c6228ec51f0a3a1122614c41b0289309e35f8c258dea1ab2611c45102b611d4610c667183f1bd435f43db87c20f6c3144c1d864211a41cc837a9837182431a4c1988b2116c4b5456585560a9c49d45638aca123c2b14c178cda1bf432d4c158c520b1633a86c70e090b0e16284470585053e092814f02e9304e25a8506982314c429c84a0981f0fcc1f3807906a930362058c0b853e1762604c46107f6113423b4c078242059a602c40508e5024604680910891300e24c8487180301040d24bff81fe095a5fec189032d) (ReplayFast.packedGroup 6 0x572708ccbb08f1383e20e8501055a17da706c501055a17c2705c0530365382665684749c0f17146cd4e0589f612820a2c41d055a0512701c4c5063138062e18d188d871a9c3614dff8a960da41b383df1bfb10b40b24dfb86420eb26fcc305077d37de65386a30bf6152c31383dd06d137d628a853e9be7013c0f24df1860a166465e4d91823e36426f7c5010be137b626585609a17342c1e04deb8b320f026f4c03f0629379e2ca8bfe9bcb047405d813108c7197c2314de3811602c26c6cd8d078137860858d8d1bbf114c08585a30781377601c807c98d313846344ddb85e237526ecc07d1baf004c0884dd58c1218ca6e9c6a70ce537460858c8c9b9f17ec3134dcd854a04cc1f085d89aaf355c0ae4dcb807602b2356c6ad025d3726696859f1a1510ae21586269b8f209c6538cff99fe301a6e2c2a50b3e042c68b4dc388160a9437946b78a26128c274852b0d6e1b3a6e0c5fb0b82189a6dfc0b905d205ac16286289b6332746838c0c98d336c46348d4c9b7b00d403e4dbb821236e614f8d089b6f006408846a5812a1512231c6710d4a118a6dacdb118d230326d5c2e71b5632726adc5c10c5114762cc8d5a86ef14741bb835e9a9b0a7c6a64db39a56356430f4db1823e0a7c09a4daf8b8233a232cc4e70cb21b3a6d6c08b016936ae382867502d536a620b84809b4f0ba469f4da5823a05240b24da382a205d26d0c45108ee052435e882702c9367e14f8132824b04940114d9d8b82366e2fd86288c2734c43094cd98832141466c83548b7b130418a45b78b7a12242db4d0987fe166c22983c1191a30941f08d088db72ff436d82529b3310b41b24c2788ea309c1e04d9789ae06ca6cacd5d0cea1c146c9c54d0c59364614f8cf09b1f12dc18a4d8d8d5a04c26bfc08f016934ce22c840d090133ae2cc8c0c99c7011426281a499bf199c3724cd987e617d2667c4110be232f465f84fb196532e61498cb89967010c18a463d8c7a0292648c54d05ca18b2315c5fb0c5531b625b83128c7b18f4328486190c2161a602c29b1809310e01c8c23897a0c5260bc03500720f2a5abc105079d118e2318d7e87930ecc1e448618a2a2182536c461199d27ae2338c168dfb115465946ef88c2308a376c5c51a651b9e2268c908dcb115c66f46df832631b236bc27d16ad1b562358ce28d9b118466c41978962065a365c46119d51b1e0c88c42861712ac185421f843e02d235dc19113d51ae60de8a6c82d3119c0b4447b88c211ea183c2fd060d0c2617e830886cb118c1b243c187620f0223cc46108f118a6232862882db119c0b6416588ce05920b5c46702d5189e23286268c5f1194317436b88c60daa1b4c46306d10d9e23183668c7f1b1c31f463d8dbe18f2323c6df0c8d196637786588d231bbc34846798dde19e235bc6ef0dad0f8e37383e28d271b9c37240f98dfa03e218fc693063d1a7e34986d48d3b1a4c34e46498d761922241c6ed090518ee376863a8caf1bb432b44838d96120a32cc6cd09050f8e35b83e28c7f1ae41f1431f8d3e0c7a07cc65901f1001631f80048c7b18f4002447388c211ca6c5c12102cf119c0b34d89880a11d623084749b0f16446c2c10104ad18b6232862c981b170c6064c49831e3122629c19118a530ee0c78c3a98e706446394d8389860e52192c18f0649306e2368c1a834b06340d241a3831a068a189c2ff0625165e1db8596833f06340cf41a1831a06820cec18d033906ce0c781b2890311a424041af831e06ba0d6c18f035906ae0c781aa87a30ecc1e843cb87660f2a1e7c3b3079d0d7e181835e862b0bfc18a437b88d60dea195c301065507ce0c881f286fb11ac1be437988d60de21bfc46b06fd0e0623583808c7311b431c463188da18c231ac46d0c69095e0c9825697ff064c5ff463388da18ca31bc46d0c6d31ee2fe8c7a829f11bc0a7417588de05d26c0c32307f135fe0b2842d06c9301608f840508c204d46668c049afb106427f85ee9af7341c2ec4d7981e6020a6bbc4910a1135d6235832107f12d5e13b827f16ad1abe2d186ae9ae70424694c461053634a26b8c461052634a2641c5a319051abe1d8845705a61aba6b7c5990be135b625c850a8d5f184c08686ae9933118464c4d6b89c634da687c40b08ae343a641c45705a6320a23bc46108ed35a60a48cec8d8b118423b86c50d8e1ba46b24d67853a35962e185d89ac732dc0974d618292331a379c5c10bf6115c169859d0de6184a6afc2e519d13576233811d02cd336e0c68cda867f0cfc0414d5b820a32fa6acc6010bfe1282350c6e70d4134e669c85f09aab128464085c70bdd1a562998d548cd71a543354d57859e187a6aac52d0941354e22d8cfc9aa3177437086fb8dfa119437d86289a9f31f42ee4c8b99160f5c1ea8c149a9b170c2ee43bf87620efa1e4c3c9061a14fa6a5c10708aa167c6464d4988aa349a345c6710dce1a2c6914d478a2a341266bc41119ad35162fb84cf07f1320e0868c829a8717242f94d41821a057269fc45102921b2623386c88a8b06442a24d3d8966128269dc11d02650f361d9845d079934e62bd861c980f119c1738c069a6f170c14e85dc986711440a48467186634d635e866d8dfa19b4676c46719d930ce20184768d471bf43514137832230ca097c13707ae04ba699c2e51a4534c6217842302b9)) (q (ReplayFast.packedGroup 6 0x3e443f82850f191e161748d948efb17f416d82ed1c923312142c45b02fa25142b4828513821df44e28e330ce21a4c6758cc48efb340c14f877c850b116c0be8945030a20343c287871b520a144e28e330b8a0b9c33886750cbe1c14316854b1376041c14b8399025e018c4d2478d82fa25143c689c50292331c4e1478d938621fc0be8945191227043c5c40b023a052414f8c768efb0bb471c40f9800a03e4473471599f219ae08e814907fe042422a8d8d07821aac35988270cd6327c0b246ef9c6619d438282e70b8a364a07cc0f90e2a21f22d0c10908aa16843be8817191a19742fe86ee8e2b042422d8455023e33142cc8d388e270ffc084845b08aa0524603866f184a37ac662428588b60a12377c5990cce355a31ec167190a0f0218fc45b030a1c4c38a8813102e0a1620b8e6281f321f4084817d030a03e40f4c1e9050a36e44a64285823a3a0c6c841e98ba620542d08d0881f305f407c814d9286052e0a48cc7136d03e64da8c8913710016473800501f104c608382a514d903e64df887f00bb047c083829714d9001607c80051c6e239c02e887d063e04240bd8455076215a460486bd0d7e1b04612865f07820efc2cc830505b618f414286ef0efa1e3430e8461023e0a7c69485c502621ad44c0805b00c60c6c175814d0296269c1aa84bf07d21e2c0f4478d98121b0432f810905b6115435f8c2507821664099811b0c06054417582c902ea314c28d861c8f17180c0a882c902ea1b1e04a86c68efb364440946ef98121b0432f8cb88c7b302416d81090d82197c1778cb905f5168614f881280bb0174440831f938e047c2e18dc480bb302435f8c2500ba3024360865f0212047c5368293063e0a1416d854985da0bea18fcc09021229b435e8ca7104e0a7c67f894a850b36444ea414d85b6052c096c4b30c3903e600288e71c6e03e40bd89b108aa302435f8c25025a04341e0412d8b3221f40a68c090d7e309422a8109077e1b0432f86670d7a11841d8811f1a520c7c6788131130204b40ad414d85de31ea0a5c60305b6054417582c914ee187207cc9b11286302435e80f9194e209c67f8e5b0b92222207ccc090d7e199c22a8109023a34fc536815d05c20a4c4d440059c6e239c07c8285000a27044e1887f00bf047c2e18d20800b001444089c91b76271a002cc090d82197c002863d110d001660486bf184a001402ecd2d1109001660486c10cbe1afc61284550212343c1e083bf12961e2c3c685a102f6047c4098131072e017c031805d000a0364377400582960534002869d060d0a1614289bf138638dc6448d5f13890a1671b82851102221c6448d5f11110a1607c8e3711ce0a144e48e371912272c197c5fb0d5d0a161978c8908aa042464c86bf0cce0c7c0ad810908aa326435f8c25077e0f042cc86c10cbe1af423083b1023e34a45368131130204b6149812d01b20a1218fc14d029610bc084845519321afc61283bf05fa0f042cc86c10cbe1af465384610762047c6948a6d02622604149802b025a0a14031805d13561df400285c50c4e1ad42a4854b063d0a1640b828510150cbe22a810919321afc61283c10b320efc360865f0d7a11841d8817b023e29b40988d2905262604644812d129e2504142c5c5065e1ad207cce3711ce058c0c3828501f221fc0a48e85137d03e6067887d021203e44e48db9138d03e608e810908aa052469f8c9914da1af435f86c1104e199c612865f02ca056c1df8131010e00ac02480f90c7b36444e940f985fa04241d88d0f0f160a0407c863c850b239c142887f137e34fc64482e913890a164738e37050a2204651888693530b3c17d4285991226a408e8109139629b414982849d0b33b441386bd193126a60a48cc705ce34fc4e44285823a042422a83b108ce058c4e58d3f193229b469482850d7a1afc36089810d6a309432f83c1077e04c42cc832f025a26a2741c65b104e3972740c10b1a730a5c6464cb18bfa32c42e48c7b0c620bdc17a8d38872b12ec1ca4e7f834e07aa73ec297026539ee3498c0c9cf3023c0f94e77981239d66e386bc9ce71a2432d431980720c62738c3030891302e2ce8c0a9cdf02fc0b24e6d85c20bea735cc7d181132d61748cb49cd3113423a4e678ab60de2732c2c50c59340e2fe82f705f2340c31a4e638bfa172463d863105ee0bd46a185f70c4216ac2d284cb1c8539862fd85c51b7d357e2e28d5e9947328c6448888935325044d48ca31355397e1fb817498d3018c6344e5d85c632d272dccff11120bb467b4e598a46026c0f94e57823a042c14b8133191a196c2128827180d39563468cd10cea394e3808cfe9ca30b941464e4f807a0692726c5c10bb1392e24381f289fb13cc27e84a09c93188425d8cf71a8e18d2723c4bb0b71391625d8e438a2a1282720cc7d181938fe30482c69c7b27741834dfd817637f41b34e3b8a0a17da6fcc163030d336605d8164825b016c0968df919b138e61718bcc9c6f38dc43f8405137d38de1ff83fb110138d634e867e9c6705246034e318292059a717c32b07f138b60868b1e9c5716dc714c5a31c4f0434712c2d31639388e25a8c131c4312442da4e1f89820c4a70ec15d184211da70dc6e9197611da2c7c58f0b69386634985d89c2f356430d4e158d821a4c6b2c2991ac9384e35f86138cce1bdc309415d8292) (q (ReplayFast.packedGroup 6 0x1df4225891505c62f8248dc11f05ce39541468255058e051c60380850ce209ac70c46c5854e056c39489c5072a0a4c48d859d089e1b1248dc66d1235245623b86c10d26197c68d47298cda0aa43948918914f17146744729872a19b415482a71a560aa41538857089a0fec14987289147168c3734729823e26ea375c26505190e56336815b05520e5449046239c6a0c1a1cac66d02b60a9c429866d02b60aa41498623122a167c08586eb0c060b6c465811f05d6054464682c708960e5466246eb85262bec49146238cda056c153862312290e561ca86208c470a4c085811d0b3e271409986230dd6170c4e0466d941e229c394815b054e0a4c4e281491616228c696866d0d552c2e0a48b0a98ef0bb42fe86350aa618cc2e682a905b6205463b8a6d887234441648257003207ca507c72908a20a9c0ad88a7138a052469a8476850b047414248a7854e0aa45078d2b1ae2229a507c2a705521ca40ad8293115a283c50ac2e31a511ca650a82a705521ca4695815b0526047c53689fa942b1ca4453c2a705522262394c2f705f21ca2359c6b30c4636423e5c4e900d21924369472982b632a415482a7142a328c3e58d391146114439485b70e2a229a394c2a70b861cac394815b114627141498cf70b9e1734608861d08ee166463f4d3982b6328c69c89ee875b0dcc1d64d3985263426083880c98ef0aa440a8cf70872173c2e685fd0a6e18742dc84f9098616246848c770446079c078808f006602ba3e5c7cb020e00141688b1e8f970014432817b048e1f2a684c1b3002633ce12b82c699472854153815b19520aa414989c50b3e11540868d0b165a16fc67b85b6942b0a9c0ad8ca9138a0a4c50a811f03d219746128d2d023e041c5368b2105ca284a50ac8930b8627141498dc882b732a415482a705260be417b817d02b628546518cf308b6170c6848d0f10c934262e18107023e34e2679c5b719e6219443687151c4d33ce205811f03d2041c32e8c251a5a34244b54ca382b6052467989c90b6e328c38a8d57114f229c1698bec9aaf170c6874d39998a166468b4d218a6e1882679c15b19862274719866f184a34b44494cc38292328e2058b0b820e0b8c0424a1585260a9c1548ca905f20bdc0ad817d142a2314585860f0b3a16dc0908ca310b6285c48e4ca385ce2fca585c5c319862c2c42c885110b6116c1fe8ca31989330e2cc859f19e52c2e2058b0b08b633146618e571211330e22d840b0b862474651c6030c4212ec2dc8591058e051c6038e190ce12c2e4988e571235285614982a7055232a417c82f702b605f44e485b7120e167450a884711922bee08f8a178216328a50ac59d05c62fca4e4c45b102920c60a9825682b706140be8d2b02b6116c40a88311232215c49788cf023e0ffc2e282e70266395c58d89a59986196a418c8990c06047c30f86210b3212ec2dc85911062285c4b482e716362c2c1688261000a0b0c1098afa90631154646481599ee17f42e6861f1c8e18820adcd2b0b6e34e40ad8d211149056e4e48815142a25a4418845705a605246b180d902b5205640a89a49a7334ac48c8857102a24b2695cd2b1232042c42b4d2b820e043445245958b2a095a092c1270249056e0a4815b0cca19a4413865f02ca03540974d2982120ffc693c1490109348645c85a31c49343e1fe8dc899e733cc48d4d098b3a3892681c2ef0c6533fe22a811f1a4d33ae0a48d5c99ab14dc30e4ccb8216205265cc35f089132c633a868c99530a9c08a4ca388a632324eac31d13a91ac635883c0993f140c1d2835298ef14dc1134b3f967e07dc1018201156d2cfe63b8a9f040e2cfa642c1f7040a08045d14c7783f607e45524abf83ee080c55f4bf181f604a253bc041147b130c0d24a398a9a2fc24e2c4031389275e29b8222810b04740428d5c93ab018c6f249d3884611da4e7c62d195211d24e4c121023e21aa4e2c3fd0816228a4e1c4cf099a0fe24e0c5d9181a0ff4451412d896a04b23c8c791138233545dd49c184ca09a45b7479196ee1e445f646fb8df611d24dfc4bf043a06924ddc133199a11da4d7c5fb0b3a36c24d4c59d0bf635ec31449a7801207ca40ac453102904de10c8136934b285445c897b10820ffc08f80851cb922160478e4a902328e4527826114791e4e212842318291e461308bc68d1f1a3c3834759823e345a38ac59f0b3a229a389c32107360d5a2d0c39708f1001600289ae863f0c641a74285820e29b20f4c1071cf90016002887c829b048472e4005910a05f40c288e7000a20440a6817d12861c4c22d817d030a07a44a18149023a1c542d041e988b605f42e984171b521d6418f866b0b3234ac0f485f11a8613d42c087910f26385a0f4c2f705f231ec30e861f0f221e4c2998d58829b05340f489a502121154142881512990a160848455023a322414289d683d304240f449a593aa252c40982ed1836156c065894985c602e4577481182fa061440889490cd616644d28cf3139d26960a483ff19052216442887c8df71bec35e4885910a239a08cc1091631045608c800b022922164d8811f052e22124a2c2eb05f5221e08f8885821229b23acc94f0eb21d6c658487f883213fc1a74815823e0a12406c11f14d9202e60486bf184a34b23c6c29305f51e1e26881b2850b0a5c66540f99bde2602002c8e7000a) (ReplayFast.packedGroup 6 0x1e26211842f0d911d6e0c98191059504de04781368e4b1d04392875b1a7e1e2271ac03d1c6928de25c8a2f807a0682516ca37145e08045164a378406081c51b4e69838e080c4c04e658f261cda725c4b903be00dc0d041d983b2392a731c6490cf9397649688d112461e4c4984e5b8fae1fa43f687930fc928fe14d8d289477135c0d64a2b945628ec51f4a3589a206b2514c0530355289e51481b7037a289a514ca29038a28d2295c5130a55394602781ae948f013c0d54a3b837628ea515c1b5147e072c0e68a2b148e392e0278e4989a206ba723c43b08623482713c0f30b0d3896068804900cd380617282e3127d379e162862e9b73194c0504d738bf6322a6a3c04f09ae06ba67bc46b08da158a63dc56f18a3131c2744bbd88d611b42bd8562974314845d04bb587f639a25d0c4d70acd2e56323868296ff135c61d4b6d883a17da145c26f04e62db2144c28b07c20a22051c02f060e27740514b7d80522ff248bc4c7094e245c5b446078a2a135c2be860696d300b45fe403994fe0c5401c81ec96a30d1453f469d8d3a192a584c4910b4e304a536c03301c236e2443c88704e609745a8488796ba099c5da48758a2a14ea410c0e9075d2056208845d0b5a32f23c7c559064e0de23c0c0531a551dbe20083910df51dae01c84b706920c5239ec51b097e084c29f46df842200f405a46278426382a2fec295052e21d2272c1a905ca2dfa11ec42308a224242e0862682df17f467b85cf05b629b4410816f0c42187424584970dbe34420b7c2db102a11747128a6d10420bfc67b83e707e631ec2fe86350b9e05bc11e8815092e0b6c00b801d0606116c39e81770ac20bec0bf813f16d108f640a845d14da208417f800f092e008400e848b002e379c16d8cf70b9a0fcc1f385fd0c6a31ec29b857b1c4e15f469581f3016a06841a78b3f0f02095c11e878f09ca260239ec81508ba29b4410800f092e007424582db0e7a02d40028e2703e6068459f473d902a1174536882108b6112c16d8cf70b7e31ec29b82fb0526056c3d2873d0f6a09343b7473d8e7a1eb4397874b1ae61dca39ec4e30ed61cf44438722902b29b44108cf705fe125c16d83e718f62c2440a4b69818a0d541d7837a8d67102c22a81090d660f025a3c00d003602d2536c19105b6064c1614a67897a130430e49c9838e06fc0e78a66904317f416d8e47090e31ec31a8cf70b9a173c17d882102b62da45a389c90c3e18746088a6c96e72dcc5b7820315a12dce1008207155927262fe82db090e0bec0ad8cf70b9e0fcc1f3863518f612ec260862113922dcc157843502ee04fc1aa8b7d0ac20ebc1bd8a6d0446089c0478c51015d29b616d8cf70b9a17f45364b69825a32bc6a34b478b9e17345a3861d0a2a30447004b47898616e2566cacd174207dc5b44acd83f208045a34aa995522da41018acc9553081c1008aa8904311744104b7d8ab60ea42c4423d972a2df411e8bbc9c8f0b6c67b85fd0c6a341428a852118ee18820b7c57b18c9024e0b78093018938e600e800f016938de68886209c0312fc70081a09c6b12fc0d04c2787f6309a6f3c25505b634446f34e2785b638960ad82fa9bcf0b6c67b83e70bfa18d463d88150c4214546f3819110420bfc584c3cb05b633dc17d813d1611379e12a82db0585353e261819e9a8f04b42844b7385f605fc59dc15b055d208616d8cf707ce17f431a8c7b102a18844108d4696130f9c2fe845d1612208622e85b1104232f2584cb3b003a2c225a5cb4b03fa2dca5dbcaad04162dd25a9c1a917052cee22e85fd1a0a16c4712861a89c7100c2718d4f08ed2c3e58781fd03ee2d42587cb97040a2cea584c3e71c02386468280171bcd2bd65848b0f16a609dc57a4b0f84ea09cc5874b09976e2c2413f8b4e9c4b0f9c63f8cbd097a3862550c1fb03ee2a8268ac3fd1a29386600f80211a09385e55982031675382e25f819e9c0300340078d0482c3135c705415982b210940b04deb899a17426f3c11100460bfc1e54de5880611da6e4c3671b8b108423a47138a061c4a213c42707c536ee01f8db9811602ba6d8c08f015d36562c483730b0536460c7818d03cd35c602083d09ac7010402283ca9a73124c24b85609a5706cc2e784d70c71346e18683548f2704842e1840305ce1e4c683ce7508ed1476349865f0a390b5616a815e9953064c0c882c29947102c0994c69881631a228ec40b181a14740994c87881a116407f859117fe321a64fc4bb0b693236206845918ff32f463f8cbe990f16d426083ca81ff32fc65e80ff18ff010c0884c77886e10e41644b0b85ce399471946278bb2341c313458f9ab2163a57dcc7103650d761ae802295db07cc290851b0b0900ee01d803f0795283e6ac8620938b0b246f382c2938312cc0f3406f80e601bc01149bf807a26fa4ddc2e315d92476202847692371824643491789d21a7c33f491582921f8e69a8c088e53140c2c346c5981a31f464c40c38652030c1bd43959cd630320adc39502b61ca41498e008cdb01dc64f415b85ee1ca436285c3054e056c4e283950cda0a4c428811f122a1f8c48e860305b6054416382551ca21a343448cbb0dc211dc2ec844b1a3d1f8e36289150cda31dc0bd8917049e1f8a48ac66d054e056c1ca87290d8a214408f87450e8e170c4e282931192180c16d891b123a)))) (q (q (ReplayFast.packedGroup 6 0xe4c4f24f298b2216ea1edc2e907b539a60908f2887b7209c73483da9d7b02ec1c68f3d08f6109421083d302d2374c75e4efd812a3bf2354c3d70d5139a605c8e689e83109423c46a981761aa41b34365863a0d9279fc38d1b313cf61c684791b321af2361c0bf0d853cee0858c269e7314042fb4ec5844a3b1411043db994e209c17483db19692a961058aa49e6f172c2fb4f358d7a11e2656c14d195a11e2799c4b90c853cc630182c88c2b17ec30a4f2f8f122892796c3b9076e095a795c29b0dd9381670281ec9e4f01847934c158e0a247665d8675123a10946ae4789880a047417385c51a0e1e242128c149e53171460a4e85880a3a12708ce110e0930160328c049e4f0a6c09a4f25802e007418080c506f53c8e27a85f09b331a8c41380bb02d605a41ef8d989df304740b549d38806274a5ebc789023a100c2e08bd71df1174626985d089db13dc2764f21807a3bd2276c4ed094139c61da8e709e3f04ec0f54f1d889e31e26ffc503069d20be05f882e9bfb02ec6ff4dc5817637f41ef836886cb19cc41386a70d7a37141b24f1b9d461af2361c6310c66151c1708dc902d2109421684750d860d9a78cc42508e9372633988270d4e1af46e449d98a06276278bc0f10b110576167815c9e2b06545b04f138b860a7469143c182120f026a5c11d054a352a788c00d003e0442787c29f0a3a394a70dc4031cf90f8e1f186c09aa332fc1e8840f14fd1816302863293a71b844e986e8999b021469d8425199916f61e585bd197d17762e08d510bba108c70d4d518b823542786c0410339274e6538cbb13a53c2e0a48107010918b62b7862c9e130ba40b44d2382420b8c6914f07897a12ec65e4f0588063bdc36086931e051a2e09082e30d1633b2781c59d1ac91aa6354867702c93bfe77f86e89e031a4c2ea4eff99763bea358c52704163a22229c4530d611b2622786c89d0b113c74249d393a6356a77ec053018911fe01d80ae886f11fc2ad839d086a10dc1bc83f30c613be635e8ef918293bee2018ef69df3109423b4ef7889e11da62ec3cb18ba32fa673c3a50b110cee27084070d260cec1ee8ce68e2701e43894ef58422319a189c4bd062528462ce859f142137c620a8d4d87321202291c52306bd32562708d4c98af103462b46a1881a00ec767431f87320c8420a831f1929177e327864486771a4c35085df1be20cea23fc55b073a11fc2404ef380c6297a358c10b0d613bc60fb8b6e8c73173c31c4d8b85d236725ebc827194e2f5a669c11d010a362c1318cd29ddf123424e85b49ddb00f47534e21890a38825e4cbc904f22d7a775c48b093616d2774c1b3064e135c1c04ee789ae07aa772c1e3189207b2749c4930602125c1818e929a170ff46854ee381163b8602680c49c0701147014edf8082068a76ece5505ce0a3276dc07703d53b660208eac9daf022c06240719be601c40f64ed594fe3a5a769c11d1b7d3b460d581ad00ae31c2767c40d18ae16f46574ecd8dc23b2e6538c909d9308045ba4c13831a064411044fd83da13f46094ec784c62ee2609c1ed03c613446094d8f8686363a762c4bf03453b0e28d853a9d8312cc283848f0a753afe24384950b693af605d83649d773ac464f4eb9823a0a942e08d169d37013403d4bd98bf63a6a151c2a5054621ca5e9cbd30ade2f62748c1e51d2207b275bc11d19b12c3612d8b0c9d6b093c3e64e9b9d363672759c591185d3ac624484950a753abe14c89a89d5b12fc0d24ca185ce3282755c1211a2d3aa60f782c89d4f130c0d149a98b8226a2752c2e315dd3a8e413814c9ca719c47294ea1974e08045a64e9f85da306a680ccd11a0137ce6f981ec9af716646bd452f8a5e12826f9cdf300f937ee1aa8dfb06a530be26185b488db11b43048c2f05913a4602781b28793103c1e44e859a763336666891c9cd310bc0b44e1d800e00240624c95882a0e6464a4ca1823e04cc042865b085e32825ebcd5b085e35725e7c94f137a02ec40b4baf96c22f5c7348aca96972d2c10281f7175d1d165ee8b19077a2f3a036c04d006601fa035c7450e8e008a000c06b000201b22ebc5d707aa177a6f0c5cd04ad285e2d18a169bbf0ffc6f041e9823e07a26dac40b1b6936ae0908daa8bb7102c2ed4da985523a42648c5c51921309e2268c26851709dc1454d4d881635320aec45102b91b7e04786de9a87105c6a1419787fe377a0c4c189032d0c2e017830a99f71aac4138d5c995f1034742437f88b636a21bec45719f50d760868e1c86530dfc1be832906b918162e785cd0c0a32bc31a43778892025c1bb45db8b860a7c2ed46af990610bc3574e1d889a0fec70e47838f061e9a3d8c59f0b3a1ec2358c5a30d613a762e2876e8f071e8c29487829d371bfc37b86109d2f103422c8cbc873f0c0c24b830109260e7c74b4e9985fe126c24584130b6a32f274bc55f06f13a5657a8b1704b62bfa749c55f0701111e22386209393153c2a887bc8d73272435c8b35038a29e2748c50103d50afe15f84489d1f07dc1028b989d1b180c310463d88aa18f2745c79d070a1e52733c3a11ccd3a2656381fd1569399e18183011ccd21fe17f830110fd3a1e20883ca8c7b04340a4863c9d0b11641e54e83813e250a702c4f11c091bf61ff86fc9cfb11446834c8b8292322a73ac1491ae539ae23c8cad02d1) (q (ReplayFast.packedGroup 6 0xa5c6a9839d11ca118c474433b83060014206845b1faa15a4187833b0e82212c39f88ed1e1e1df4477430f8306116c00284691fa220542d683f100860be41878c230c390cee1c1840d0306116c7eb83991e7e26d414c877f10f605bc19d8e5311111dfe6348f0f0efd3f5e4da840d0306116c7eb477f8efe1df44d54fd790fa14760a481210a3a19c466c89ac929b060c4a64fd59a660012162c2c51f25308661081589b4304846d04f0f823a3c3a7e9cf1b1811368605c8da09e73048472a8f40929f105c79c494d82fa253c4a64fd199ae001218cc41719fa0e8c27f8cab08b217c41f9831899bb102466e446381760e2418e811d08c633d27c7cd63147938be0c7818d03c91bd622a86f4898305cc0654319869e3e3c26083189883310471746fd82921bf279fc021001e04447674dc589fe10745b683f30be20d3c1ab85ad0b560c621b2c0bb06ca3cfc6e24f2b8b9613ac2fb4e458b96171c7224c2987ee303c03c85f9185139162c48e450b0d186e08f8f2a87e311741d988150b5a335c2f88c7505fe12dc0218f1107e2172c2e3842d0942356430d4dd9806a376231cc02b0c713f3e20885f69f9b071c5c043d782ca1af41eb84749f970b8c4f54fc98bda1ae21e4cd750a150c3e1d988150b5a335c187861d085a14641e44f27880a07a26d9c405196b047c7934a67902a16b422e8a671b6532c608f8f2b196232d24f5c45705a627aa7e3cd23196205327e2c1ad1476136431b4fc38b8a3db2641c14919053f067058d4f0c39253e0be894e9f7f0e8c69949a393460e144d8461b8a32186a7dec4b71bd13eee2098cbc9f7307d46714fb783ea00dc0ce4fb58b8e095a7d9c7c9013e21327d8c6191d7e150a7d7c829013e24127d6c59d0fd53eae24a85429f5307d40594fa7823e14721b3c6770e0e19cc35380bb0a960d9a6b8c053019101160228d709f4b0b7c6904125824a0fe21b4c31d07120da27bec5511efa2ed2314cd310c5139067208de49f4717246ea4fa184622e1a1e0c45507813b4e2fd8ed29a9b11642068d4c9f3f00cc03e8f9d802202ba7cdc5051f1d3e663328667194e1afc31483d508ed3e5e05e86a29f2b172c2e38c109f2702e47844f9185d238c228fc43307f10b5604f82d486bf147c1af4d3b890a132c2dd85ee8f1b05246ae8d3b05c21e327c7c41906ad3cf61b985629dbf130c76f4639894a3cf2233c1510c120bc41644427835a28ec31c436b8ce61a9c3388467063a02fc213836a9a171154084859f054a342a4a7c2db0c0623040b7894f0b8a217c08f800508ba187c2cc85ad020e0a5c68b894a9d5316645e4462d994e18b25e4c45d198925ae36089698cbe07a2046c08d015d1ebe3d887ae812f025c0644819903225ec2d18968903316742cf896a814f277405347bf9032167c41147af8f5e168c3df408587fe04740a4810d13d60214138863c96273b445c346d796261b5c5e4416f85da05ba011c02318963aa26a0c4551a813e3620e82ad1c753e2e0a0813907f10836256820d16d13e262028ce89f0f0b945e64f8585d22f5a2fac48509a216ec2fa4f83852a348a7c0c5c717fd29465288ed117153b2e76586bc9b5f100c6d74f7f8b92376a318c5c90c613df635186bc9b3f047c6cf41ff97d22dbc0ff8ba69ef7116c7bcc5371eef180c16e86209eeb32ec3654f7388b2305c7674f71866a0c1a7b7c50f096a361c2c885091386103c2dc405780b206bc02b83f89edb05243454f6186923d827b5c011001201fa7b4c2131c953d9e008800900f53d962b6852a9cc700ac73180689ec702fc090816a9ec312dc2864cf5881233d2356c2ef02dd065e08586ad032d3b762e28edc9ebf3d7c139826717713d7e58c825b162109e67af82791602098c5aa427984f209845884f5f96de2c7c1338bba9ebb2a1c19b8be29eb70c8c1aa4f59803a003c0584f57896a17842da4f5580260064064481b8af20ce440d4f5180123d427a9c44d08a223fa7a8c0951d893d3e0a48f4d8b861a2a731ce6303113d2e22b89fc9cd7100c6d04c7d829239aa2eac2f102a2375460d83f70d4a05d2270c40309c211cc63e85d49e9300dc7a3c4b903450ee61dc83b3022d2b26024802501a201a2552cac91549397e1bb8e5e8f0334ac3c0812702e93d160c1800488f7100c23d46a38d46329c1b34f238b96171c2508c811e453d0e20e85f29d0f16ec74385b496d7071c5b440a5810e02925adcb5b037e2cc257bcaf704d62d7a564c2050402080c5674aa5959208245524ac99556081c5b54a8f951e08ec5644e2f98e238ba7a0c5c5051d27ae08389ea8dbb2cb45ee827316ed10b607e811088570ecc1db85ba86cf0da41b383dd085510861c686a90d7a3d0421043df82d605a41ef83e1085a10bc1b586dd0c5d371635e8dc497130b940d48b888c6318243184f3d866e0c1a78cc2131d5938467088c9096272c4c58b827b15ed3c0608682d1152d372622e85ad19892f6628d8c528263047409846fb88a211da2b9c44f080617046ce86fb17b21c042b98f009b8b05ac0b483d71e311aa635188271b890f4e3398dc90d4e0f4c1b4442188f211ec21086a89d7b113c23c4e57871a36666cc86bd1d79005600a801b018901b6070806c847b100c11e451d853e14726e6c40b1b9936361ff8e5687270ffc6c6436588020e4c05d836493cb) (ReplayFast.packedGroup 6 0x80c5b547a981ca36ea3d3c0e11dc50f061ff83c08f3f075c51a479d8b1a3d5a3cac4511e951c6e181871a8ed33a4c187439f873e0c3a291c21d1c69026e04d85228ebb399c18744fd9c0a13f23a3c29719a51cbe1c78dfc80e3001c038472d8816302a393c40519991c760908edc88db0554236471b9e4a0c3a38bc45b1a411a8622c86a08e17121424885cb09e23f3c2dd470988a2382216ac14905a9188e258862303110736384870b039a072c53c470b8e1229d40e78b808e1306ec0de81bf15011a8e35181b703762d6a351c6a303863f32351cb31039a2cd22cdc287169d158628d80b68abb12b45be43d3891235da1cac45118f90c3e1ca8743061e0f4c3ce85610aba166c0a487a10d961af441386a31e121f02351c7a10ba63bac36586bf0cce0bfc4058c1f05a617ec69887b308262d5a2cdc3d30e86166c36586bd104e35a41ca459b8aba05fc1ca856105da058c3ce801d002e031c38c80bb1d4915763ce83d3072a0c3c3a18561029215742cd8adf0f72331c3dd459b9cca1cb22aec79d07a60e5418787430ac215742e9891b07ce2ae22aec1490b36157439687e30e55166e5cf8adf0b361ee22aec55d0d451ace2288aa28d471d1c3d54561830a126c187848b07a6174c38485b316be0e543ce86a30ac21d0c1ca8149061e0f4c3ce8727023a1c5c66c86770f4e27243d487071b811a8e17f8caf020a1a8c393840b0d651c261ca8743061e0f4c0c182ff1d2e1ec438487270cd63ca2384c2ff1d2e1e7a359c7170e4e1e54210c38913a90c3e187839507a61e840b787930f510c3e0c2839502c610841e9879d003a005c06387431ef638e40b1860f061e1c2c35980bb15251ace22d8183198a39d438485990d66208a385c09f0e2d157614f8d1288430e541e9879d0aba1084385875d0e951c2e20181490df61af44138f0888430f4c1ca855d080605bc3ce87530df61af4413842102fe3d22210c55d072a05bc210879c8abb125c249816f0aba0b6c30183950e361c2c3dd845b030606143a9861f1cea1cdc38e85990cd61eca38dc7b508b6060c0c2861f1cea1cbc3a5871b0b3219ac3d6470b872a058c3ce800f0042007400b854b0f42060c0c28e75018e044c5788b2b01761c243858109104510863b4871d139210823b4c76907bd2b7e08e80bf1cd51d761c583de872b0e543ae87a08f4702f4575475d82fa1d721cac75d02ee0e521f4c5c3023e1ad21cac3d302a20bac1f48adf072a0fa63d1817b05d60f4c2e9801d002e03246d183e915712b7e24d80210f62180c16d8cf295730bfc007802102223bac1e7439587a61c9c3a3839507a51d1e36287468f471174738478d85b61872391c1831ce9158624b84930ac23a7a351c41505fe003c180801715ee0e8c1a88185030601ea1e9c6a307a61d72388c7230e210f4e1e981831cea1e7c3a183d3002e1a8c00e8185018e1e743c6818503061c24084800f004239d408980bf15bd1e3600783d30306008473a8113002e1a8c00e8185018e1e7405d8dff0e4d05a60a481688d870b9c2e28de71c650d9e1c783668d4705f41e9c3d30f4118c6007801d015d0f4e55c817b07a517263518f3487a71e94318875d0f3a1e8c1c5854f07be34e43d480bf0b9218dc17083d31ec518c655c87a50f3a3a64745878d0eba18c420083df0d8518c674c863107be1e6a3c6c75d1d321e542008e8b0f3a125c24986c30c4a159a361c7a90b921824361415d880a041c0ae878c95731e943ce8717157236242a3879d08421d726c4cd891b3218c43b34d89871a0f7c3ae4ab98f4a3dfc3d487a51b120bfc40a8f530e2e1e741c684790d7a2ae47cb4d898f4e05dc3ce87170e4e113c1c68d890d82197c793874287bf02fc2a882e907a60f7a7eac401114d36661c682e31b3135be2808d6e9fa30b847184f09817e3c227a4c6a90e6d39be66f86be8d5304740a48e6e87af11440a4838d01760f4c35483d69e7f095c166459b8b361eaa78ac40f1d2b117417f800f004204441e54b9f8e56166c3994b45973e08045a24769871a0e2c38d47238ed21c8a71dcba703fa2fa26ffc10915bd2d066578a771d2d2bde17f8301082a0e8c6ff476980c601843b44af588320aa471d426784ce2bd412f826915ed2ae62a8879c954f2ae45a081fb154d38267048e308f333c543a4845708aa3a523cbc2ff0f2e20543cc4f15889e3c52794c1850e2d3c56228844d00d53b361d1887e9d330e9443f4e9585fe1ee440a87aa80d70bfc0078021003a005c03588150ea139d617f800f004204446574e718c0611bc0a88e7096bf116474c426795ea3a5412e826716bd38de0ef8f489c2710146af4d6b85d239d221fc43f08760fe2618c4310866270a55cc20303ee2ae2223c439088d2c563018e36956b0b6c16c85408a5f14d42974aa385a632640838e1294cf130c79449cd85f6039c4a6c1731dc123a655181f71569220e44182ff1029239677b83d51b35220e2088a6690f7221c58a4787852a3c523bfcecd1ad51df60f1878703d91cfe0d98c308a3b14042c4433b861e058c4a6430f936e250c0c18005081a061422d830f0f8e0cec3be881286773c3c0b78816861f060c002840d08b60cec28e8883061e2734787816f13a114760c1845b1faa0cec39f8005081a0e7443e877d0a3a26d23bec1831b92001239fc84b11d6))) (q (ReplayFast.packedGroup 6 0x130c58a81f305ee002455d81a08727030c0c885850b1217fc29086a5025a31cc07a8e4b154a00143a0834d8b5212820aec2db02b90d060d08b728657392c2968191068202041da84ef0d2a0cac2d48005083e28b41fc43419c9613b41a68341076e16a41fc8a2d000905760bd839308a21014061819109d611744418cc50b32147c23b862f0d7a1afc36088270cce197c0ae462f8d8a252a28fc52d018604dc22e83b30c0607cc0048d391d5a28b2275c0c3072614b428f81f30012006408980051d5a13aa28fc137072513ae168810715f2080c54b439381860e4c72182db0c3a147c2c2852103e631cc00484ea8a3f0b6c30e83831bfe0b8458a8c3501e210a2275ca3d08532a9400243939c861e342288405072614842c2838312d611d21c9c39302f625621c9c5990212309c1c1858501861a942288109023e0e4c02d8e7901e9030e0c8853705be18742cc860302f63dec0b78f7703e210d4225845d12ce18f40618429171a2562214c40505be14dc30e859906c627dc71989690ce10d8e08e8d1307820a4c35582fb104e3f42061c53705be187431e890905be14dc08f861d0b32391c0618e811191030e30e85991c82047c1b185850b1217fc2b380c308520c04010874d0252147a214c59909d63634428436385ce166472085c5080a11841c183a108ea0c3c35e8827194e301c77c8429085e1ad4317854706c6160c275890e8c7b18f442d871f108e1e4c42b84eb0b120e0c1d083df109d18f631e88a910ca1cac3c988a509d616241c183a107be227a31ec59907f626b443782e3024218f24d6c86307f6166409082e70c79259e2cc89ad112a1664509896711962e3614b8cfe94271664480811d1f2219bc61283c113dd26b64b98a13116224940a482e319f60f024c8c9911272236c69488729347102c78545ff8b0a132c2c445a988ba17fc2d4861e84830c3c27689a3175a2fdc1208b8c9347268c4d64e51965e07e45994b79840207dc5bc4e4388ba38fe16d8e8c963b064c58e485192323e144284d5985d222c2430c3a110c12e8e2778d58957b03cc71b8588957714842bf8ee70acd29d653a8ab783f607e45684aaf88861e3c6ac4a7594ea081c55e8235155d29d65d2823516f129be5378ab703f629d255bca6f1746081c55d4a6f8412082c0fe8ab6816b006405a488794de07dc4434b5d96ba2d3271ac00d003e045a716c41d1e5632047918f4298b300dc7258a3d0be10f4622e83d0953307ec0fe8a9896eb3ab43584b5d83ee07f45ba4b3d83ee080c5604b0d8a2a15ec62c4afd9d1e2bf205ac00b01692bf659e81fd16b9221e53781fd15f921ee1028887161a21ea5cfcf5f173e2c02563c2051586096c5634e2580f214140f64c6b811e31aa704caad03f62d3201ac13b006a0442702c42d089113ae2758c808dbb03b4056427f8dba09fc13a8277160109fe58c827f16c1336e0598aca9973130c7274c17973607dc0fe81fb16c22f6c4df8aca95e7075466d4a6f960a08145794a5d94ba08141058a5894bb29bc1018a5c976f2edc102820315b10d166998459081a0ecc2348c1700fa37c41a28caf0c6f2e642168cb88a1332241768509187a173c31b4dff823a10143844dfd9e363bea064c04d019603240bb8f669bcf05441644dd78ac60dd418f4dc191c236ee2e28db78bf6367e0908dbe988b12446224595858616541644d9992720ba44cc44b5880635921aac4b506a9362624481a29aef0b8c49c4d7184fa359269ec2e51b5d1816304860491cb329c65d88e496ef096c12f8b769a7307cc72c8155089134560a48d1486ef0fb472f417586ee05d2690cdef1c8a17da309c4570c2533ce74b8cb318ad20be178882e99a701341b980e90bdd14ae2b5852a97fb12ac01783068d6f15ac35b45ef812a03220e4c4a703922ff22f3c64701b5165e2d285968bc310ac2f7451f8c3a18842f085e70a3d0d4620c835096ff07545bf4ccd897e086c3214c7d94da2a1a60fcaeb181708cc5c34bdf800e375a5cfcb6104ba2d525ccc0091b6d2e066178ed496d7168c37e475d86020c3c3ae82b10ab60e02229c3ff08a52d8e5e682f917c12c5e152810b0b3e2c5a5afc4b7096a32f25adc8270d7a1bea366c4510d992d5e61b84bf04412d3e12e8b1e966b103462e4b1d9e2209e254fc161170d270625f89c0950b2e140db81bf037a2d8c5ef8a85006e2a7a57fc1151c592bde138826f0dcd0ed62778191076e0ed428d8d3c95e30794351898095bf07940f68acf809e365a555c1d31ca12a8e0738e9a953f07747a341b9894e06e426484e8952b15fc1d64a8189960edc1da84b31c8529e602480d500d129d60fc8ace93ab07d40fe864315291ac63588e8903f62e624e4c9c90406082c0fd8b4893931b5c55581f715751b5e0fe8205153d121e53f8edf19790dd624284870abd0ac600b801d01890a2e14582b104cd0b0623583eb06ea1122145c6d705820a2c57c827516392536009801901890b0636b828b04da09c457f42bf85820afa06dc02501b601a2474c8e9040607ec59e482f82a238fa40dc0b9105d0c2619b83088fc7022c07283731ae1021622a80848f83037c40d47b581163d422b9c5fb0ae5177620185dc8c4700c431147b3804a3892210c40b1b3d102604a894c87131024210436587120d923d8c40d1ee51eb62558f708f57) (q (ReplayFast.packedGroup 6 0x3d1a055cc810c3902660e186a2806305fc018406f80de2ee45aa8275178d02064e48af0806300c404082df0a6e0894055861d088e275c3018f77059611746c18ea701e21472039c07304b22d3a039cbbb04de2c42018c2db006101be5bb8b6104d22f72027caa11c2d00c60378031007a3ab451e861c806300c404c808100de01cc027812d020203bc070858715c228ec1198e50820304b4040806f0062040411980e315c1040604c808100de01cc0278acd025a00c453481cf022614cc0808e5102060e944c1412d810202640378073009e00c41148e5101e2040e51d858682030cb46f4810103f22d94199833716ce03bc535410196860ccc19b8b4501de29a2018c081013201bc039804f022614cc566820103ee00c41968de9173a0ccc19b8b4501de29f2018c09900de01cc02781f704020204566856900620e942c38101038e129c067823315ca038453e8029018500c604c808100de01cc0278acd038e07dc10084a7022614cc2b480cf1bd22e7401880f10b0e28ec5bc80c314fa03841198ae4820328ec5bc40c3809613243e5404f9302030c0e381c5036e2a2c0278b8e81872dc40e781bf14e22ce4027c0ef009e365c2c340738132040c0ad85a900de330413c80b504ad01be04c808101862cfc08080050b5209b45ff812d163a2e643c885b107863a5403986170b1e08ac2c180fb09ae01bc0f340738186020459f8101013200142d48bff025a20443c883c31d2a16c458e845d0766188429688610d2a18dc003800b00e6079c638817b025108ae30b858f0b061354269843e825b02640618081167e04b4002826d055d04b65788103147626042c383a51af20c6c5b881cf14e1040604080c3167e026400285a90202040c5d782951301040e0f281ed009e365c713410185ee09e412b81031e61030e04c80c30986069401b8fc1000e30d453b81b5010215a4067860f05860bdc0f58d970b0e03ac0cf82530d021a44115812d15d608b4080412d85ae055c096422b965608bc583412d951e09645624101974a08ec57240c399c6187476c8fc10cda187404c83d102b617c40c2817b083e030c08080071d5904060408d970366161c26c83a10c06331421884330872310416581010251030e30e8fc1013207ac0398eac8133030c04c812d01022bcc7278a6f0af629d20cfcab7174e081c5604099818605ec0c6812d0c1e0cec002845d0b5208ac17d82e10e4a067c04c84ef0d2a1882115c1dd1f81030e12080c301020bdc115426d963a220a115ca3504550906061808103ae0bdc115c241171608ac5bd4241845208c45d440c38102030c59f860f06760bec0bd800505c21c9422e85a90386260412080e703b20cac1368b4d15c608fc59c426d868208b41368ba6868309b4575432b97362ba411f8b8283870cac18d81d9038606dc5c1432b96c2072c0dd8a7103b22ce2061c081018638e4076815d000a11742d4824113020ca618d8b61039629c218dc1c503862a0a120c12d09de078c0c78695141d030e04080c302bb3a840fc8ef08187030c2d4800481870574307833b018614b42bd8b4703fe04b404084a1099e134407186d5048107fe180830306f20c3a0aec61d0bd20abc721815a818703c4061411383fe32140fc82091691030e2c0808114de390c0024099831a2e8c0cf408182ba020416d818502f618740b78e3f08ba259a040c0c30102117418d408181020b6c17d82bb02f614b406181f3003200440948095001204dc0c28533063a06440898099068216042bd84ef0a0203d419484a11ed20cac2c68266868314b4061808103e6002404c80110a6606943be81e501e61aec2c3409985b604dc06180050a5a07cc004853306810206061852d0a660574149813703e60b6c301817b0022002400c8099030a0bdc1638c4f0c3e11740ad8005035606841c9838515521604061852d03e6002429982db0c06006404c82f7058e313c30f845d02b60684002813702ba05ec0c2801103560a4c1c98385012a03d404083b516750e4e6bb8990870b0e140df8ab104062cca1c2c201040e06fc54e431d86020c0c18783a107c50c6e71f852d0c060b6c18d415d85b6030c18e845d070a18741c9815d0b0604b400280f1154a3f041db85010b710576290815c8727030c2c286a518e603d455e842882bb05bc0bd83850c3a0c7422e815d032218f21c2c0c3063a11740028533026e0e140d28b72870b14b406189a6863b180c31080c30a5a0c6e0f980990032002431085330c3e2e640d28c4f058e0bdc5cf415d88c2030c0c8840502ba0b6c0bd811f072614cc296816f070a16643a188c51212125417385c5120a220c66488ff1afa0ec418e88fd07422abc30f84350f1e1a542cb825507c60f9418d85f30c7e0a4c346828c87c70f8c1bc438582de05740bd8385092b23143c9890887c71a9472c837a876b14b42998191110613fc43f80050b0e332457a862718e62aa21c2c16f02f60b6c0ae8191120a231448488831b1a23fa18ec461120a23c44848883070a0c742e28f5311fe11d41d883e287270b6c0ae8405018618742cc839307060e941d080f101e6239c1878aa5076a160c26f83b7092a1804310844b08ba11d436086930bb63cec4798919180a140446c44958c3a130c0c884a109de269c0d043b7892a269c51e43b58c3a30d4290816f0c3a) (ReplayFast.packedGroup 6 0x1c0c6e742d785ce2292063c31b018e0b5c288894705be25cc3b0875f020e04ac2e28603149e23645258b1f0b5211746e48bdf17e22ffc7d28f77198a25bc5dd896d182216641e18c71181a270c5c386e117ce0a1c31645118636031c083812b0c060b6c1758151058e236458f85a917fd107e1168aea85af183c19d812b05be23640be8107163e2f7c5f8840d02fa3c445ef82df0b52061473a8a4b08b611a43018cc51eee0f1c2988c1117c60d144e18a8717ce3d6c19b8950818f0c6c063841f136e25c416b8a20883f144418d80c7083e251c4b985fb08a608041d984110c520a4c1548939023e0b64371893905ca29147688a848dc70b84703870119a21bb2314c29705b22f2a20fc9ff0c52107c0bd880e883f0bac08382970dc60aa44c08061083e04ba371c2971f0d18a64ff82d785d60b6416b45118636031c4fe861313f5031e0be89610a2205f44b181850fea1b8c4a185fb08a608040c28459020e105c09586291be20b6458f8b9917be11fc0638ad101a62baa314c185020e04ac16c862900c6093c4a946e38bf6114c100818508b204ac67e86a100761b8c4a08e831de51b8e09585fb08a608040c2845919fa00ec3508d33073a041c3718b9917be031c16c8aeb0c52034456846e394ca036454d451182fa1b8c4bf897b0d5e08042068c190b82041c7d382e50a211b8e0be861312bd1abe2e08d0a8cbb0ffc3574629963e376454346138b3a041c30986e30cba3732288c6690e0218a218dc31b0a22259c47f8919923222024b3c31b0a22259c0bb894712e625bc2e088a90402180c22e8fa512da05fc12787f692cf0c6c288886711020b7c46c860308ba3e944acc8ab02f63ad2288c60f067614440c1891985be217e6e488d88a23183c19d818302fa0b7c437845b1ef63ddc434854d17d6158c5868df10a222f9a18dc31b10be22040bb894690bf0c6c0c1817d10bd24162d1859f1449227e22b8c788637227c16c831b11ff05dc4ad431b91620c6c43348f39c6e2a1a46ccaff0401232622b8c8e91530a64687489f913e0b640be818310d621b443784570b8a0b946cd8be1030a1bfc17b87c504961bdc127885d18f235bc434489f82fa060c436889f10dd229622b859d192d227e22b859d05ca325a08cc201022a04620bac46f02e913e60cd84f891272fac441ca9f15d521966d7893e90c33b445c1436b880e0daa428c1a70511213e04f8824906304f478f42dd85ba3ddc6548c1087a70f4c6f547b1881a116465e8cf314fe12dc0f346a19bb21ec201dc40d08b200ec0578b990d411b5e1738f38888f180c223452b894614aa2b0c20b0dad0c2625283088a6718242994215842a31aa0e4c0290391085e10b85608813039c20447ad80561eb23d5c4a70f55204601f8d8e8aaf155c2a9855b061e12822fac4910be91f2e5298a50812b02544e647918bd23dba1f4c40b07d11e3e25d8fb08d6f131c35b42d588ae0b523c6c459081a089c111808f08fd0246048847e8ebb1a247a0474381a6298a3a0c23315d51cae6718b408aab21046b088428a4b07c429243698aa20da2276c55503e213b22e4c38d0aa21722392c22d174d1c7e45c8d3f12f51c4e50f896f1ac228721bcc30106060de2384c6ef11551b5606c812e8d9b048420083910e111ad6161883105911a567aa814e8d230ecc7838c36847f08fc5c3466d8352261a186c30d079d18fe20d871281c307c4070463d8b96171c297462f9ac2226a310c5011851185e0d489988c0307c411245db8b8a2c2a2eac6ef0ff916c66b087ee88cb35843fb41e3831e06340f140cd8b8a119471981210199168616e8cd48b2f03c411344f9890a13e474842f19bb60bc41fb8da28a670bc40a882cc888f111c3ad40e184460384112452d84463bb4112451f86061d7227ec10d114513de29a84f90b110da605e8368858b0ba416244ef844207c427e44ed86b61492275c2e109a70b6417d44879b62088a23cc45f0ef90d3e1a783230acd118629a84f70b11117e0038f9c888b0b9456944438b8a1e1221fc443088a0b1a218c4350886187a214ccb5083f39cc30d43eb8be2171c2dd43e582921e12162c2c51b250ede1cb8cac876b11442d043b196e60e1609b815c84fb09bc13e8e4c86f30e0418743779d961b2a1a0ce450be10cae2288d6a86370bac16bc2e517c10b061cb8e10857f0b642ea4241813e0562115c2e31a4d080647f822b12b205dc449820100ba27ba115c8ff045627dc2e28149198e27d4120803102fe27c43c28892848308044f788ff045627dc3c989f30292331c4fa8e330cee1c1c41386bd02c63d4c41181870d9a0aac4ed822b13ee08044f7847919220e0c6e289f0845708044f7822b12b205bc4fa8c8913e63bec35e88271ad223fa115c2010d5a117c0fbc60903ed0806100817d12b1080610081831125080610088ff045627d40a480b9048109b62808d208483369466f866e8457060c449817d12b208ac4f88d530062276c411824113e60dfc1ce88ff13d2041c1c44241845627c46a989db0306224c22d80311046018c66285991b6908ae1278201830a208a0fbc15108de0bc46ed83771835070e11382211e0e3b0a04dc09b057d04b622c840d1c462d7c67941139ac6121c7538d50820712347778cf28203103475d8f0719e5025e02a83eb08920b0404b40e1807a))))) (q (q (q (ReplayFast.packedGroup 6 0xc1a295c34b19a62f9c2958bea8c0f073c368864718f601a453c8beb00962bac3038b868c4f0cb454380d90c722fa418283530c762e9c39e85030c4d18ee1148b87045a13440ea8c3b15d518e6017820b17fa2774054455995a203640178b6f16e607140c48e630cfa000c6dc407f81d201fa1b7c02f0ab2194434c836f17ce1294199830686df15ec7b4836e83b32dbc0c487ab036e2f9c0ec8b8681ef022406e80a317ce03dc288436195a200bc049847116de2dcc1b0867d0ca63134575855910422f922acc0dd01510d860c487ab036a06dc5f38b8709663392185cbe90956082c017809308e20ea41858aeb189a19543208f6517d615645558c0a861700dc0268d9503be01fa15dc1d31a8d03de26581df1ad9030617e8be5004a03640498471041612ac05486510c9a195434c86470cae190431c830b1eca2f9c5da8beb0d7a15fc41383a706c20dcc5758049010e08b40608ba7046608dc5c38be10f3e0aec5e58bbb0396062c3d9863b01ee357247fc00301b523de0e7822f174e146c19b84a518f61b3c36986790c921eac5648b6f15d6084c62940a386661294051409381262402479c4bd1bd1231e19c833517ce3ef45f148a9845a22960718aea906b084c42f46e584762faa357ca7f1eb9158e71b82268a9f2f8c19a88f0881315dc48143878a7e146c0ae4093830a024c480436f8a222e9a0bcc40904722f82049c7df012602cc56885630cd2034c5f28aeb009a0dbc1d1839d070e05e43724387816601f401b8b7311cd0dbe357860f0676094448140938fbe158c3348be501260e8c1ce836f15a229b47cf8aeb02f2231405d88fc86df19a45f28093073a158c04e80d315d601342f78ba7044a15f428840938cd22f942a7856301262b440c18f9e812719a45f2838701a62bac1b78563009a11f404e8a4b149e024c2248603106a05e477081ef16ae089241ac0d315d6013441a807c91271544568485f8dc62e9a2b1ca870ac62b4442f87de8a9f11f42a7485f81aa2bac04580af106b05f470e482b97ca19a43ef4563950e154606c87de8a9f37c437281f70ac6153c5f5890d0aa224aa40bc7e711ee018c42a40d1810e0344050480f94fe2f8a11fc23f15d51f861b9860a8f4702bc04787248f2b08d45c3454f8ac62fac2a6854e8e2b08bc5d3466981ba035c06f86688dcb1c54372424384862e9a3afc1bf036e06f45f388f316dd1c560658aeb0e1302e405f87e08dcb231c3eb80cb0f45153e495854f12251b8e114822d045e224a357c5410cc62fa21c3c38707562f92334caeb18fa2b42331c9030c27241c29488e68a2308bc5f5415f813e20aa063c0c702be04ac16b8107163e07d42888cc116e514465cc81f51db2300c0f98e3a88cb00cc6f944538bf6114a16bc2db02be0a5c16b80c702be0be4083812b03ea2c64288846516c114467998a770be111960fa820319822b2a16bc0c702be0b5c083829708ca14443898613081632844b84511943e25cc3c58a2088cb057c06382d7052e05ec06381f502be041c09584650a22027c17c8b1915962e646e54511906e370c41a4465943e184c51042d782560b5c08a810705f20a5c58c42d7852e0be40fa872b030a2d841018cda82bf14440bf815e84eb12247d5415f82be09d406381f50166213c334415f84ea0b5c063884f0cc611940af883688cb213c0af84648cc7144413a88fe88cb058c232415f8f2a05240af46298826338c7c78fba8a2309d444a42b782222e7a13ac0c70d5e060c13a818503ea02cc7d98ad1056e080408a810d0a210ade518841708d207d422c872b05f22ab4565825b158a2edc15b8f070cc509d631481f5030a02cc7d981f50e562b4455682f9159609d45db878f15b91abe0c181f5030a3ecc059866985b62b42288c1f51f66144232ec8970a52226a314c2010b6e04540868b2d0b461c5445c43c3865e21b20afc3c302bd14460598a9a85af14444ff40c7818e0b5c371865d0cd204ac35789c70c5226dc16d885e8d5f041c6e186af1d7226dc75482008cd318a419d465d823a05240b189cb0676041c32e86e5040219943348459030a209c32f88171b4a33745e78df113551b8e06382d7052e0b64316c2e30c5d18a617489ea86cf0a5c66142d785ae18a41b389cb018e358437189b7021a3724100436785ae18a406389ff0c5a05fc384875f1b920d9a3afc6ef1ac2286a384c36705560b645e5841d1e5605240b18dc90e12383c2808e2f0ebe2bac05c876188ca20da3afc2b1019618f46ca4709835a2e1c0dd8cc7132d18b6063862905ae27fc48c8d61115d0b5e31480c705ae272c4e382e7053222944db82db0c5d0b5e16b82010c52031c68a862d143d0b5e063862905ae1c2416c875f08ba180c7d282e90ec22f2c14c86ef14311d8617b8be08ebf1c240b187130532176c11a86d68e13287c14c82d902923d344cc82a717950b5e31480c711620b5c22e86031f4a1c2216bc8ad05ae22ba397c5c519221a3c7c146e382921c0c6e386651a6118a606386290c1e0cec0c182df10be1b8a381c2e71cd11b8e16f8183113a226417382990c5f2d8c2a5c2f7179502461d9809086cf152c1b3462d8292152c6a04629818e14440c1862e8a97371c3324511830622721f0c5c311510d9e0a4836687870f6c33243679a82080218dc3670a96336439783e10d4e) (q (ReplayFast.packedGroup 6 0xcc25f80870da606840458bea810f000c0168033012611c410980868117074c3ca402f805a000c0198f691c961dac5d381f5043a2f8c568808b17ca00bc196836f01ed022e050802d800600cc5b7808b17ca03045688b73005a028c5f1876b18862f9c19685790f56071c48b867d0cfe2fac329869f189a06e444140a396de00b433480030152194433d81d881172dbc0018033012611c40588ad116e600b4045832d06962f9c253864081172dbc0498003006602c4568802d16e6310c5f181d906c219f42be865317d63134575822f02f22e9a044c9030a9a2422001ca870066000c045808917ca028c068835305fe380c20783570646039405388e70a36067a072c83500650346543808b15a20224019855101ea03440728bd9033d03960448be5006603446308beb0ae22a1c001808b15a2028c31388eb13b22f8a068ca870006022c568808917ca028c01984bf031a084c3138ba717c60bfc701822f17d615ec26588750b523042051ca7f0a9d0226543808b15a2000c0198089065a02845f381cf01460e9439e819f01d9028e543800301162b4404480a117ce073c1968033097e028c3698beb11ee338c5f140a38066024c23881f5042603a45d380a315d5028601985810e7a12aa044ca8701162b4406c80250066000c25f8a7f17c603445f38f5d094a181c32880890da623dc5f5408983ea084c0508089174d0346019809308e2160439e83a7174e08bc5f581b106e6075411f40a7897e06341a685428117000c36f8ba70066087401e8dad083d000e54380331496293c5b781c50116033c053832d00062f940688ad116e6156415d8be30cfa0bfc25e87ab16d22f9c257834717da17e458f827904e6064c2c88bcb0bd2361c2dc89c3078a128412b81530a310346543808b014e000c1968b6f01a22f9c1a9803f01ca07d46bf815c81cb071401480e5039103460018033070a0cb45b781c50052292c527863b0d9e03445f182ff01ca2df42578bed0bf22c7c13c8273032616445e587910bd213cc6088eba81cb19f432486d881a3033c32b4003865a033c5b781c5005200cc0688ad116e615645f1834317ce129c3d586070cfa194400140d196de071401480e515d629e4322864b0cf21a7c0688be7094e072463d81f50c9a0572068cb6f038a20441218be303ea0622053c08b150e029c5f280c116e62b445b788f1019e07140148093072202a4329868504a50306019813710bd029e0458a8716de00a401980c115a22dcc0688be7014e1eaa068c033011603045b98ad1150e2dbc0e28029096616040538b69031212bc5f18bed0626308c6598b090016095c13c40c1819e2a1c5b781c511e603945f18aeb009203045f38f5d0caa07d473140c184860864392408b950e224c5438033012602cc0fa808b065a20ac5b78471070e2f9c18381c881172a1c019809301162f9433488c70fb9022e5438471070e12c45f3403380662b445f4820b01822f9420488e70b12089c71b803315a22fa410580c117ca239c11384090b1212e42c2808b019e2a1c07a802516fe02a45c38651037a1a6446a87ad0332140c18a8be28183022c06080f3150d03061c1808b019e00cc5688be904160344060832d0c722f8c1a18be7039e03b607580e915d503060198ad117d2030440740d195a200945f4820b16de071410680a78cfa194c06880eb15d5022e415808b150e00cc5688be9012611c4076822716a22f8c053830b075d03b60198ad117d2082c473408b912600ce04580ed011629b457580330f45022e1d686df007a2e9c454808b015d0eb65438be916de00a40e282050aba19f434d8649075a03c42b5832d0db329e445243ad950e2fa45b78205038a157433f869f0cfa192434d8029012611c40598223011e02bc01f8be30f5a2f941d68beb0db22f9c2ba8f5d037229e45c387e315d51b662bf8a95075e2bac1968a78875b2a1c10281c50aba19fc34f84ad046a08ec5c38aeb18922f9c7ae852a81df08a45c340b1806603bc1d68c6701622e9c045c08b083d0eb623880ef04322e9c1178beb0afa0eb420f46d38afa37d2367c4b317ca18ec6fa8beb0ae226ca32bc1c51cc60124452465596de129c5438049038a00a45f18f5d14f2398c325815d0d3e31ec326cc7317d5090e25985810a7e37d428d824317d518ee0e2857b0a062fac4c085df84321c52183c4a7038a00a433e867f0c921a7c53c8c7b15d60c1c5f544b196de129c54381c500520ebc2be8beb11e62f8c7ae8c7b0d9e1b4c33c8649031229e40fa815d17b22baa1c3cb6f0966160425881f5070d12c64088be3096211c42c083af065a07140148b7d0cfa192453c8aeb060e2fac1178137174d144601980ef1dea2e9c20f803d011603940588211174e08a45c387e30a2115ae5f48be5118e1eb453c8be315d63ef45f3858901c61f02295c56b18a10aee01286530c9223fc05040e9804a03442ef8a7880071924050800300d1021e5d3808715d603a4051c3070a21021e119822f170e0aec5f5402f95a22f9406e802f03ea067c725873d17ce161c05186a5010e2baa017c02f094a2f9c7b484ab8c762e9a053c32d09562ff410586390d3600bc05380d30db22f940448aeb0a562e9a320c7ab038e19f433f86530d3e313463d8aeb17d603a4183c57d075900be01780dd1c7a02a2053c02f014e) (ReplayFast.packedGroup 6 0x13440298069187601b602581d503ae3b92034cbeb04762baa029c00100a6075c17d82ed1619012e5c38087170e2a1c034806d17ce06f42b4804b000215f45f280df067208cc57580a304a608a43418ba70c8e04dc03f406d800215ec0434069970e021c5c3806d0e822a1c0de804b000201a45f380a3014a2f9406f85790672094c5ca8028814b08c40498f3c814707d435280a182ba02564df819e80d300042598509161900a600080db00d22b44014852316dd01fe06d8ad080db06d45438b87009600044e0806d17ca037c11a8beb00fe02545f381e70af20ce44df825315a2179c341409580022c34118809385da2f8203fc00103ea37d2036c0011382307c5c3806d1b2207ac1498087000214541b9830f1e7a3414304854b0c6501b600080870a2a0dcc6f6406799961ff202bc21317b100ce242803280a7392400b84d118ca12cc2858419031e14545408bbd1992015a019c48f0a8500b60158308804f129c01486da804b1374640400180022fa4029803300da06d40ea81d317ce2a1c2ba802700fe2b4410580d904a61a04327816115d6009406c8be904160292013cbe90066000403681d517ce128c029857503a62a1c0e881b517d60bec11d8aeb005a009c56880cf01d6082c1298be50d060ce4368852a8067014c000806d0066135c0338c6f05da182448d82fb1a560a9c0098bdf1bc209e2033c06716dd00ce0008beb0066024c11340338002014c5f5823b0065019e0da8be9040a12b42b4816115d62b3c0334093847208ec5f0802d15d501b60008a3b17d608ec0454067950e00a4050402d81c600b2029cba7000208bc5f5872502c22baa017c58d185d00b602981731dad009e0b98efc800300040da8be9170e00b40138ad100da2f9c251857504662bac033802f014501b65f48ad1041606d41198aeb00ce077c0ee8a8705f608d406c8beb09960bb463785690a0615fc1298be514fe1a0c5f18699066a2ff2033c22700d9009e5c3802704662bac0498b8700ce079a013cbe9004e15a42b6857717d62f9426580d0809b07d40f94027836a08cc575804d16de009c54381e10129028e54380d9004a030c19686ae81270844036c6a5010d01360718f20804f12b41028029046a1b6c5f580df17ca15fc013402f83b60252013c4cb0fc100065f48b87005e00045f381bf004e01b401b80931302028c11280b104662bac669804d17d60cb435b40b1837e2b445f4857517ca0374119880301ce2baa051cbe7037e26040178027037201b2049cb87005e00045f3802717d201b401b81f51c76082c0d0888515a101b60df8be916de08144c0822700cf08c41198be115d60bac3d34027837e2fa42ba87730ee2128c2648a8700ce01b44c0823517d6009c568822501b20094290823301862bac19c8f5d17ca131479e8d051235009e0df802680db2fa40fa8e3b04162b444428a2e80cf2a1c5f484a30aea2dbc0e282050052028c5f24001970e00045438e3700022a1c5f481b10ebe26045b78227036201b419683490c462f8a000c02f00061d7c5f4806700022f9411a8beb01ee0cb41a18be301262b4406c80b10d3a2ff2049c1b10ebe009e0dc89808003012c3af81b10aee037c4c9823504a62fac34180f70c8e024c19680690002009c6108c9880cf2fa40d8875f13022dbc11180670aba0cb433e869b046a2fac2658c3f096e2f8c3d68be501a31f843a04087846a2faa033c04b17d22dbc11180290aba19f4324823500d229e45f580df15d6132c3f08be4805f2fa42b480670ba6021c5f385890b06132425181bf0466139c575869f0d0e0344669802e81a306fc2648a87038a1b8c5d3807f0d4a2b440fa80d904a5021e5f484ff03621d7c4c08087150e158c036c06d0e81021e27f875f036215a411a8beb0afe2f9406f82530d0619ec34c855d0f5a203c5b7406797d203445f385890b0606fc03381790a222b441058981010e08920bcc1bf17d22dbc1028981010e088a033c0d117ce06fc5f484a3099216242b48a87038a019c0678ce714fe2f8c7ae817880cf15a40688be70b1213240df81c5150e012c1c18be9094629245268003038e2b4406c80250416201440080c304a6114420183310d0611d432386bd07d2019a0e3c03d04662bac0dc8de2838b2a1c5f484a316de081401481c913021b6c33f822701aa1a7c57584e90f523d72068cbe90ebe034454381c504662bac5f481b109963d845f18e3713022dbc1138623065a01b20e2cbe9036226042c2834b04662bac026806d006e089a068c1b1130215a4025823517d615fc5f280df04a61a0c33d855d16de03440498ad10373084401741b183ea082c1028ad1146e2dba0c4c0371d4d05e601580c28163012c05841259b0e0fe207bc4b9187d034e0698c5a81eb103408940ef90b6018c47d40ed8b4e31d2074c4911a75039638585f081a711bc09240d1899612e428640c188ca07b2058c02500d102a670183431a65029e0538a5b01a62982053c0d501b22a42051c0df0db5028606a86da81270cb434c864717fa036c5f1834317c9022e5148aea80ff0844639404d809a01fa043ccd30e8100ce3638aea805f08a45d3402d81de2e9a001c003006600b425f8037010e2f94334802f0116068403b87de81170394016402f810e2f940178be7005a29fc5f1833311e1021e001802d006e))) (q (ReplayFast.packedGroup 6 0x8601082ff102a045a02ec5cb1b0100160bb805d0009039e1778d030c6a156c34a8de101cd073e1f385cd18b9072e13d8b0083932bdc58c41c79bde140474884c3034a316400381c5836636a20e0c19b094106860f7859481f30b4412040e78a660afc417400585d60014356860902f6039c0d080f9105e119c0e08d030c6a0bc46f0855b002617ba0e0cf05116903e60bd800505d63e8c07c81a10d5a0b641238160834300141758fa3113103e635680f881cf00141758fa30d5a05ec44c8f0501cd058678289b681f31f4c78287d0800b001407c889908061b2c35f86c1184a1a4c696820108ba33e46b240f9800a03e445e8f05117503e6002889b1a3a2262002c2eb02a203e416d8dc90c06080408a82c911b2043416886e70b3209ec002861d1602168439e40f985d605ec07c8161059e0bec15481a082c305ec23887d302c2091c4db40f985a607040e2889708e2058407c889c82c30bac16c82fb0552058207cc2d305d6071c17280bb17c22d8c44f82f9052a166407c41c782f6027c0598444838b0ed435e8ca7192222720e0c17b0f9106f636585991c2906e61728a3881ef3b440d683b301ed06c616988bc80ef141403b8f9b064a3b6a0d0c87704961f4a0c0ca3b146a160a0bcc1a905ca2e2a0b9c29d09c905b617782fa82c300045238b8704622f82072c4f101c90406105810082970ab471240f588b203d2054c0a914fd04de30684ec81db171c076413580521c5a096cc1309dd049e1dc863682070aa413640c38382030a080c9d50ac103f62e58d4481ef172c2fa40ef855a188204bc3ef012d03ae3858e2081cf093c3e940e3945206ac0938da281bf0a6c5c140d1835a026205fcb3d1c1102ee37888e50df102c61fd8d5e814b34bc77b40a385362d4a040c1fb176101fe207830c80db2b2c1058bda805301b4644818505b6060c036802908d201fc1d98d33081a116417c82f50c120244319863507e6173459a8bdf01460e641b9836d1dd204040968b8108920b6415c808081472e641d983ab06be112407e8c7f006a30ac1aa85b480ff05f403f82cf040202940688a0516d62262014c183017e01b405180b1086e0c3c05d8028817f01b417a8fa2805301fc10080bf00da028c058817d059e034401482d910f903464318ccb12c102ee2068459030a02ea05fc1850ba601b403f80a3016205f421b830f014a0804206845901773efc350810305f20bd4302848509122d7c5c081ed035a0b6457840a587fa02946a58c83113502962e980bb10c5028e0368c8900da01fc06880df014a0b8c21b89ed017e0524090816d0cde199c7e582d50145037e16d806d00fe246c74f83ed0b7e151c06f8183029210dc44d8891017e0b8c090816d0cde0dac3338c2511160b5469681851f7e208a06fc5530c1207d4234812b1a9608046998459030a1cac7df803b0afa34e44e440d185b605f44af829901a2060c43140d180da07d474f855312360fb43048469025602ec1008459030a1cac7df803b05f234e447440bb82560eec2db811516762c5a051c899030220a2014c149086e1bf401485990dea0a4c3328d43104e1aa44f6407f830a01b403f80a305b2322447640a380fe028c058c60f05be0cea051c06d02fa01fc16c82ed0532028c2a0866305f22f6a051c8c1086e1c240658ea48127365c0f5407f848e1f7a036c06d121201b40518183109a01fc12882d911cd01fe03f80b105b6060c067809302fa233440b811d1bbe0804350803b05b21504475872b14b901fe058809302fa23c44628063023a377c1008d33073a01fc47e409380da024c0c1884c812701b40498903030a1f7c16782db120e02ec47e8df108b2034410040bb920e05f446282cf071e02ec18d8df7084a1bc416c86130c29024e04982f90631037670f8c6d0be1019614d80650c3639cc09a40db8e86297a068c4531211024e0368093014706143ef409380da024c16d817d0306034449688cf05b2215c69980cf016623b43958faf01460e8c1ce88f90d42243c031838908c609cc52c40d1812602c417c8183019e2134152859d05b22f74059872b11ce1e3c5db40b185b6241a051c60f0145029616d8a048127060c04940a38a82198c56c409380da0b6c4848201059e21342298906804f03bc013408b86d2374c7844087829626aa03fc29708c501b62388069859e0b5a02bc3e71235014e5ba88e880971a9c1b44049881a3e9a014c11d029211540848cb719e1009e2ce8db480070b9c7574001950e00040018027039e072c5f3857b17d608e43174027804e012c04580270006012c54386e501aa01242b480010afa15ec5f28be7067200a4324868504a608b40fa86bb174d009e543800100ae2fac01380cf01b22b442ef80b2804f015c5f58053036a000c2b48a87000201b40138be680af014c0b0804a80a7000c0258a8715d61b9457580d500a62f9c0da8569000215f45f28339083e2e9c09b8ad115921924342825303ea1aea029c0010af61b92001ca8700a62f9c0e7804b000201a40b08beb0ade000c5f28339045e2e9c5ec8057026e07d45b7891715a1000e0258069150e014c5f3800300fe033c06c8ad10f520ebc6fd841b081e236203fc00102c22fac2b781cf004f08bc5d38bd900ae07d40138b6e80d32bac3728aeb0096000428a84d7046e024c2af40538096) (q (ReplayFast.packedGroup 6 0xd202bc15b01fe11743018fa502de015c14282a705520a4c0d882eb12de054c06341b182b603fc22e86031f4a05bc02b8285054e0aa416c82930362286450f896f115a32442e282e502a2047c3808d01058d06c607f816f050a031c0ad845d0c063e9402b82a70526170c0a9817b0362041c17785990eb106c675a88aa82a7170c433897312da047c1728c910e021a4c66886eb181903fe17b82d900ae0a14153815b05520a4c0a98c87058607c401780c705a605f44bd886d020e05f42e1827912fd00be2068ab908b20b64654860901fe375401781b11a09054e14282a705520a4c0a980c705a628844578a1d0b86041c13cc2e503cf047c21089a51a2d054e153815b0c12054c18380e782f6039a0a9c15300ae0a1416c860905520a4c0f3896f143a05443c082d31f4218ba0f3c05f13f9054e02b8285054e2564433405785ee015c301815b08ba058c1d982a705b20c24234840d1cea061401ac0ff0b523ddc16e86b50a62084c18582c704f2054c5ef803517e22bec4e181e68617103423483b3189e361c0098c7113860d140f3430982b6015c22e86031f4a05bc0a4828505520a4c185810705de16641848a190886287a185c15b00ae11743018fa502de0a1415382d791561bbc458405785ee015a0b2c8bd0fa6223404588a080af056c153816300ae0c1c0a482850552031c169812105ae11640c28c8719fa34cc1ce803b0d42206c0658a9314c62b9c0b280d904ca19c43e98e7b10810b5e169814905ad0c1e16c8ca90a3e18141838535033606143c641b188b20614783878c80af052414282a702b60aa416c829300ae031c16982d7030a321c21f81b1020e0c2c512844314450c2e20684690242058c1d985c319463aac32d8599104e323462b8da5002603ec4a6881b15f630746ec87b0836306c437788b485af288450e88af05ce1714205874680af0a14153815b05520b64149805708b20b5c661830c80af0a140ad83b3054e0aa416c829308da015c2cc830b081a06146ea802f03850c2e16b830b061b3f2c50e430b820e0c2608e85c31a2d0b5e45782d30c59015e30482a700ae056a142c2d7054e0aa41498305054e0aa41498284860f147c183428582920a1469a86cb11310c1e30284f70a6a066c2cb8186860b001468482f190da3c14435405780ae03fa16bc2a702b60aa422e816f0c063e9416b810d800a04343658c9910d5043600286bd0d82329c32f8f2702190bbe5e4815a81ff03fc6008c7e85af056c22e86031f4a05bc15382a919de100c20288b305ab1bbc45d41c388fe070a167cd1118ee313c0f7800b015e045c25d826c857f30e476f8ea70796002c6278d10821f104c688803f079e043c5ff8eb1022d00fe15f8311007e09b215fc0af022e12f413642bb882630e47dd83cf1a22043c6c48bfe811b31dc2098fbb197e30e402189c5011a088215cc2b10ed1088e16c82b90a92134c17081490d92088a15cc07701f30b642a44077800a11c40c382b9029203e41958f0505c601dc45d42b9829203e419588b7049a21e2156c149198e281a13dc1a905c62e2a03fc50f0a12121403f422382920cac39a8ced0e6e209c35e8efb1d7a3bdc45d83830802088c4474271853e2622011cca9004501fe2848c6300fd09b6110822703e214ea03bc14908a21b241958ced116e209c35e84731d7a223c1c1807684a335844dc422f80f239fa07cce6f193101d610083fb08a201d423b86bf184a03e413682511a5a0fec2288477045e1af2136c20107f6114423b86bf184a03e4696800512bd094e35e882702d109460b780e0845f0f6c50341d7858225f2086c22f10dd03e6070820101f20b6c128841d055604340eb4169817205a2128c471000a01d4067818683af08343738e3503ae003c010423f9e863e5430e420d8dce2c641388b1e81f30834070816f00ea0014228823f12b90386002820100ea0434128825301c203e42db80cf04da0bb474f85470ab60f5c065881b141a167c4dd426d821a0fec22884770dce1af41ed890481f3206437340e184020fec03a8da104a600143b1876504a208040868075019e0fec228847108ee1b9c0c386bf0b3210741558e0d0cce3cac2f985f101f2171c27a89b70a5e128416c80e084a713f41004251841a0804228810d00ea13f43738005103232240e44247800a114412081c8848725fc0ee896484833c6c23b423f8582258a11dc9570582254a11cc39b044508c66af8978839325dc160897e80eb080403a81c9047208ec0b783fb101608c211dc00510161fea11cc1c900ea08043df8c928393072403a8201000a11c4086835d0dce2bdc2cc8265030e0aac7a18b191f022ee20efcd071089072600287f500eb080448a8201000a01d41f0895e80eb08046448075006205fc11c407582fe045403a82db0402043446c81c905260aa4002880d10d2093442e407599120804002823912c6001422881df12ee04342e283fb0a9a0b9464889cf0dfe0e0c1c58391184a25944aa83bf00ea0c84182835084730fec0028451047211dc4b583c28473001408688a312fd08c673e8842845f32444344223995613fc1a0421d9a0e20fa106c9150401078614f880c838314bc09b81c081df03bc7c640f9821a03e20efc3fb065d02f61c680bd1ef9077605e85c883b3270c35c41d78b32349208bc487044d) (ReplayFast.packedGroup 6 0xd66448293049600d2197c1ad146a3b4424285cb0bc10cb60088183005d0c9654480d915a50c862c086b8859f1ffc3fe82cf0ff50c6e424824d10a90c5615d87d8832f0ffc0ef8061032d0c4e42a88470e5e216a01ac7d5006a1f4a0d0c7cf107a029441f415582aa0682062c7b501890c2622082c6834300640d042898496093441941ab835a06ac248801304ad08f6052897c821f092c3fd4035847a1f12008c309051200d40088027018e0b4c4cb824b02f6043a186c30d018d0c2601a82890022009c0bb828d90a6249449180a511b50a2601a800502ee009c1498289051a238442c811f0dda1a343308db302f61faa146c02702ee0bac00280e31c260a3215dc24d0fcd0a360bc8848851300d400280111262009c00288e3000a05dc42d84051dee1b0432f8db302f61fb2031cf05125d00d60088027006a0a240a3829300c50a2601a8011004e0a4c46d88cb124608f44924035806a004401382d905120a347008293061224fc49e8e1310b90a3614480e1051a104401a802705b203841d9829305760904684886c857706a4189428d806a00ba144c0350022009c16c829304c7033413188d3108e0294468426384c624c43c4885884c708f442d81a905c63a14317891d04c61a3414440a58c360b943478e06806b00440138293055600d403f8063057501fe03f88da806b0a4c16c802700220aac01a80a51c020a34317828506561e4c4ce428585a62682052c29305b2009c00882ab006a0904142896103520b9470387010e0a334465d80a486270b4c5278b12850b25fc0d482d3170e291c000424182921a2c6b483d516b500d61208035119e234c4688403050909067008240806b0c4c11e892d02fe00d2189c931125e16742018f13188e359a188c2d3115d0c361698a2086171cbc48f43099a7e18bc169887685df342443742cf8c360b9466887011b39056e496893102b6234215dc1cf132d0a362b2893f1a3a24f2120c8e311be238420189a8847b17ec64e85c50e02334469141f785a624f2066c8e310921e2445f4063818e018c0638f6d05a60f541ee83d9019a28820f7c86905821f120f3c40b085101fe03f892083bf1fac498842910b1073e16980c681ff170407f415b9f0a21620a3c9991272236c6b08996821f0b4c41b407f9196248c0a3892519a21c046c5403f8482077a01ac403006a234c6af88d0806b170c20180350d821a4c2ec8fc71f5900d620184771df610942118703126100460138c8900fe3224013801102fe0aba008c03505da37542e685cf05b232a464480270022147c297803f030d004616c802705da32246ea803507ce0abc01186090022043a01acc89004e0abc0bf8c890b6e009c157820105da37542df803505b20a4c09e815b00ea237c3f48fc7119d06e64ca800511bd056e4908e291439036e06d815a80230074008402388260afc15d40118022002400c8022821f070c167810e82b7265413d896e81b7080403a844d0fd2249c1db88ce806b009c01a829301b5051e78988ca81b70bb46ea8c890b6e036c50882ed0c12109c3368b9281b716fc68c82008113113427140359912009c01a807f82ee0aba031c2d312e1015e43988db00be265a01ac03505b20bb46548c89004e015c28f86051baa14d40bf803f827a073c6888de1001600fc08b405785da182401380350826322416c817f027e04f431a8dd500fe0fcc2e785cd039e1ad421a8d1103e2182c6f0894d1c320dec68d83ae807f3a9c15d4035991200be157802785b2056c15383b3007e11a42068459030a0bdc01386031cea05f401a4027807e0bdc0ad818500ae0a9c15482d9190e0b0c0f8802f02fa009c49788cf125a215c3f485c51da5009e2e18d33030a1164206814719fa0e7401d86a10196009c04480e71e1e036c03188c2804f24c442d80270fd9051e2e181470fda05d6127892a828f02240738fa71e1e1c0464888cc81cf211c6db885881131f5c78787c2807f015c0ad83b305520b64149814702a20bac01f845d02de180c7d282c705de16646c3817501ce022449781b9124d02262e1808881cf24940dc891e8113100c2ec86e9197611dc044823c807f051c02b82a7055200fc073892f125a215c709892081cf051c153803f00ae0a4c073892510a6248c205828481ff3bfc39640e785260a9c02b8147007e03fc2e1840305d63c1449882e513a62d8c6b881e6807f0bac0ad82d90c1220bc23381ef03e207dc073817b1a060f9c2e68de11c322ffc0cd803f059e0f3a073c60901cd051e02b82a70552051c0b78279028e056c22e86031f4a05bc02b82a70526170c1468925123e214c2058cc51af63242146c16f00ae12520a3c057054e0aa40a3828c860f3cbc45c428d84f20a4c12a8847119623444698405050b0b944d44279925e233c42b8789124109560d8840302d61e2478289308363249442989af124505ae42d800310b1051e0a380571189051e02b82a9028e248415482a700ae215c16c811d080a0a4c4968e851dee0b8c35e862f104e1a24131816b04660a220a3c60905da015c15382d9052606c413c840b023a248c2e182e31e061b844138689051a0954163814719d909e602b82a710a506c607f82d908060b8c48e862f0e4e1ba46b840ff9e0a216202bc15b07660a9c16c80ff08ba180c02b8469081a39d40c2817d05ee)))) (q (q (ReplayFast.packedGroup 6 0x48e0bb811304961f5c3f685c51caa3e0a08ec44f058101ae03588ce823700440b641138022152206dc7d70fd61f943f687e705d2305431540d3900e16c440440cb8faa1f146b087d281930014008885d044621da062c2e505c625ca05ec1ef10dd02ae12f8f1c81131fb449288d3011224aa04bcf6b1dc102363f4892d1242249c044c44f076d01ae49787e91b7624b202ec0a5108501660008b87036e06fc5b78e3717cd0156202840b1241010e1d9841108ba16b440a8cd70b523a54021405185be183c100806b0766104422e85ad102a335c2d480438c3e187463f8f110086304421d8c2301f6017201ac403023a3592017c3fd1905009e00d800d015e304a012c5810f19008e3f587ed014a1f0a00ac397120500460448011002a05bc0138293004a00bc6e4817b030a008a012c089004a166400a8011052600bc0c28dc9040205ec018816f00a201d402a8cff0069015602c8d13078225cc35581a9023e1d72028c31300aa047c0288c08805f00bc044c17f0029009617b802480b30934455405591960c2c49240258022331422e8015030a05fc0bd816f004e0a4c012802280a30ffc360865f021604ca012c02705b200446628d11002a00c40d5817f08ba045430e8c7704260804225818502f6014403a802502122c040db8b0280a30a4c18d811f021637440e58b1e806b356443340238726008c066402584f6219a011c20100ea24e44398d991a5100560088603004e0b6400a85371f4a1684012800b189e344417582d9004e004400a85370b420094007800b000e14b40f886031f4a10cc2238e471ef6008c15580ab0bd217ac2f181290bfe01742c183f906e20ea2012cea7022d008e0088603002a3e9416c85370b42117401182f71a21008e6278d830016045a00ac0110c0605bc0138015004600940a8817d006a015404b4035804a004402882d905d6180c0a882c708de005401380590bd6178c01a405982fa05bc66280558896011c3ec88e311ba0b0446d402580a200440b782b90049014616c802700461ed400a801102de0a4c15781771c3a3804770862f015e0bdc1928ad3027a1f640ab8b2080470054008860302de009c16c802302ee0544175817d1b46053c15782c707ea37246c38257040210c46228381008e1f6447188db017a235a023c005130d008e008816f0ed2005401382d90046009617b8015004e0aac0088dc9040205bc30182d9052632a40c3846908b60dfc20b8cc51eee16642d585e90bc614c46aa8025006a0b1c22083f90236011c6a48870808f22fc4248d8d11c500d67968124804b0c8c19383aa8047180c0b782f7055e008c0d68059035613641638441087a3e2a011ce0115de08cc5c540158022180c01382d9006a28a400a846f02ee054417582af05920b1c6e48f2d022a05c401180250016095c62784890922164c30e821304321ae419e8046804b009c01a801502ee0bac15780110c060b640a882c702e2008c796875b05921ed451480af004a014429c82130d7217a42f685e5198a30c41e440518c3a3a9c11340259e5a11bc514830f0d2a17bc12b80550912164c0d18fc901a5008e79680831546032420c8d7500163ed200ac2d9004e00d43da8a29002205bc70e80c5057201540578ec503e2008c1558187002a116c1bf8cc51a1a17a42f18024804728a4770805500a2032c235894d05ee0abc0c1816f0046022462283750b72095c6888cc480470ecc209802307f20f4c35c4035806a05f4046824b057502360028288806b0bdc008816f0ed2180c01382d9195200d46e482ab030e11a422d837f082e33147bb85ab0bd216942f185311aaa1ad410980db0d7202346eb808281b706ac1848ed0811b1ae419f84dc806b0044301816f004e0b6414982af0306036c16186b503561644622808d0069036e0088027055e05bc30182d901b633dc51d8c4506ea17446378c3d09aa044c16384411f15044e79682570016048c0d183f902861ae206dc027055e00440b787690c060b6406d8d11058e110421e81130826008c76885a9027204fc0ec82dc823b3dd437441138022180c16c80db058e10f42208027055e060c0b781411da2022206dc011004e0abc0c1816f05b23cb40d5813f027a022401183cd144e1e4435c4089852600d610080db1aae02242e18b89006902262e180351a32153448f4035924a02244954011806a05f400840e98efe068201ac011030a00d2053c201022a38aa033c2d310d900d60088469004e0b6414982f703060cb4644841702aa0cbc01a8e0100ce044c0cb84591a66077c0e180e9073a11fc041811d019607dc05341c3882e0b640e1411d823a33ac338865f19ea3f2c4c241df900e27ac3f74197840204540848d2903ee2c6a089c027065a322401a88e30fb2370445f40679c02212443c885d10ee17ec16986c3046a2e1201ac027002211a41968417065e32240c182f7052600d40cb80e90106044c100811503be0424033806114c9077e08f81de8227009c16c811283bf0ffc50b81de832f00d40138011065a105c16c82f71912060c14981c30402065c12580668387055422c81c318720afc65e406782120ffc1158066832f065c18a411388b234cc08983210f1900d60088183006a0cb2074c41719120b646548cfd1d9a0e8c27f845918ee3294230858703e218f418f80e90acd) (q (ReplayFast.packedGroup 6 0x1ac01384f9004a02740318199012e103422c8013157234cc7108ebf0b1e0e7409385bc80e3160c1128f9f08be024a031c0110046000c014854900d613e4012809d0246015423481e51d222b7c0f6807100fa136426d80eb0b0e36f46ee806308fa0e74100809b14ae29541de8a32813b33f420a83a308b21ca42c4831f15be1454701834e804b000c014806b02460154008802308d2140c012809d07661164699839d0b0200ec04d8224813b0c5c08a85b70402168c046c74517da09bc5964025800601ac014808d004a34ca046c0030052048c02a80110b6e045414540899f3e11e203ec0c1044101ae035800302fa0154008802900461524044809d033202340098e2100fa2f7c767409d813a022403580550022008c74881ed00e203ac6de828a811301ac001817d00aa004401480230a92388c044819b0a0e1334267806301190226035800300aa00a401180111d82022411380071f3e1df2035c00302fa0044014854908e2025c22c809d1be213040e7806b118a1c2414c8ae8811b0234100409d8006004401482fa812f01541008011000600a42a4817d011b029c08a85b700d60ff458b816b108d01f603e873e802710341d98469191a315c00980fb1bb22bec0f540899d82045a031cc8d18ae03ec61640558306000e03180551912073c00140638006001402a802300c6061c0088075082214046f78f2b1d220b6426982e1000a0b4c31780010276074c0398b87189e08cc4a68aea80c701540018023011a001464482b9011206340cd809700c6001464482d908ae00442fd80bb1f32322c169862f0c2a227c293859904ee056404e822503e2332462a823b0802093c1184063800a029435e882702d2018a052c3b51405025e0028457105a17ec64587f481130014644845700220224282814b1d2201dc05e85cb18aa16643594089800a115c04485fb1916025c7ea823a812f1fe474e87f28113025c22b808901720edc4f28394812f001441f87ff0d9a207a046c2d9002239b2044c00500c7093c4bc40558106000c0e780830006001478282ad12bd000e02b80028097018c023cd3d10ae0b9402a88a68007020c02380230022000c07280110a0238bc6f784d305c23a440c38e0f01de16fc2e3808911961d243f2892511ea07040a6890b009619ca044c0891b3633a438284010cea230c0a687dc81131fb43a988d311f607041b289128007020c023802300220224465892512423384173800303620a64380840719a223d46978503045d02260418f0500d501a63eb87ed0f261fa2023c057008e022403488cb119a04743eb4069808e0224011801100d236ec04482e90bf61f943f380db089e04842e28e070f861dbc37f87010fba1bdc66880790a0a07ac0d3828f052209640554069808e022417485fb011a356c3828cbb0cea053477d87e4808f322402388cb1e0a233a023c08d008e37f4127891e808f3c143f240238046011c4c5405780220bac26940478046011c0c1817d00ae020c06b40578fb2212445f811f01060342023c0a501060044023800500d22512023c04700ae008c052808308ae00440a380d305b2134c01382e1012e1d5c49f88a703ba100449b82391265025e6b08e570ef60a144c780b9000208e404b8aea80af008c05280cb02ee001402b81b88197008c0528083028e034c70080cb10ca24ea065cd61024202e4735899e814b008c00887d911b6020c47185fb0b8a02940bb884909d63e22052c5c51b3e22fa023c0231316011c01180cb014a05f406bc9351ac22632052c0cb008e02940118011191205f41768e9f1f8a037c06b893a81bf047c14f837d179a2e0c10082451a66343457440d785c609c45e640d19cc2238a023c0a5019604ac0c38023008d032e01188d4814b008c052818310e1029601180a5019605dc00288728197032c01189348197115c01181630292020c0a38e011ae620241db899a814b008c42487d911ba236c0bb844f076e22fa051c5f1039a0624351408385b2044a030c4171e5639d4076852e80470b64011405d915605dc4b64023814605f40c1802300220174644841705f60b8405280cb06323cac04181ad01a203d410080df00c2035c0dd8a7a81bf28fc3fa40cb849609340d0405d8146008c008817d03061524052805d0496032a06bca8301063d9c77083a315d2035c5e840cb88d20b3c14d8a41142a080420684591da233f407a809880bb060c0be80a500ba092c4208845081603a202ec18302fa029412582cf00ba0a6c7a740a58496032a051c011014a05dc01180050146322417580e301be0bac0bc40df9162185c06f40a5814a028c0118c8904961d8441c40a58046028c0c3824b014a1ff414a8240814b10741698011145603dc02c40a38046039c0528011000a0bac0bb88ad01c6028a08dc311018d029608d802301ce00140bb80a5106e28840f388ae814b046c0738023000a05dc00882eb01c604cc0528128826705cc458411b8236039a094c24b1071048e00882fa821f075c4ba40e78226008c07387130b860a747b6824b0fed039e011811301ce043c125855481cf061c03a84130766004436584030d821a4c14e8d37148606fc43040238226048c0be8183004604a42e280e7014a32c4468412990b6234c0d4829b05c60534338865f19a234bc65a41238246061c092c0111289) (ReplayFast.packedGroup 6 0x11a40c1845b082e05f47bd81151c7e331415c85990b4a048c1708023004e00e40458109146601ac0c98d8501fa304201cc36300c1009e44e82970231008e0be81750046093c4664023824217146c68022802b00640018dc91912009416f8011002a015c0138039007e240402a854712b6176c4ff40558a6e16142c184ff075204dc71682b106f100fe100807518121af475188c4802b00e400c80031b923224012812b02ee00fc00a824f00b9005603a80151ea6234c70888cc807f016c48089ff02923e4c33b8707192227e2012c003004a00fc22d817d198a166400c80031b92208c64482df00aa2e343eb405586c636343f6403f804a04ac0c387df000a2092012c02502c605f40bb8078804b00640018c89004a060c7bd803f0f89009600c80250fee01c403c40258032000c6e488230c06322416f801100aa14dc7bc8447086a061c031802500ea1c642ed8e2d0a8e149202ac82300c6009403a86ef1065009673b87e48033009402a801900fa05f44af800302fa116c7bc82df0022023414f8bcb011233142cc807281131ffc3fc8c910e021a4c044408d800605f422d8f790f8a022e12788688113102c32f827d084101f600c803880f31f143e680050f8501ce14f8db501b203545658ae908be3b5a024c29f024238c4694867100920802034c8b305aa215a02ac05502420064001801102de180c6fc846908b604d4662859900d201cc5038e530b8a197c03c866b040210340488297020e1b545654079924e36fc217878480e722ec030c5c500c101a63e88843107600ec3f44055803200942e180030c0601546fc845b026a33142cc8061181a3a8c37040618242008c44e85db0a9a225a011c85b10aa008c6df40558006180c6fc845b026a33142cc803f181a1b844138dc719da05243f6403f8faa1f0c37787ce8033006401f81770306256a01fc019030627ec01f8149004a05dc00c80030306031409081670cee1c1c030845d1ef227e42e1805480c300fc1f0820080ab364c4ff403f8032060c480401982ee000c00c8025007e01d422e8f7900aa114403a845d1ef2043c66280610b321b0434984b4807f00640bb88c4803305dc0018183004a006403a845d1ef200fc16f812305c2094c030c3b50d96280200cc02502ee000c0c180690032180c0308fa508ba016e7e9820080ab1fec3fc87d706ee1ffa00cc05b003100fe72d8451007e015441d407180060b7c008870f0e1a1f5c11f85ad00e9018e3f6807510710186495891f0f26249a00cc121125e24842e280190581016e1cb8f1b08f50156201821c807f00fc02a87931059015641c86ef0fc900fe42186ef0fd100960b78002804710bc1624013852e36ac11986d68007009401f80230052004417d8183082e05f4234800300261d943b180551bde0c644a78501020613e41ce842b0c7a11f402d40558ffa093c4bb4013804600940148011007e0bec170818300aa152423480031412018c04282010766116469980130632009c2808061073a016e04d8070802700fc01280110046060c02a802905f60b840018549024228240318085040239d407684590766041c718867119a2197c072841708d2004c0c6819b033212841ac81e9052e07c40488d2f025e08940d3805b186e07ac21680a9195d018e0a484170e621ccc2e28063063201e408140638fa6052416288b4807f000c0128011005215240be8055007e018c5028961053200a40a4812105f60b84718866f0cee30943838d2d0402116469989a300e633f403cc39d02c901ce64888b480c7289445e836712fd01560018906807f060c012c0250073015c0c340258106000c011801102ee01540728063004a1edc41b87b9144225c40a486ef1436383c6f784f90c7a3324077813713c2022c505402580c6008c00882d905f60b840bb800300ea11441dd80ed00e6009428080271d2200e43b287fd0382090a01cc03f080220743cb8e570382277a012c451004a07241238401007101ce2828f8d00f2303c2f883f7078e0512031c41d004600440bb80030e9e1d443f58931124623440a686770e0e32444948e0f0a02040c2e38e91070607041ef891080ab000c4fe800302ee020c72e802300220b6417d82e100c6114402a897f12f6100c14c89d31bca2f2c2ee827d1aca1af426f8b1904ca1a24428883080c7114401282470806288c1608a2480ab0b8c01f8403080221044f38e570c7e283201dc5c507c900e61db89e2804b21142ea883c8033108c6df4013882e004c748850500520224031401389e23cda001c003002600440118183082e039401280190a0213e401c8055195e1a845ef81b303d5006601280030026008c00880e502fa060c20b80290a9211a415c80190766116469980ed0d4200ec66783ab03c604b42d78359094206641ad8e050b7900660118011000600a400980e5082e060c012854902fa0ae400c806301ba045410082fb05c2168c0468a6700d701cc3178ec71631018e74884fb04d900660728f9f0112117c0f1819b033208446258359015e0b2c00c8a6704ae171c2f9405587d617da012c0030026008c00880e500520bec0be8183082e152423483190a0a2bd415c8e2f1d2217c42e3819b033216ec250835908b207c40488df1044a130434882bd085a01cc574822d1735004e02a8011000600a4011854908d2))) (q (ReplayFast.packedGroup 6 0x26dc0138035138e00fc0178200807f00d4013803911ce26dc4e3878b1102271c4db82ed0b3a0b8c5f982e3138e0a6420982ed12362f343ce82a717de26040df87ca807305bc01a860f0676271c01388e7018e272c14c83e105ce08044d1845d110218a414c8dc70dae1c74370826104ca2d842eb82a7037e2602013c035004e00e44e3402791ce00d41f08025004e251a01ac8e700ea26d40b0845d0c060b6c68f8034807700144a1403982fa252a013c8e7000a26c2012c17d0402009c01281850fe100961008027030a060c3e38027030a1f6c22c8024804f05f44a18183004e0524011840d08b20cec6b088891f4e19c475b89bd007227441ce8480807311642068fa70ce2008c19d8d6102923adc4de860f18d2353404340278046103422c884b1e1e23ba012c2e30091008e1768e9f081a033c22c848102c634344a440199c7607e41048bb0802700c4059401181e2023c5764003802200640288003004600c44fe401180ae009400c80510006008c018801105b2152401385fb039e004c4654027861a2492012c03f00320144429801900a2000c011803100220b642a4811a803300fc0138003004600c400882d90a92049401c80190a0237bc07284d3008638bc2cc82e1004a0384076852f0e6634fc3b240258046000c018801110b224c43a888d10a5e363407682008033000c011803105b2049401d802510da00644bd402585b2004400180230a9204940288031060e04c4012403b85b20494008800300461524018815a80730b6409280110006008c2a4803f004e00c401d85011bde03942698e2f0b320b840218527008e00e4070822301da1d9c2974047889e17ec05d86108087004401182d9000614042a4851d1e2e160c07983a1044a2e846d440398006008c01380110062039416c85011d2237bc2618e2f0a9200fc3a980390402104407681030a5e12840788600807700fc01d82d90022000c01181250062088c1788297060900ee16c81250022152401f803b108e234c07f88ce807700ec028803f008d00ee16c80110006008c2a4803100a200fc12a892e804f00fc01d8003004601440188027132e21cc46d8fcb00ae24e2013c03f0076000c01180510062010c49188af0106288402b861b05ca25c4013868c8087020c01f803b039e000c011805100620a3201dc04b0046004400180310076134c1708005007e010c0648d3f1279010e02580230086000c018803b002203842088f2b035a0b6426982e1000a020c01f80510146016427f8055080a0a84785897f12aa047c0324055800a22f403382951f85012e01f803b0006008c0188011008603842088f2b035a0b6426982e100a20b4c3178059052e032201dc057007e020c06682950006008c0188011007e020c066803b04c5010e02180510006008c018804b007e015450e82a30006008c0188051115e330c16c812512e101560258083039e010a025c003004600c402182d9002215240028051007e012c02a8a2512f626742fe8fc280ab001400c8024809700fc02182d9002215240028223009621ac11e893a8097004411182d90a92100c00282990de60bba021c0510086000c01180310022015c07c807e8087000c0118031010600fc16c81250096056a01dc03b041e086c5cd818104522e0a011c0550046017c001801102fe0fc410082df05f60b840bd805100860184063889507fe018c4b9829703d2047c2e289a51a91018e02a802305be004417d82e1010901860b7802280bf0154011805100860b7c0b7812500be286450f86ef12dd017e02a80430046014416f816f018e049401f805f10ce0a940a9405f807e010c011816f00a20b7c0928055053203144d182d680ab0144021890080a306140014043807e01443128023008601d416f80111b920bec170810d00aa34fc03440558086014401180751b9200fc31287930219014601f8023008601d46e4816f000a0154171805080bb114409885c3116e1384447405592fa0a6417740519a7e2272021c02305be00fc02a805100860454001801102f611341fd82df041a042c423816f1a0e216a02ac055007e000c02e88570f1205ec467405d800605ec02a862509290156011816f121100fe0bf800280770264523832880470b64001817b00aa00fc001818502fe008c644803b004600fc02a805b9912073a02ac03f000605fc02d889b19321af4653805500ba32444bb405d80aa00fc001817f00b6369c44d4055807e008c001817f00b6322402a405b80b6384c008803f00463224001817f00ee258a02dc03f00463224008800302fe01dc431403f807e000c0c28900807f000c0118c8902fe00fa01dc9711436288401d88ae80ab25fc17188bd1a7e25fa01fc909118a1e2442640399996216a013c67519d5009645788bd1c3621b2011c00300220bec170818502fe008c0418279004a1c7c50e4025800600440bf82d3039e2f2c111829710d5008e001801105f60b840c2817f0106009c01c8025004622ba012c019004900e600882d3039e167402f88c9044621ba013c00300220bec170818502fe009c49888d112462f5c42c40278006004417d82e1030a05fc2ce8255119a234c2b988ca804b00441788223186622e2011c05f054a330c4b84019854a04c418240158ea601d43dd4003800600646448dc9004a0b7c0088201002a) (q (ReplayFast.packedGroup 6 0x241a004c51b0026000c00482f905b6085c00d84bf0041002600e8009002d00865b982b500dd00760108013800626fc1c289bf00063ea40bf803905f2004c15a821704cd004e17c80031f5205fc01c89bf04fe0034001801300463ea40bf8039003a3afc25d85170a2a00ac4798e870872012c17a82cc8097000c009802300b2095a021cfa90005005e28d80168077000c01ac03502b900260048f18806b025400c402b874a326a013c02b00b900760288002802f01340014015833e005a003c00d00a600ec003801d00c60a4c02580370012015c027850103d600d400a829303aa010c013858300be0a5c44b4053803a018c02b804b00760b6c7598ebf00a60a4c004804d00290076034806300ae130c01a801c80d30ad403180570076082c033cac504ba2a6a032cac103fa2b62031c2f900ae01b4003c065009600dc0038063009d019630c802480c718640298033038901860ed8fb680bf017c2b68575164a2f0412e8bd480bf2f4c02f825d164615bc593405f977e15bc5e1405d894a0cdc061405b958a2a6c1358adc804707d413a40038006008a019c1f5006501660fa80b480af07d465c405583ea3c32029c1f50f1d01460fa80b6809f07d46a7404b83ea28f2024c1f51db1011e0fa86a4808707d42a2403f83ea382a01dc1f514ed00e60fa8cc0806b07d461a403183ea0692017c1f5033900960fa8540803707d42a140178442008a009c00300260032008c2f90006008c008801b02fe2bf413980168037000c011817f0022009200bc01b16c10046006801700060042012c9c91982221a007c00f06b100860018b730045007e5d98b07077a2eaa00ec1fd003a0974080401d84162aca00ac6b1003a097400a401d958607ec5cb400d801a2ad400182f9003a2f6c00f8b2914ee190c5fd848904be2ffc5e2401f8006008c13b825d17f62f1465c82b501022b6200ec2db00060be417a800d0046008400e80b30dbe05fc32e8297182d007600f801c8043000c1058022803f2b4c0fe828115820ad4562401d84162b2a00aca99160900360068003002a05fc059400d956a0be4006801b8006008c5db8cc1173e0ad45ae8273110d003655a800300462bf45b082b50019005655a8016801b21ec10a8203158d001600a82db0006008c24e8191031a12340c98005003e0034027801d004a09a415485b5157d00360028015093a003400d848d005e0aa415385b5043e0082017c0050006003400d86dd03c5007e00280150006063400f800d0036064c1798025015a05fc15b4025831a063c0f280030046127424c8191001a12340c989c9009e014c29e825b0506097c28085b5166d00760c8818d031e064c553804f050e2cbc0fd8a9c800b00540018023004a001417c801c800b009400a80290eee1db439d80050eaa0cac78287791f461dd2012c0150052000c01182f3004a00bc3b682ed05d61cec3bc832b0ea900be0c68786804b06343c387768043000c0118191031a007c0068193161e2d2c1358111110d00760c6818f0326065414a8b590b362cc200ac003004606440c6815c801f0084017845d001e0074007802f006a1d240b787530f260052007c021005e117400a82ff004a100c00781bd1f75003e0128005005e005401082ff007204141e88599001e1b14390400f806200bc01082ff007204141e885991e2a0094002816f001e005402e8766807300840178f15004a0054201816f001e00e437d80310d821ef43cd87370d26325201cc025000a00540f087208063009470d8014804b00bc0b7800300460b44063401d9ce21ce2007c02f0062003c16d802e801f007424b800f03e60084017845d1ef1003e007801d005e02bc01c8537004900e6007801d015e067c011402f800638e401740358e46008601a81850042000c01a8029061e0c0c24b8301091600e41ce83e30a863d6401240398042000c24b848b0a7a1e0c01f4015802a1e9201ac0390e9200e40018023006a00ec02185290e95010e00184970916008401d853d007f126c00a848b004216cc3d78bfa807700d401c849b0916127c01d85571d3d00ee10080b10ea500d601c8751004300d4010803980ea1e8201ac021006a05bc00a87530e9a1ce43c98748804305bc010839f006a0ae2010c021006b000c00e849705b6180c0f982eb1bcd0086187839d030a1c6a00ac003003a005424b848b0a7e38e401a401780062edc0114015802a000c018831d0006125c2458e390a86008200ac015092e000c00e81f3091614fc001800f003a02b401040158006003c00e80ad061e0c0c24b830103e6005438d82b100720e0200ac497000600740f9800f015a0bac0108497000600740f98c89001e124c24581a5002a0aa40e34015802a0c3c0078493002e01ec0d78a73007e0e6c2c0803a807f005c24981af001e005403d81ff10fe2c3401dc6b90e2100e62be8020806b07cc010c0030046003c24581a5139100560bb81830f32000c011863105fe003c6448039102a0b6c1008015004200d438c8749013e3c0201cc631005d00d603a83fb1a0e1ce2017c48b0006125c2a18023001e06945db4027883a317c5b6402594de0894011c0251362239c01180751b9226dc64482510076239a012c33b11ce008c238805a8047239c01a8039136e073c013802f1e8a0eec0c280250046204a017c8e70072) (ReplayFast.packedGroup 4 0x480030dbe000400240038006003400780070015003e1048ec8800f08140034005800a0064001400d800a0ec2005c00516dd001e5f480058006002c00680010022001c002400b8086002600180010009001e4df8f17007a12e40184005976e00140328ad90016082456d8ad1008e0acc549823715a50016105820703f62fa45d8800717f6001402082b500110016105820717d23ee45fa800717f607ec5d88031005e12e415a8bf9178a097c5ed806103a22a340028b9080172edc0328ad90ada144c1048ad1000e3ee456e8ad509520bf400781b5001600c425c82b515ae2b14263818b04be162c56586590906076c2cf8697005a297a005c0410015003e02a800b856a016a004cbc504d62ca2002c0d90492009a000c003003a0004010802900560b6c00b82f9001a006c01c8f051f5d00060048013000602fc01082f50026002400e80010006008c0128c9f0066001425f803100923ee4007800b008a08040fd801e8017002c21c8f3e8003061400182db002a12fc0188037040e0002012c0090006009416d8034804b00240098003004a00ec17c80bf007300fc0038dee8057213c480401d8026008417c8acb0036000c00e80210062002c16d8023199a004c12b80668043000c00480a0803b12fc00dc009002602fc001401782be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23325 : (runProg 6 (evenMask 217) (s23325,get4 s23325 0) p23325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h27 h38 h64 h78 h80 h87 h88 h90 h93 h96 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1106 24),(R (R Z5832 u38 38) u102 102),(R u24 Z1106 24),(R u24 Z1106 24)⟩,(R u43 Z2247 43),(R u109 Z3139 109)⟩,⟨⟨Z191,Z4961,Z191,Z191⟩,⟨(R u27 Z1361 27),Z6843,(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R Z2482 u128 128),Z3546⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7201 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2672,Z3883⟩,⟨⟨(R u80 Z821 80),(R (R Z5319 u38 38) u102 102),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z2048,Z7526,Z2048,Z2048⟩,Z2878,Z4336⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4876 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1142 u88 88),Z5868,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u45 Z2299 45),(R Z3208 u128 128)⟩,⟨⟨Z268,Z5040,Z268,Z268⟩,⟨(R u26 Z1427 26),Z6935,(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u113 Z2521 113),Z3654⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5184 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u107 Z1815 107),(R (R Z7271 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2720 113),Z4056⟩,⟨⟨Z932,Z5417,Z932,Z932⟩,⟨Z2085,Z7600,Z2085,Z2085⟩,Z2963,(R (R Z4632 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4901,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1161 23),(R (R Z6566 u64 64) u128 128),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 Z2324 109),Z3328⟩,⟨⟨Z322,(R Z5058 u78 78),Z322,Z322⟩,⟨(R u93 Z1507 93),(R (R Z6970 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2556 113),Z3760⟩,⟨⟨(R u80 Z610 80),Z5213,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1873,Z7415,Z1873,Z1873⟩,(R Z2784 u102 102),(R Z4132 u78 78)⟩,⟨⟨Z999,Z5496,Z999,Z999⟩,⟨Z2178,Z7724,Z2178,Z2178⟩,(R u43 Z3005 43),Z4732⟩⟩,⟨⟨⟨Z158,Z4928,Z158,Z158⟩,⟨(R u26 Z1312 26),Z6739,(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u45 (R u43 Z2383 43) 45),Z3437⟩,⟨⟨Z380,(R Z5086 u78 78),Z380,Z380⟩,⟨Z1572,Z7069,Z1572,Z1572⟩,Z2645,Z3858⟩,⟨⟨(R Z697 u16 16),(R (R Z5290 u38 38) u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1996,(R (R Z7452 u64 64) u128 128),Z1996,Z1996⟩,(R Z2836 u87 87),Z4236⟩,⟨⟨Z1035,Z5809,Z1035,Z1035⟩,⟨(R u43 Z2224 43),(R (R Z7775 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3080,(R Z4761 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4798,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1110 24),(R (R Z5837 u38 38) u102 102),(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R u43 Z2251 43),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u1 Z200 1),Z4965,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u27 Z1381 27),(R (R Z6862 u64 64) u128 128),(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u113 Z2508 113),Z3572⟩,⟨⟨Z472,(R (R (R Z5171 u38 38) u78 78) u102 102),Z472,Z472⟩,⟨Z1755,Z7238,Z1755,Z1755⟩,Z2676,Z3976⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5394 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2056,Z7543,Z2056,Z2056⟩,(R (R Z2892 u88 88) u128 128),Z4352⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4880 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z5976,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,(R u45 Z2308 45),(R Z3234 u64 64)⟩,⟨⟨(R Z273 u38 38),Z5046,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u96 Z1457 96),Z6941,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u49 Z2527 49),Z3688⟩,⟨⟨(R Z559 u91 91),(R Z5188 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u107 Z1828 107),(R (R Z7289 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2749,Z4098⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5479,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R Z2097 u102 102),(R (R Z7611 u64 64) u128 128),(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z2978,(R (R Z4648 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4905 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R (R Z6597 u64 64) u128 128),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,(R u109 Z2328 109),Z3357⟩,⟨⟨(R Z349 u87 87),(R Z5067 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1516 93),Z6998,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u49 Z2579 49),Z3764⟩,⟨⟨(R u45 Z622 45),Z5218,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1879,Z7419,Z1879,Z1879⟩,Z2792,(R Z4172 u78 78)⟩,⟨⟨Z1005,Z5501,Z1005,Z1005⟩,⟨Z2202,Z7739,Z2202,Z2202⟩,(R u107 Z3031 107),(R (R Z4743 u38 38) u102 102)⟩⟩,⟨⟨⟨Z164,Z4933,Z164,Z164⟩,⟨(R u26 Z1316 26),Z6780,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u109 (R u107 Z2409 107) 109),Z3454⟩,⟨⟨Z386,(R Z5095 u78 78),Z386,Z386⟩,⟨(R u23 Z1592 23),(R (R Z7136 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2651,Z3863⟩,⟨⟨(R Z748 u16 16),Z5300,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2021,Z7456,Z2021,Z2021⟩,Z2840,Z4280⟩,⟨⟨Z1039,(R (R Z5817 u38 38) u102 102),Z1039,Z1039⟩,⟨(R u107 Z2230 107),(R (R Z7793 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3093,(R Z4765 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4809,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,Z5855,Z1127,Z1127⟩,(R u107 Z2271 107),(R Z3179 u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R Z5029 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1386 27),Z6892,(R u27 Z1386 27),(R u27 Z1386 27)⟩,(R u113 Z2512 113),Z3599⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5176 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1777,(R (R Z7247 u64 64) u128 128),Z1777,Z1777⟩,Z2680,Z3988⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5403,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2066,(R (R Z7563 u64 64) u128 128),Z2066,Z2066⟩,(R u113 Z2928 113),Z4366⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4891,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R (R Z6098 u64 64) u128 128),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,(R u109 Z2313 109),(R Z3258 u128 128)⟩,⟨⟨(R Z296 u102 102),Z5050,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1493 93),Z6950,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2532 49),Z3713⟩,⟨⟨(R Z587 u16 16),(R Z5192 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1847,Z7401,Z1847,Z1847⟩,Z2769,Z4114⟩,⟨⟨(R Z986 u91 91),(R (R Z5483 u38 38) u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7629 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2989,Z4688⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4915 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1217 24),(R (R Z6626 u64 64) u128 128),(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R u45 Z2333 45),Z3375⟩,⟨⟨Z354,(R Z5071 u78 78),Z354,Z354⟩,⟨(R u26 Z1536 26),(R (R Z7008 u64 64) u128 128),(R u26 Z1536 26),(R u26 Z1536 26)⟩,(R u113 Z2605 113),Z3795⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5277 u38 38) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1885,Z7440,Z1885,Z1885⟩,(R u23 Z2807 23),(R Z4184 u78 78)⟩,⟨⟨Z1017,Z5505,Z1017,Z1017⟩,⟨Z2206,(R (R Z7758 u64 64) u128 128),Z2206,Z2206⟩,(R Z3047 u91 91),Z4748⟩⟩,⟨⟨⟨Z177,(R (R Z4944 u38 38) u102 102),Z177,Z177⟩,⟨(R u26 Z1320 26),(R (R Z6792 u64 64) u128 128),(R u26 Z1320 26),(R u26 Z1320 26)⟩,Z2435,Z3463⟩,⟨⟨(R u80 Z394 80),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1614 93),(R (R Z7171 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2663,Z3873⟩,⟨⟨(R u80 Z755 80),Z5305,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z2028,(R (R Z7482 u64 64) u128 128),Z2028,Z2028⟩,(R u24 Z2850 24),Z4298⟩,⟨⟨(R u93 Z1077 93),(R (R Z5824 u38 38) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u107 Z2236 107),(R (R Z7816 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3100 u128 128),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4868 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,Z5863,Z1131,Z1131⟩,(R u107 Z2276 107),Z3202⟩,⟨⟨(R u65 Z237 65),(R (R Z5033 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u27 (R u26 Z1417 26) 27),Z6913,(R u27 (R u26 Z1417 26) 27),(R u27 (R u26 Z1417 26) 27)⟩,(R u113 Z2517 113),Z3635⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5180 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1782 u102 102),(R (R Z7256 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u113 Z2713 113),Z4032⟩,⟨⟨Z921,Z5411,Z921,Z921⟩,⟨Z2080,Z7593,Z2080,Z2080⟩,Z2946,Z4616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4897,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R (R Z6348 u64 64) u128 128),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,(R u109 Z2317 109),Z3263⟩,⟨⟨(R u23 Z308 23),Z5054,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u93 Z1500 93),Z6963,(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u113 Z2552 113),Z3722⟩,⟨⟨(R u80 Z597 80),Z5203,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1856,(R (R Z7410 u64 64) u128 128),Z1856,Z1856⟩,Z2778,(R Z4124 u78 78)⟩,⟨⟨Z993,(R (R Z5487 u38 38) u102 102),Z993,Z993⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7696 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2996 u90 90),Z4704⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4919 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1308 26),Z6716,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u109 Z2356 109),Z3401⟩,⟨⟨(R u24 Z365 24),(R Z5082 u78 78),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u96 (R u93 Z1547 93) 96),(R (R Z7033 u64 64) u128 128),(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,(R u113 Z2616 113),Z3816⟩,⟨⟨(R Z692 u16 16),(R (R Z5286 u38 38) u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1889,Z7445,Z1889,Z1889⟩,Z2819,Z4194⟩,⟨⟨Z1025,(R (R Z5789 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u43 Z2217 43),Z7763,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3075 u64 64),(R Z4752 u78 78)⟩⟩,⟨⟨⟨Z187,Z4951,Z187,Z187⟩,⟨(R u26 Z1324 26),Z6801,(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R (R Z2459 u16 16) u64 64),Z3489⟩,⟨⟨Z429,(R Z5162 u78 78),Z429,Z429⟩,⟨(R u96 (R u80 Z1663 80) 96),Z7193,(R u96 (R u80 Z1663 80) 96),(R u96 (R u80 Z1663 80) 96)⟩,Z2667,Z3878⟩,⟨⟨(R u80 Z810 80),Z5309,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z2043,Z7492,Z2043,Z2043⟩,(R u24 Z2859 24),Z4310⟩,⟨⟨(R u24 Z1097 24),(R (R Z5828 u38 38) u102 102),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u107 Z2241 107),(R (R Z7845 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3104 u128 128),Z4780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4795,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1107 24),(R (R Z5834 u38 38) u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u43 Z2248 43),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z192,Z4962,Z192,Z192⟩,⟨(R u27 Z1362 27),(R (R Z6847 u64 64) u128 128),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u49 Z2505 49),Z3547⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5168 u38 38) u78 78) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7214 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2673,Z3884⟩,⟨⟨(R u96 (R u80 Z822 80) 96),(R (R Z5382 u38 38) u102 102),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨Z2049,(R (R Z7530 u64 64) u128 128),Z2049,Z2049⟩,(R (R Z2888 u88 88) u128 128),(R (R Z4340 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4877 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1143 u88 88),Z5869,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u45 Z2300 45),(R Z3210 u128 128)⟩,⟨⟨(R Z269 u38 38),Z5042,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1428 26),Z6936,(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u49 Z2523 49),Z3680⟩,⟨⟨(R u107 Z542 107),(R Z5185 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1818 107),Z7283,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2726 113),Z4060⟩,⟨⟨(R Z933 u90 90),(R (R Z5473 u38 38) u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2092,Z7601,Z2092,Z2092⟩,(R u26 Z2965 26),(R (R Z4636 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4902,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1164 23),(R (R Z6568 u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 Z2325 109),Z3339⟩,⟨⟨Z333,(R Z5064 u78 78),Z333,Z333⟩,⟨(R u93 Z1513 93),Z6988,(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u113 Z2557 113),Z3761⟩,⟨⟨Z611,(R (R Z5214 u38 38) u102 102),Z611,Z611⟩,⟨Z1875,Z7416,Z1875,Z1875⟩,(R Z2785 u102 102),(R (R (R Z4160 u38 38) u78 78) u102 102)⟩,⟨⟨(R u24 Z1000 24),Z5497,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2197,Z7727,Z2197,Z2197⟩,(R u43 (R u27 Z3009 27) 43),(R Z4733 u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z4929 u38 38) u102 102),Z159,Z159⟩,⟨(R u26 Z1313 26),(R (R Z6747 u64 64) u128 128),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u45 (R u43 Z2393 43) 45),Z3439⟩,⟨⟨(R u80 Z381 80),(R Z5087 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R Z7081 u64 64) u128 128),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,Z2646,Z3859⟩,⟨⟨Z724,(R (R Z5291 u38 38) u102 102),Z724,Z724⟩,⟨Z2015,Z7453,Z2015,Z2015⟩,(R Z2837 u87 87),Z4246⟩,⟨⟨(R Z1036 u88 88),Z5812,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u43 Z2225 43),(R (R Z7781 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3082,(R Z4762 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4804,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1111 24),Z5845,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u43 Z2252 43),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z221 65),(R (R Z5021 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u27 Z1382 27),(R (R Z6877 u64 64) u128 128),(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u113 Z2509 113),Z3575⟩,⟨⟨(R u26 Z475 26),(R Z5173 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1756 u38 38),Z7240,(R Z1756 u38 38),(R Z1756 u38 38)⟩,Z2677,(R Z3980 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5395 u38 38) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2057,(R (R Z7545 u64 64) u128 128),Z2057,Z2057⟩,(R u49 Z2902 49),Z4357⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4881 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z5996,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,(R u45 Z2309 45),(R Z3235 u64 64)⟩,⟨⟨Z285,Z5047,Z285,Z285⟩,⟨(R u96 Z1458 96),Z6942,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u49 Z2528 49),Z3707⟩,⟨⟨Z565,(R Z5189 u78 78),Z565,Z565⟩,⟨Z1833,(R (R Z7291 u64 64) u128 128),Z1833,Z1833⟩,(R Z2757 u38 38),Z4100⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z5480,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R Z2098 u102 102),(R (R Z7617 u64 64) u128 128),(R Z2098 u102 102),(R Z2098 u102 102)⟩,Z2983,Z4676⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4906 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u23 Z1207 23) 24),(R (R Z6598 u64 64) u128 128),(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,Z2329,Z3359⟩,⟨⟨(R Z350 u87 87),(R Z5068 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1517 93),(R (R Z7000 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u113 Z2602 113),Z3765⟩,⟨⟨(R u45 Z625 45),Z5219,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1882,Z7421,Z1882,Z1882⟩,Z2795,(R Z4176 u78 78)⟩,⟨⟨(R u24 Z1006 24),Z5502,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2203,(R (R Z7740 u64 64) u128 128),Z2203,Z2203⟩,(R u107 Z3033 107),Z4745⟩⟩,⟨⟨⟨Z166,Z4934,Z166,Z166⟩,⟨(R u26 Z1317 26),Z6784,(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u109 (R u107 Z2419 107) 109),Z3458⟩,⟨⟨(R u80 Z388 80),(R Z5098 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u96 (R u93 Z1601 93) 96),(R (R Z7144 u64 64) u128 128),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,Z2659,Z3864⟩,⟨⟨(R Z749 u16 16),Z5301,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2022,Z7457,Z2022,Z2022⟩,Z2841,Z4292⟩,⟨⟨(R Z1040 u88 88),(R (R Z5819 u38 38) u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u107 Z2232 107),(R (R Z7795 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3094,(R Z4766 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,Z5856,Z1128,Z1128⟩,(R u107 Z2272 107),(R Z3181 u64 64)⟩,⟨⟨(R u65 Z231 65),(R (R Z5030 u38 38) u102 102),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1413,(R (R Z6900 u64 64) u128 128),Z1413,Z1413⟩,(R u113 Z2513 113),Z3613⟩,⟨⟨(R Z507 u78 78),(R Z5177 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1778 u102 102),Z7248,(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u49 Z2682 49),Z3990⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5408,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2067,(R (R Z7566 u64 64) u128 128),Z2067,Z2067⟩,(R u113 Z2934 113),Z4368⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4894,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R (R Z6230 u64 64) u128 128),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,(R u109 Z2314 109),(R Z3260 u128 128)⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z5051,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 Z1494 93),Z6960,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2549 113),Z3715⟩,⟨⟨(R Z588 u16 16),Z5199,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1849,Z7402,Z1849,Z1849⟩,Z2771,Z4116⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5484 u38 38) u102 102),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7632 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2993,Z4692⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4916 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u24 Z1227 24) u32 32),(R (R Z6628 u64 64) u128 128),(R (R u24 Z1227 24) u32 32),(R (R u24 Z1227 24) u32 32)⟩,(R u45 Z2335 45),Z3378⟩,⟨⟨(R u24 Z356 24),(R Z5072 u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1538 26),(R (R Z7015 u64 64) u128 128),(R u26 Z1538 26),(R u26 Z1538 26)⟩,(R u113 Z2612 113),Z3799⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5281,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1886,Z7442,Z1886,Z1886⟩,Z2815,(R Z4188 u78 78)⟩,⟨⟨Z1018,Z5506,Z1018,Z1018⟩,⟨(R u43 Z2212 43),Z7759,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3052,Z4749⟩⟩,⟨⟨⟨Z179,Z4947,Z179,Z179⟩,⟨(R u26 Z1321 26),Z6793,(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R Z2456 u64 64),Z3464⟩,⟨⟨(R u80 Z397 80),(R Z5159 u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u96 Z1652 96),Z7189,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2664,Z3874⟩,⟨⟨(R u80 Z758 80),Z5306,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z2032,Z7484,Z2032,Z2032⟩,Z2852,Z4300⟩,⟨⟨(R Z1091 u87 87),(R (R Z5825 u38 38) u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z2238 107),(R (R Z7817 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3101 u128 128),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4872,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1139,Z5864,Z1139,Z1139⟩,(R u107 Z2277 107),(R Z3205 u128 128)⟩,⟨⟨(R u65 Z239 65),(R (R Z5034 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u27 Z1421 27),(R (R Z6916 u64 64) u128 128),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u113 Z2518 113),Z3639⟩,⟨⟨Z512,(R Z5181 u78 78),Z512,Z512⟩,⟨Z1784,Z7257,Z1784,Z1784⟩,(R u113 Z2714 113),Z4036⟩,⟨⟨Z922,Z5414,Z922,Z922⟩,⟨Z2081,(R (R Z7596 u64 64) u128 128),Z2081,Z2081⟩,Z2958,Z4620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4898,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u23 Z1158 23) 24),Z6368,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,(R u109 Z2320 109),Z3317⟩,⟨⟨Z309,Z5055,Z309,Z309⟩,⟨(R u93 Z1503 93),Z6967,(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2553 113),Z3756⟩,⟨⟨(R u80 Z602 80),Z5205,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1858,Z7412,Z1858,Z1858⟩,(R Z2781 u102 102),(R Z4126 u78 78)⟩,⟨⟨(R u24 Z994 24),Z5488,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2155,(R (R Z7704 u64 64) u128 128),Z2155,Z2155⟩,(R Z2997 u90 90),Z4708⟩⟩,⟨⟨⟨Z141,(R Z4920 u78 78),Z141,Z141⟩,⟨(R u26 Z1309 26),Z6722,(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u109 Z2358 109),Z3432⟩,⟨⟨Z366,(R Z5083 u78 78),Z366,Z366⟩,⟨(R u96 (R u93 Z1549 93) 96),(R (R Z7035 u64 64) u128 128),(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,(R u113 Z2617 113),Z3817⟩,⟨⟨(R Z693 u16 16),(R (R Z5287 u38 38) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u109 Z1930 109),Z7448,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2821,Z4196⟩,⟨⟨Z1029,(R (R Z5790 u38 38) u102 102),Z1029,Z1029⟩,⟨(R u43 Z2221 43),(R (R Z7765 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3076,(R Z4753 u78 78)⟩⟩,⟨⟨⟨Z188,Z4957,Z188,Z188⟩,⟨(R u26 Z1325 26),(R (R Z6805 u64 64) u128 128),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R (R Z2460 u16 16) u64 64),Z3491⟩,⟨⟨(R u65 Z434 65),(R Z5164 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u96 (R Z1673 u88 88) 96) u128 128),Z7194,(R (R u96 (R Z1673 u88 88) 96) u128 128),(R (R u96 (R Z1673 u88 88) 96) u128 128)⟩,Z2669,Z3880⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z5310,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z2044,(R (R Z7500 u64 64) u128 128),Z2044,Z2044⟩,Z2867,Z4312⟩,⟨⟨(R u24 Z1098 24),(R (R Z5829 u38 38) u102 102),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u43 Z2243 43),(R (R Z7851 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3108 45),Z4781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4796,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1108 24),(R (R Z5835 u38 38) u102 102),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u43 Z2249 43),(R u109 Z3143 109)⟩,⟨⟨Z193,Z4963,Z193,Z193⟩,⟨(R u27 Z1367 27),Z6848,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u113 Z2506 113),Z3550⟩,⟨⟨Z459,(R (R (R Z5169 u38 38) u78 78) u102 102),Z459,Z459⟩,⟨Z1731,Z7223,Z1731,Z1731⟩,Z2674,Z3885⟩,⟨⟨(R u96 (R u80 Z823 80) 96),Z5388,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z2054,Z7531,Z2054,Z2054⟩,(R (R Z2890 u88 88) u128 128),Z4346⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4878 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u88 88),Z5872,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u45 Z2301 45),Z3211⟩,⟨⟨(R Z270 u38 38),Z5044,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1429 26),Z6937,(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R u49 Z2525 49),Z3683⟩,⟨⟨(R u107 Z551 107),(R Z5186 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1819 107),Z7284,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2731,Z4064⟩,⟨⟨(R Z934 u90 90),Z5475,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2094,Z7602,Z2094,Z2094⟩,Z2973,(R (R Z4640 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4903,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1165 23),Z6572,(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u109 Z2326 109),Z3352⟩,⟨⟨(R Z347 u87 87),(R (R (R Z5065 u38 38) u78 78) u102 102),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1514 93),(R (R Z6991 u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u113 Z2558 113),Z3762⟩,⟨⟨Z615,Z5216,Z615,Z615⟩,⟨Z1876,Z7417,Z1876,Z1876⟩,(R Z2786 u102 102),(R Z4166 u78 78)⟩,⟨⟨(R u24 Z1001 24),Z5498,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2198,(R (R Z7729 u64 64) u128 128),Z2198,Z2198⟩,(R u43 (R u27 Z3018 27) 43),Z4734⟩⟩,⟨⟨⟨Z161,Z4931,Z161,Z161⟩,⟨(R u26 Z1314 26),(R (R Z6763 u64 64) u128 128),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u45 (R u43 Z2394 43) 45),Z3451⟩,⟨⟨Z383,(R Z5093 u78 78),Z383,Z383⟩,⟨(R u27 (R u23 Z1590 23) 27),Z7098,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,Z2648,Z3860⟩,⟨⟨(R Z746 u16 16),Z5296,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2018,Z7454,Z2018,Z2018⟩,(R Z2838 u87 87),Z4248⟩,⟨⟨(R Z1037 u88 88),Z5813,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u107 Z2228 107),(R (R Z7786 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3087,(R Z4763 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4807,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5850,Z1114,Z1114⟩,(R u107 Z2269 107),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z225 65),Z5027,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 Z1383 27),(R (R Z6880 u64 64) u128 128),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u113 Z2510 113),Z3578⟩,⟨⟨(R u26 Z478 26),(R Z5174 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1771,Z7244,Z1771,Z1771⟩,Z2678,Z3982⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5396 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2058,(R (R Z7556 u64 64) u128 128),Z2058,Z2058⟩,(R u113 Z2921 113),Z4359⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4882 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u23 Z1151 23) 24),Z6044,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,(R u45 Z2310 45),(R Z3236 u64 64)⟩,⟨⟨(R Z294 u78 78),Z5048,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1459,(R (R Z6945 u64 64) u128 128),Z1459,Z1459⟩,(R u49 Z2529 49),Z3708⟩,⟨⟨Z579,(R Z5190 u78 78),Z579,Z579⟩,⟨Z1837,(R (R Z7292 u64 64) u128 128),Z1837,Z1837⟩,Z2762,Z4104⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z5481 u38 38) u102 102),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R Z2099 u102 102),(R (R Z7622 u64 64) u128 128),(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z2984,Z4680⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4913 u38 38) u78 78) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u23 Z1208 23) 24),(R (R Z6599 u64 64) u128 128),(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,(R u45 Z2330 45),Z3372⟩,⟨⟨(R Z351 u87 87),(R Z5069 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1518 93),Z7004,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2603 113),Z3767⟩,⟨⟨(R u45 Z627 45),Z5220,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1883,(R (R Z7422 u64 64) u128 128),Z1883,Z1883⟩,(R u23 Z2796 23),(R Z4180 u78 78)⟩,⟨⟨(R u24 Z1007 24),Z5503,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2204,(R (R Z7747 u64 64) u128 128),Z2204,Z2204⟩,(R u107 Z3037 107),Z4746⟩⟩,⟨⟨⟨Z167,Z4935,Z167,Z167⟩,⟨(R u26 Z1318 26),Z6788,(R u26 Z1318 26),(R u26 Z1318 26)⟩,(R u109 (R u107 Z2420 107) 109),Z3460⟩,⟨⟨(R u80 Z390 80),(R Z5099 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u96 (R u93 Z1602 93) 96),Z7150,(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,Z2660,Z3866⟩,⟨⟨Z750,Z5303,Z750,Z750⟩,⟨Z2025,Z7459,Z2025,Z2025⟩,(R u24 Z2844 24),Z4294⟩,⟨⟨(R Z1041 u88 88),(R (R Z5820 u38 38) u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u107 Z2233 107),(R (R Z7796 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3098,(R Z4767 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,Z5860,Z1129,Z1129⟩,(R u107 Z2273 107),(R Z3182 u64 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z5031 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 (R u26 Z1415 26) 27),Z6904,(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,(R u113 Z2515 113),Z3620⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5178 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1780 u102 102),Z7253,(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u113 Z2708 113),Z3992⟩,⟨⟨(R u26 Z894 26),Z5409,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z2068,Z7583,Z2068,Z2068⟩,(R u113 Z2937 113),(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4895,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z6296,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,(R u109 Z2315 109),(R Z3261 u128 128)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z5052,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1497 93),Z6961,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2550 113),Z3716⟩,⟨⟨(R Z590 u16 16),(R (R Z5200 u38 38) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1850,Z7406,Z1850,Z1850⟩,Z2773,Z4118⟩,⟨⟨Z989,(R (R Z5485 u38 38) u102 102),Z989,Z989⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7693,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2994 u90 90),Z4696⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4917 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R (R Z6650 u64 64) u128 128),Z1254,Z1254⟩,(R u45 Z2336 45),Z3380⟩,⟨⟨(R u24 Z359 24),(R (R (R Z5080 u38 38) u78 78) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1539,(R (R Z7021 u64 64) u128 128),Z1539,Z1539⟩,(R u113 Z2613 113),Z3800⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5283,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1887,(R (R Z7443 u64 64) u128 128),Z1887,Z1887⟩,Z2816,Z4190⟩,⟨⟨Z1019,Z5507,Z1019,Z1019⟩,⟨(R u43 Z2213 43),Z7760,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3073 u64 64),Z4750⟩⟩,⟨⟨⟨Z185,Z4949,Z185,Z185⟩,⟨(R u26 Z1322 26),Z6796,(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R Z2457 u16 16),Z3465⟩,⟨⟨(R Z402 u88 88),(R Z5160 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u96 (R u80 Z1654 80) 96),Z7191,(R u96 (R u80 Z1654 80) 96),(R u96 (R u80 Z1654 80) 96)⟩,Z2665,Z3875⟩,⟨⟨Z776,Z5307,Z776,Z776⟩,⟨Z2035,(R (R Z7485 u64 64) u128 128),Z2035,Z2035⟩,(R u24 Z2853 24),Z4302⟩,⟨⟨Z1095,(R (R Z5826 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u107 Z2239 107),(R (R Z7829 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3102,(R (R Z4776 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,Z5866,Z1140,Z1140⟩,(R u107 Z2278 107),(R Z3206 u128 128)⟩,⟨⟨Z247,(R (R Z5035 u38 38) u102 102),Z247,Z247⟩,⟨(R u27 Z1422 27),Z6932,(R u27 Z1422 27),(R u27 Z1422 27)⟩,(R u113 Z2519 113),Z3641⟩,⟨⟨(R u43 Z519 43),(R Z5182 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u43 Z1789 43),Z7263,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2718 113),Z4048⟩,⟨⟨(R Z930 u90 90),Z5415,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z2083,Z7598,Z2083,Z2083⟩,(R u26 Z2959 26),(R (R Z4624 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4899,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1159 23),(R (R Z6532 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u109 Z2321 109),Z3321⟩,⟨⟨(R u23 Z310 23),Z5056,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u93 Z1504 93),Z6968,(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R u113 Z2554 113),Z3758⟩,⟨⟨(R u80 Z603 80),Z5206,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1866,Z7413,Z1866,Z1866⟩,Z2782,(R Z4128 u78 78)⟩,⟨⟨(R u24 Z995 24),Z5493,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2175,Z7707,Z2175,Z2175⟩,(R Z2998 u90 90),Z4720⟩⟩,⟨⟨⟨Z146,Z4921,Z146,Z146⟩,⟨(R u26 Z1310 26),Z6727,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u109 Z2361 109),Z3433⟩,⟨⟨(R u24 Z369 24),(R Z5084 u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1554 93),(R (R Z7036 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,Z2626,Z3830⟩,⟨⟨(R Z694 u16 16),(R (R Z5288 u38 38) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u109 Z1931 109),Z7449,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2834,(R (R Z4224 u38 38) u102 102)⟩,⟨⟨Z1030,(R (R Z5792 u38 38) u102 102),Z1030,Z1030⟩,⟨(R u43 Z2222 43),(R (R Z7768 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3077 u64 64),(R Z4759 u78 78)⟩⟩,⟨⟨⟨Z189,(R (R Z4958 u38 38) u102 102),Z189,Z189⟩,⟨(R u26 Z1326 26),Z6809,(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u80 Z2476 80),Z3495⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5165 u38 38) u78 78) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7198,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2670,Z3881⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z5311,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z2046,Z7517,Z2046,Z2046⟩,Z2869,Z4333⟩,⟨⟨(R u24 Z1099 24),(R (R Z5830 u38 38) u102 102),(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R u43 Z2245 43),(R u109 Z3134 109),Z4782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4797,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1109 24),(R (R Z5836 u38 38) u102 102),(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R u43 Z2250 43),(R u109 Z3145 109)⟩,⟨⟨(R u1 Z195 1),Z4964,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u27 Z1371 27),(R (R Z6855 u64 64) u128 128),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u113 Z2507 113),Z3551⟩,⟨⟨(R u26 Z471 26),(R (R (R Z5170 u38 38) u78 78) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1754 u38 38),(R (R Z7226 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,Z2675,Z3886⟩,⟨⟨(R u80 (R Z825 u78 78) 80),(R (R Z5392 u38 38) u102 102),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z2055,(R (R Z7538 u64 64) u128 128),Z2055,Z2055⟩,(R (R Z2891 u88 88) u128 128),Z4348⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4879 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),Z5972,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2306 45),(R Z3232 u64 64)⟩,⟨⟨(R Z272 u38 38),Z5045,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u96 Z1456 96),Z6938,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u49 Z2526 49),Z3684⟩,⟨⟨(R u107 Z556 107),(R Z5187 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1827 107),Z7287,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2734,(R (R Z4092 u38 38) u102 102)⟩,⟨⟨Z936,Z5478,Z936,Z936⟩,⟨(R Z2096 u102 102),(R (R Z7604 u64 64) u128 128),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2975,(R (R Z4644 u38 38) u102 102)⟩⟩,⟨⟨⟨Z87,(R Z4904 u78 78),Z87,Z87⟩,⟨(R u24 (R u23 Z1204 23) 24),Z6584,(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,(R u109 Z2327 109),Z3353⟩,⟨⟨Z348,(R Z5066 u78 78),Z348,Z348⟩,⟨(R u93 Z1515 93),Z6997,(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u49 Z2576 49),Z3763⟩,⟨⟨Z618,Z5217,Z618,Z618⟩,⟨Z1877,Z7418,Z1877,Z1877⟩,Z2787,(R Z4168 u78 78)⟩,⟨⟨(R u24 Z1002 24),Z5500,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2201,(R (R Z7732 u64 64) u128 128),Z2201,Z2201⟩,(R u107 Z3028 107),Z4736⟩⟩,⟨⟨⟨Z162,Z4932,Z162,Z162⟩,⟨(R u26 Z1315 26),Z6779,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u45 (R u43 Z2395 43) 45),Z3452⟩,⟨⟨(R u80 Z384 80),(R (R (R Z5094 u38 38) u78 78) u102 102),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u27 Z1591 27),(R (R Z7127 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,Z2650,Z3861⟩,⟨⟨(R Z747 u16 16),Z5298,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2020,Z7455,Z2020,Z2020⟩,(R Z2839 u87 87),Z4252⟩,⟨⟨(R Z1038 u88 88),Z5814,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z2229 107),(R (R Z7790 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3092,(R Z4764 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,Z5854,Z1126,Z1126⟩,(R u107 Z2270 107),Z3158⟩,⟨⟨(R u65 Z226 65),Z5028,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u27 Z1385 27),Z6891,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u113 Z2511 113),Z3579⟩,⟨⟨Z500,(R Z5175 u78 78),Z500,Z500⟩,⟨Z1772,Z7246,Z1772,Z1772⟩,Z2679,Z3984⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5402,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2059,(R (R Z7560 u64 64) u128 128),Z2059,Z2059⟩,(R u113 Z2924 113),Z4360⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4887,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u23 Z1152 23) 24),Z6068,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,(R u45 Z2311 45),Z3237⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z5049,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1463 u90 90) u91 91),Z6946,(R (R Z1463 u90 90) u91 91),(R (R Z1463 u90 90) u91 91)⟩,(R u49 Z2531 49),Z3710⟩,⟨⟨(R Z586 u16 16),(R Z5191 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1841,Z7398,Z1841,Z1841⟩,Z2764,Z4108⟩,⟨⟨(R Z985 u87 87),(R (R Z5482 u38 38) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z2101 u102 102),Z7628,(R Z2101 u102 102),(R Z2101 u102 102)⟩,Z2986,Z4684⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4914 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u23 Z1211 23) 24),(R (R Z6600 u64 64) u128 128),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,(R u45 Z2332 45),Z3373⟩,⟨⟨Z353,(R Z5070 u78 78),Z353,Z353⟩,⟨Z1519,Z7005,Z1519,Z1519⟩,(R u113 Z2604 113),Z3794⟩,⟨⟨(R u109 Z657 109),Z5221,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1884,Z7434,Z1884,Z1884⟩,(R u23 Z2797 23),(R Z4182 u78 78)⟩,⟨⟨(R u24 Z1008 24),Z5504,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2205,(R (R Z7753 u64 64) u128 128),Z2205,Z2205⟩,(R u107 Z3042 107),Z4747⟩⟩,⟨⟨⟨Z173,Z4936,Z173,Z173⟩,⟨(R u26 Z1319 26),Z6789,(R u26 Z1319 26),(R u26 Z1319 26)⟩,(R u109 (R u107 Z2421 107) 109),Z3462⟩,⟨⟨Z392,(R Z5101 u78 78),Z392,Z392⟩,⟨(R u96 Z1608 96),(R (R Z7151 u64 64) u128 128),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2661,Z3868⟩,⟨⟨(R u80 Z752 80),Z5304,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z2026,(R (R Z7460 u64 64) u128 128),Z2026,Z2026⟩,(R u24 Z2847 24),Z4296⟩,⟨⟨(R u93 Z1076 93),(R (R Z5823 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u107 Z2235 107),(R (R Z7811 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3099 u128 128),Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4812,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1130,Z5861,Z1130,Z1130⟩,(R u107 Z2274 107),Z3189⟩,⟨⟨(R u65 Z233 65),(R (R Z5032 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u27 (R u26 Z1416 26) 27),Z6908,(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,(R u113 Z2516 113),Z3632⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5179 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1781,Z7255,Z1781,Z1781⟩,(R u113 Z2712 113),(R (R Z4020 u38 38) u102 102)⟩,⟨⟨Z906,Z5410,Z906,Z906⟩,⟨Z2069,Z7584,Z2069,Z2069⟩,Z2942,Z4600⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4896,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),Z6316,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,(R u109 Z2316 109),(R Z3262 u128 128)⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z5053,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u93 Z1498 93),Z6962,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2551 113),Z3719⟩,⟨⟨(R Z591 u16 16),Z5201,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1853,Z7409,Z1853,Z1853⟩,Z2775,Z4120⟩,⟨⟨(R u24 Z990 24),(R (R Z5486 u38 38) u102 102),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7695,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2995 u90 90),Z4702⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4918 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z6710 u64 64) u128 128),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u45 Z2339 45),Z3382⟩,⟨⟨(R u24 Z363 24),(R Z5081 u78 78),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R (R Z1543 u29 29) u32 32),(R (R Z7030 u64 64) u128 128),(R (R Z1543 u29 29) u32 32),(R (R Z1543 u29 29) u32 32)⟩,(R u113 Z2614 113),Z3811⟩,⟨⟨Z688,Z5284,Z688,Z688⟩,⟨Z1888,Z7444,Z1888,Z1888⟩,Z2818,Z4192⟩,⟨⟨Z1024,Z5508,Z1024,Z1024⟩,⟨(R u43 Z2214 43),(R (R Z7762 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3074 u64 64),(R Z4751 u78 78)⟩⟩,⟨⟨⟨Z186,Z4950,Z186,Z186⟩,⟨(R u26 Z1323 26),Z6798,(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R (R Z2458 u16 16) u64 64),Z3467⟩,⟨⟨(R u1 Z423 1),(R Z5161 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 (R u80 Z1657 80) 96),Z7192,(R u96 (R u80 Z1657 80) 96),(R u96 (R u80 Z1657 80) 96)⟩,Z2666,Z3876⟩,⟨⟨(R u96 (R u80 Z809 80) 96),Z5308,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨Z2038,(R (R Z7488 u64 64) u128 128),Z2038,Z2038⟩,(R u24 Z2856 24),Z4306⟩,⟨⟨(R u24 Z1096 24),(R (R Z5827 u38 38) u102 102),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u107 Z2240 107),(R (R Z7841 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3103 u128 128),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,Z5867,Z1141,Z1141⟩,Z2294,(R Z3207 u128 128)⟩,⟨⟨Z261,Z5036,Z261,Z261⟩,⟨(R u27 Z1423 27),Z6933,(R u27 Z1423 27),(R u27 Z1423 27)⟩,(R u113 Z2520 113),Z3651⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z5183 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1807,(R (R Z7264 u64 64) u128 128),Z1807,Z1807⟩,(R u113 Z2719 113),(R Z4052 u78 78)⟩,⟨⟨(R Z931 u90 90),Z5416,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z2084,Z7599,Z2084,Z2084⟩,(R u26 Z2962 26),(R (R Z4628 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4900,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1160 23),Z6536,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 Z2323 109),Z3327⟩,⟨⟨(R u23 Z320 23),(R Z5057 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u93 Z1506 93),Z6969,(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2555 113),Z3759⟩,⟨⟨(R u80 Z608 80),Z5207,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1870,Z7414,Z1870,Z1870⟩,(R Z2783 u102 102),(R Z4130 u78 78)⟩,⟨⟨(R u24 Z996 24),Z5494,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2177,Z7723,Z2177,Z2177⟩,Z2999,Z4724⟩⟩,⟨⟨⟨Z152,Z4922,Z152,Z152⟩,⟨(R u26 Z1311 26),(R (R Z6730 u64 64) u128 128),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R (R Z2381 u78 78) u102 102),Z3434⟩,⟨⟨(R u24 Z372 24),(R Z5085 u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u96 Z1560 96),(R (R Z7052 u64 64) u128 128),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2628,Z3854⟩,⟨⟨(R Z695 u16 16),(R (R Z5289 u38 38) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1939 u102 102),Z7451,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R Z2835 u87 87),Z4234⟩,⟨⟨Z1031,Z5800,Z1031,Z1031⟩,⟨(R u43 Z2223 43),Z7771,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3078 u64 64),(R (R (R Z4760 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨Z190,Z4960,Z190,Z190⟩,⟨(R u26 Z1327 26),Z6810,(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u80 Z2479 80),Z3496⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5166 u38 38) u78 78) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7200,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2671,Z3882⟩,⟨⟨(R u96 (R u80 Z820 80) 96),Z5312,(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨Z2047,Z7523,Z2047,Z2047⟩,Z2872,Z4334⟩,⟨⟨Z1102,(R (R Z5831 u38 38) u102 102),Z1102,Z1102⟩,(R u43 Z2246 43),(R u109 Z3137 109),Z4783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23325 ok23325)
