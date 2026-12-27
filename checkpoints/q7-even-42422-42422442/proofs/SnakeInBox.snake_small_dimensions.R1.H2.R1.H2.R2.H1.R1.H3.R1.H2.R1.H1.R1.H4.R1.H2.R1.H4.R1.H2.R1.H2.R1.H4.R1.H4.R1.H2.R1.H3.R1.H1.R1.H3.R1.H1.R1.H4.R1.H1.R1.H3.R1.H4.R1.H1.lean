import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s35923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 954857689203769368) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668971721) (lf 9298086860234290741312) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 936845490254381104) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 756688309476966532) (lf 3473789) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 6936768500368374268044) (lf 105557411659804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353743) (lf 950360688390766642) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 129753378816036) (lf 17114718415) (lf 17114718415))) (node (node (lf 46731190542357) (lf 107212987334686) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228325399) (lf 8265006123018195828766) (lf 4228325399) (lf 4228325399)) (node (lf 1843417) (lf 8560117987306438590472) (lf 1843417) (lf 1843417)) (node (lf 17114783987) (lf 936852088934760504) (lf 17114783987) (lf 17114783987))) (node (node (lf 1279072873654468628) (lf 1008911876090257472) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 175926222979120) (lf 138550008840244) (lf 175926222979120) (lf 175926222979120)) (node (lf 876647) (lf 96766553096206) (lf 876647) (lf 876647)) (lf 3375377))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 8855301930079440338968) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315529797) (lf 8855446071655795523656) (lf 7315529797) (lf 7315529797)) (node (lf 16846266603) (lf 12751994942) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 107213927677976) (lf 1155085) (lf 1155085)) (node (lf 12819194023) (lf 954873077803057180) (lf 12819194023) (lf 12819194023)) (node (lf 102762089264516544363790356) (lf 5239505895649074839560) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 129753513033766) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 204823) (lf 107213927809064) (lf 204823) (lf 204823)) (node (lf 31339638497305) (lf 8855446048566051340318) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 7674485122781442850828) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 15839232108) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104910) (lf 1135020368882270286) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 1135020367338766414) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 10738630676) (lf 1597603) (lf 1597603)) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034123400) (lf 9298239960631389061144) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858267791) (lf 9372026976508780085344) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091621) (lf 6494001601647080685604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480971) (lf 11544059932) (lf 10671480971) (lf 10671480971)) (node (lf 62126769446953) (lf 1144037459110920220) (lf 62126769446953) (lf 62126769446953)) (node (lf 778263) (lf 846758102933078024) (lf 778263) (lf 778263)) (node (lf 111830139851395719213236274) (lf 7674674293757002055728) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 101715094462613) (lf 113262785298510) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126004373065187498) (lf 927833887449972776) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321693) (lf 90169349013516) (lf 6510321693) (lf 6510321693)) (node (lf 1711436586065756252) (lf 129756331606096) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 417827) (lf 711652306021744664) (lf 417827) (lf 417827)) (node (lf 6912811079) (lf 1080969471201902644) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 9002812830075578630164) (lf 16443613413) (lf 16443613413)) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3408241) (lf 10134610055) (lf 10134610055)) (node (lf 103915460059301) (lf 900812289282998300) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465225) (lf 122607358967856) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666995278) (lf 9002812838871671652388) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1225023082331226124) (lf 123151745310748) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 11289920812058490978322) (lf 954857689606422558) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023623) (lf 8560027915313891016712) (lf 2023623) (lf 2023623)) (node (lf 13724904574675183108148) (lf 127555160834096) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7969822186296669536392) (lf 123158389325876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 7822347321140702724136) (lf 12953575583) (lf 12953575583)) (node (lf 1827023) (lf 104463000387596) (lf 1827023) (lf 1827023)) (lf 14093884494345342271550)) (node (node (lf 11342766215) (lf 7379409281792660979736) (lf 11342766215) (lf 11342766215)) (node (lf 99135754527527676485877828) (lf 1144030862041055284) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 129752305074196) (lf 16040911015) (lf 16040911015)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1144008873553674264) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 9298113881832055013440) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145161) (lf 11812470832) (lf 16175145161) (lf 16175145161))) (node (node (lf 900812294652502148) (lf 3383707) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8707709974640019669132) (lf 123151745187868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131956429430990) (lf 950363987328352312) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856946257) (lf 8560081975002093977638) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83418980732527781374738436) (lf 927848736225869854) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512781245633052694) (lf 7822320294045380313118) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1777817) (lf 1044938476770623496) (lf 1777817) (lf 1777817)) (node (lf 16577798329) (lf 104465953177656) (lf 16577798329) (lf 16577798329))) (node (node (lf 10551960965571011592206) (lf 1080971125838446656) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115557171361) (lf 954868685662224448) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990885) (lf 114358739402766) (lf 1990885) (lf 1990885)) (lf 3490065))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 9298059816646293913624) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249124504285802479684) (lf 8855392031758801862734) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040943819) (lf 1044949473497514064) (lf 16040943819) (lf 16040943819))) (node (node (lf 237581) (lf 878307490654584856) (lf 237581) (lf 237581)) (node (lf 16040419471) (lf 1144024264971190300) (lf 16040419471) (lf 16040419471)) (node (lf 121510330671253) (lf 846753704886501384) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507191877809) (lf 97867943788586) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893319) (lf 900827139132686376) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 9372026940224896368670) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 6789068428839538032652) (lf 2056415) (lf 2056415)) (node (lf 16980599027) (lf 8560226103384309628990) (lf 16980599027) (lf 16980599027))) (node (node (lf 123705863954585) (lf 1080980471888609364) (lf 123705863954585) (lf 123705863954585)) (node (lf 6778593349) (lf 1135023665873649748) (lf 6778593349) (lf 6778593349)) (node (lf 7047258181) (lf 7674584206371291693076) (lf 7047258181) (lf 7047258181)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 1342130965958639626) (lf 94568603435036) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125297862) (lf 1004392885984198664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399416036) (lf 8560036937906308562980) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 927828394254614662) (lf 105557411520540) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879686313) (lf 774711505487986718) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038938879508502) (lf 738678308946083848) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 1044938479454978096) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954912905) (lf 123158389948512) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372394033306) (lf 1134999473396023336) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1024093) (lf 7010555458514021908492) (lf 1024093) (lf 1024093)) (node (lf 139104664527037) (lf 129757942218856) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1466531) (lf 864774695634042904) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 1008916274136809524) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 7674674278363839266836) (lf 16443547813) (lf 16443547813)) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884139) (lf 1080956277062172700) (lf 130304812884139) (lf 130304812884139)) (node (lf 6510223433) (lf 127558315409512) (lf 6510223433) (lf 6510223433)) (node (lf 16175194347) (lf 8560118002699601379364) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 131948912074780) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 1144008873956327454) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 6567788562548890320904) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 134152230699056) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080612379) (lf 138546787147828) (lf 2080612379) (lf 2080612379)) (node (lf 140200686117023) (lf 9371900844932887904296) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 8781587004781436207116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555359906676926)) (node (node (lf 1384489) (lf 9297870665461944008728) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 1135039055815114804) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 792723705108496420) (lf 1908841) (lf 1908841)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 1008889885857579032) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 9371954901322555981888) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855486620552901755048) (lf 936849888300892216) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 11879669903) (lf 900825483422728220) (lf 11879669903) (lf 11879669903)) (node (lf 942163) (lf 1540179) (lf 942163) (lf 942163)) (node (lf 62129856716849) (lf 8560118003799113007142) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83572884127876) (lf 1008913529518686238) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362543157) (lf 7822347315643144585246) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 114358336749576) (lf 680011) (lf 680011)) (node (lf 15638143161) (lf 134152767569976) (lf 15638143161) (lf 15638143161))) (node (node (lf 88521357615255) (lf 1135014321366990912) (lf 88521357615255) (lf 88521357615255)) (node (lf 869299194305118384) (lf 1144019870012129344) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 747685509006147604) (lf 1990887) (lf 1990887)) (lf 3375385))) (node (node (node (lf 4630618117) (lf 3539287) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 9371873814539030609944) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 9372026966613175435342) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1071984265401319528) (lf 1941613) (lf 1941613))) (node (node (lf 94567463469188) (lf 1008913529116033048) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040583311) (lf 1135020364117164060) (lf 16040583311) (lf 16040583311)) (node (lf 8117540287063797563540) (lf 8781280757807751200776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132506789224625) (lf 114360618450986) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 1134999473396146216) (lf 1253401) (lf 1253401)) (node (lf 12819341483) (lf 900814494748966952) (lf 12819341483) (lf 12819341483)) (node (lf 2056395) (lf 738678309214519308) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 114362363281476) (lf 17114816747) (lf 17114816747))) (node (node (lf 123156108132504) (lf 1144037461594194016) (lf 123156108132504) (lf 123156108132504)) (node (lf 117111478853765) (lf 1144037462198173792) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 8560036929110215540756) (lf 7315693605) (lf 7315693605)) (lf 3490079))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 927828389891653660) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 9127485448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399366828) (lf 6789194542823244169252) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3288457225) (lf 109962102112284) (lf 3288457225) (lf 3288457225)) (node (lf 16174686377) (lf 7822176178857304195102) (lf 16174686377) (lf 16174686377)) (node (lf 2023641) (lf 882793497022201864) (lf 2023641) (lf 2023641)) (node (lf 68727329415253) (lf 104465416306736) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 119309428007061) (lf 139651064365182) (lf 119309428007061) (lf 119309428007061)) (node (lf 139101174472877) (lf 7822284270745919422504) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980386013) (lf 97865930522636) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 134156257230956) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 125905692598437) (lf 1008889885857382424) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 954876376337989684) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1098981673104474132) (lf 7449927719) (lf 7449927719)) (lf 3178801))) (node (node (node (lf 4899151881) (lf 3252619) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577765) (lf 105564659515420) (lf 130304007577765) (lf 130304007577765)) (node (lf 794705) (lf 950357388916310052) (lf 794705) (lf 794705)) (node (lf 17114734831) (lf 101166076067876) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 138546787147804) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 954849988058710046) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288969) (lf 91268592222216) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980628) (lf 936852088532107314) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080595979) (lf 900827140743299136) (lf 2080595979) (lf 2080595979)) (node (lf 17114325151) (lf 9372026945722454507560) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 129751768203276) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227907)) (node (node (lf 57727112241189) (lf 7084306412609045069848) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 7822320312737077985344) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040680) (lf 1044925284241702948) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 7379562404179991855128) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772278987) (lf 8855365006862502707272) (lf 15772278987) (lf 15772278987)) (node (lf 7449960523) (lf 107764757299268) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624254603) (lf 89620398440472) (lf 13624254603) (lf 13624254603)) (node (lf 16040468647) (lf 1080969471201902620) (lf 16040468647) (lf 16040468647)) (node (lf 1728659) (lf 14966980688) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 1044938478783889446) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 116558232961156) (lf 1135014319085289502) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362543129) (lf 8265096195010743402526) (lf 4362543129) (lf 4362543129)) (node (lf 614427) (lf 134149546344456) (lf 614427) (lf 614427)) (node (lf 1108019664322756792) (lf 13154877508) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 105014166282383) (lf 1135017070347386952) (lf 105014166282383) (lf 105014166282383)) (node (lf 869298094524989600) (lf 1135017068803883080) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1925315) (lf 855771900063236116) (lf 1925315) (lf 1925315)) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 9371900836136794882072) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465358) (lf 9371954912317672259668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 1099008062188847212) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 89620801110044) (lf 1171471) (lf 1171471)) (node (lf 1071961176731369614) (lf 1135023662652096540) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 729159) (lf 7010402333927667777544) (lf 729159) (lf 729159)) (node (lf 1085498367919390896) (lf 846774598292095024) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10330573028832560988180) (lf 13087637556) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685041819) (lf 1080958479844114472) (lf 12685041819) (lf 12685041819)) (node (lf 1810525) (lf 1062937482385784844) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8707908152260916215888) (lf 2072701) (lf 2072701))) (node (node (lf 123158188531864) (lf 1135039060579942512) (lf 123158188531864) (lf 123158188531864)) (node (lf 8412670170696942895236) (lf 900825483422728244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 96766955749396) (lf 15906709733) (lf 15906709733)) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3162479) (lf 9597689991) (lf 9597689991)) (node (lf 1925291) (lf 1134993975837704220) (lf 1925291) (lf 1925291)) (node (lf 7583965263) (lf 950373879980359692) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 96768029491236) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435924489) (lf 116559171977244) (lf 5435924489) (lf 5435924489)) (node (lf 132504104607917) (lf 94568603615262) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728663) (lf 6125057697579801018376) (lf 1728663) (lf 1728663)) (node (lf 68727329300533) (lf 8781587024572645507120) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 119309428007049) (lf 113260637044788) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523358271) (lf 9371810772940340330536) (lf 8523358271) (lf 8523358271)) (node (lf 778319) (lf 1044938477039058956) (lf 778319) (lf 778319)) (lf 2089087)) (node (node (lf 1026913085091496068) (lf 6198817661073102192664) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874309) (lf 1144027563506122804) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 107762072190996) (lf 15638257863) (lf 15638257863)) (lf 3195187))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915460010125) (lf 123156845821980) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965257) (lf 14966620196) (lf 7583965257) (lf 7583965257)) (node (lf 16040943823) (lf 12617809956) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 878294296917508126) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 1144001175226843166) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368585) (lf 8560081958509419560968) (lf 14564368585) (lf 14564368585)) (node (lf 1040503) (lf 114361155321906) (lf 1040503) (lf 1040503))) (node (node (lf 1269907) (lf 954868685058244672) (lf 1269907) (lf 1269907)) (node (lf 1441187619047669808) (lf 113261241024564) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8302034753247350751392) (lf 936836692953399310) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326211)) (node (node (lf 31338833174537) (lf 94568200962072) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 9371846814931498893376) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 828755800662409258) (lf 132506789404873) (lf 132506789404873)) (lf 3260741))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 57727649128485) (lf 1008900884732313624) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311039013001) (lf 9371873836529263165504) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388457) (lf 1044931881311469616) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900803497552822404) (lf 3506557) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 109955995041820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353737) (lf 1098994319501459506) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 134151425392676) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801155093) (lf 864780749256523806) (lf 46732801155093) (lf 46732801155093)) (node (lf 7986470969) (lf 8855301933377975222302) (lf 7986470969) (lf 7986470969)) (node (lf 15101272217) (lf 101164197019656) (lf 15101272217) (lf 15101272217)) (node (lf 17114783975) (lf 1062952878501363768) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279072873654468620) (lf 1008913531800387648) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691421857) (lf 139649520484404) (lf 106115691421857) (lf 106115691421857)) (node (lf 106994141370981130044981282) (lf 12617629710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408145))) (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 9298023787849274884120) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436383245) (lf 9371954905720602493000) (lf 5436383245) (lf 5436383245)) (node (lf 15906726091) (lf 1062957274937262148) (lf 15906726091) (lf 15906726091))) (node (node (lf 106507) (lf 89620398637080) (lf 106507) (lf 106507)) (node (lf 11476983951) (lf 1008916274136809500) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632852) (lf 5460866824533992112136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 134151559610406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253975) (lf 107213658423336) (lf 253975) (lf 253975)) (node (lf 35737953443865) (lf 9298167906335885885470) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 78074720927756) (lf 2056413) (lf 2056413)) (node (lf 8523833459) (lf 15973449838) (lf 8523833459) (lf 8523833459))) (node (node (lf 8191210140627843072142) (lf 1144027568137027662) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663171) (lf 1144027566593523790) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 6567779561946705330196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473693))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034107016) (lf 9372026936926361485336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131405666967695) (lf 9372081019704308629600) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 6789149506826970382372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892706443) (lf 13087637532) (lf 13892706443) (lf 13892706443)) (node (lf 7583703081) (lf 1135039055815114780) (lf 7583703081) (lf 7583703081)) (node (lf 974919) (lf 7231790284410349322248) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 8560118009296671146032) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520954929289) (lf 116559776604244) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126004373065187482) (lf 954855485616848936) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 761941) (lf 846767998806310924) (lf 761941) (lf 761941)) (node (lf 1711436586065690716) (lf 130855843250256) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1351843) (lf 756688302966538264) (lf 1351843) (lf 1351843)) (node (lf 4899528711) (lf 1135012667535654964) (lf 4899528711) (lf 4899528711)) (node (lf 15906676933) (lf 97866467393556) (lf 15906676933) (lf 15906676933)) (lf 3227943))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 927833887449874460) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 14966816928) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584176538450182222) (lf 97867541135396) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1225023082331226120) (lf 123158389325852) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16308920467) (lf 1008900885134966814) (lf 16308920467) (lf 16308920467)) (node (lf 1630359) (lf 8781388844198808289288) (lf 1630359) (lf 1630359)) (node (lf 16980549875) (lf 8781713125362212110384) (lf 16980549875) (lf 16980549875))) (node (node (lf 7969822190145161576584) (lf 131954482479156) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114341567) (lf 8265069178910537269288) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 7674728317161321299980) (lf 2089183) (lf 2089183)) (lf 115457101795695841518534718)) (node (node (lf 15503532199) (lf 7822131139562495524888) (lf 15503532199) (lf 15503532199)) (node (lf 99135164195684672269221896) (lf 1080987063388209204) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 130851816718356) (lf 16577781927) (lf 16577781927)) (lf 3506487)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 864774695634239512) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560226109437932765320) (lf 9371900858127027437632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145129) (lf 828760198708920370) (lf 16175145129) (lf 16175145129))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 131948911951900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080987069898670280) (lf 1098994319904112696) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 96768163708966) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 83418980840616371656237060) (lf 954852741804097566) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11437512784544570589206) (lf 8855337962174994251806) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 761931) (lf 12617580552) (lf 761931) (lf 761931)) (node (lf 16443580633) (lf 107764488110136) (lf 16443580633) (lf 16443580633))) (node (node (lf 10551960982613777399830) (lf 1135012667535654947) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557105825) (lf 1008911881190768704) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876163) (lf 129751902421006) (lf 1876163) (lf 1876163)) (lf 3522833))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289445) (lf 9371846792941266337816) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249052440094292082700) (lf 9298113889528636407886) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040943787) (lf 1098992669026058320) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946263557) (lf 900827138058944536) (lf 1946263557) (lf 1946263557)) (node (lf 12819161231) (lf 954876376337989660) (lf 12819161231) (lf 12819161231)) (node (lf 134705007206549) (lf 7010393326728413020168) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856721) (lf 101166478721066) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671546515) (lf 954870334661230632) (lf 10671546515) (lf 10671546515)) (node (lf 12416524441) (lf 9372080983420424912926) (lf 12416524441) (lf 12416524441)) (node (lf 1826971) (lf 846758103201513484) (lf 1826971) (lf 1826971)) (node (lf 16980599019) (lf 127556100358206) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454623) (lf 1144030866671910996) (lf 123708011454623) (lf 123708011454623)) (node (lf 6778691653) (lf 1144030865128407124) (lf 6778691653) (lf 6778691653)) (node (lf 7047258149) (lf 9002749779680795328532) (lf 7047258149) (lf 7047258149)) (lf 3408159))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (node (lf 1342130965958639626) (lf 86864908501020) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8191291231262545068174) (lf 1004399483054063624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152620) (lf 8707610890496253411364) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1006739465) (lf 105564055535644) (lf 1006739465) (lf 1006739465)) (node (lf 12953460909) (lf 756691602306826270) (lf 12953460909) (lf 12953460909)) (node (lf 1777875) (lf 747685508200841224) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 1062952877964492848) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715631349909) (lf 131954482970736) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559213) (lf 1144006672784982056) (lf 12953559213) (lf 12953559213)) (node (lf 761885) (lf 7674638245168773726220) (lf 761885) (lf 761885)) (node (lf 139104664395965) (lf 130857453863016) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10773348921001831055364) (lf 900803493189877784) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512007) (lf 1080973869248479284) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 9002839851673342902292) (lf 15369543845) (lf 15369543845)) (lf 3195179))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 1134999473395925020) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965257) (lf 1728672) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735783) (lf 8707691955289546227748) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3422724115) (lf 131954482479132) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 864777994169122846) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288981) (lf 846767998537875464) (lf 6510288981) (lf 6510288981)) (node (lf 16980549845) (lf 7674674294856513683506) (lf 16980549845) (lf 16980549845))) (node (node (lf 1946378259) (lf 138551552344116) (lf 1946378259) (lf 1946378259)) (node (lf 1564831) (lf 8855446054063609479208) (lf 1564831) (lf 1564831)) (node (lf 12986944728738600517712) (lf 9002947933666353479692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148553160883421374)) (node (node (lf 26940786663461) (lf 9371657641756916432920) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 1144046255204073524) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454243881) (lf 801730904363253796) (lf 62129454243881) (lf 62129454243881)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1138823) (lf 1138823)) (node (lf 97318121824421) (lf 1080947480969248792) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 9298239982621621616704) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1044936279357980728) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 16040468651) (lf 927847081589604380) (lf 16040468651) (lf 16040468651)) (node (lf 1745107) (lf 1728700) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 8707691956389057855526) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954846693886673028) (lf 1080953531370700830) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639465) (lf 8265069173412979130398) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 8781695088973470040072) (lf 1007699) (lf 1007699)) (node (lf 135256306680024) (lf 12752224318) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 88521357615247) (lf 1144019869408149568) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194305118368) (lf 954873083708735560) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892547) (lf 792721505279934484) (lf 1892547) (lf 1892547)) (lf 3408153))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222793) (lf 8265096191712208519192) (lf 101716705222793) (lf 101716705222793)) (node (lf 61028331806735) (lf 9372081009808703979598) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389501035) (lf 1099005863165591656) (lf 8389501035) (lf 8389501035))) (node (node (lf 11543879818) (lf 1080971123154092056) (lf 11543879818) (lf 11543879818)) (node (lf 855780697633505422) (lf 1144027563506122780) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 9003002018649834406036) (lf 76974940848136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 127554758180906) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759285257) (lf 1135014319756378152) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819341467) (lf 927836092513239080) (lf 12819341467) (lf 12819341467)) (node (lf 1663131) (lf 792721504743063564) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 129755526299716) (lf 2089211) (lf 2089211))) (node (node (lf 1008911880453079192) (lf 1144037463741677664) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1026937276696404162) (lf 1135039059036438640) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 93468420816916) (lf 7852564549) (lf 7852564549)) (lf 3522847))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 954849988058529820) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 14161084424) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 846773497975144484) (lf 1957999) (lf 1957999))) (node (node (lf 5435940873) (lf 109964249595932) (lf 5435940873) (lf 5435940873)) (node (lf 16174817457) (lf 8264898036627138740254) (lf 16174817457) (lf 16174817457)) (node (lf 1777815) (lf 936836692550746120) (lf 1777815) (lf 1777815)) (node (lf 68727329415221) (lf 107763951239216) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101715631349897) (lf 105564055535668) (lf 101715631349897) (lf 101715631349897)) (node (lf 138551351550124) (lf 8265006128515753967656) (lf 138551351550124) (lf 138551351550124)) (node (lf 16980353237) (lf 846777894411108364) (lf 16980353237) (lf 16980353237)) (node (lf 1139548160517701820) (lf 134156391448686) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 774711505958748292) (lf 1080947480969052184) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535120453701) (lf 1008919572671742004) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 12617678868) (lf 6912794663) (lf 6912794663)) (lf 3211569))) (node (node (node (lf 4899282953) (lf 3449251) (lf 4899282953) (lf 4899282953)) (node (lf 103915728511117) (lf 109962706092060) (lf 103915728511117) (lf 103915728511117)) (node (lf 925777) (lf 950360687451242532) (lf 925777) (lf 925777)) (node (lf 16175194319) (lf 936852087592583204) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 138551552344092) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 1008893184392462366) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288921) (lf 6789194527430081380360) (lf 6510288921) (lf 6510288921)) (node (lf 2023543) (lf 1098981675117740082) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 927847087293972544) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 9372080988917983051816) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 130851279847436) (lf 123709890896033) (lf 123709890896033)) (lf 3252619)) (node (node (lf 31339370061863) (lf 7822176175558769311768) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 11007164452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 101716705222823) (lf 7600923333064909127704) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893197963) (lf 9371873840927309676616) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 1540256) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403045515) (lf 107212584484888) (lf 10403045515) (lf 10403045515)) (node (lf 12819243151) (lf 1135012667535654940) (lf 12819243151) (lf 12819243151)) (node (lf 1744981) (lf 15571083368) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 12617826342) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 116558434312324) (lf 1144003926154002462) (lf 116558434312324) (lf 116558434312324)) (node (lf 3825541145) (lf 8855392005370522796062) (lf 3825541145) (lf 3825541145)) (node (lf 1007643) (lf 720654015100207116) (lf 1007643) (lf 1007643)) (node (lf 135255501242552) (lf 1044949475376562256) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 105014031999119) (lf 1144024269602144328) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 1144024268058640456) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 882793497827508244) (lf 1925283) (lf 1925283)) (lf 3522841))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 6789194545579406164104) (lf 8855446045267516456984) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100949364644900102929432590) (lf 9298239993616737894484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 15839002732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080497675) (lf 107212987154460) (lf 2080497675) (lf 2080497675)) (node (lf 1071961176731336846) (lf 1144030862041055260) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 974937) (lf 78074452492296) (lf 974937) (lf 974937)) (node (lf 1085498367650955440) (lf 7674647272159237783600) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10330573028832560988168) (lf 105564660326464) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16845873331) (lf 1135001675372658728) (lf 16845873331) (lf 16845873331)) (node (lf 6510321749) (lf 1071944681640542220) (lf 6510321749) (lf 6510321749)) (node (lf 68727732084845) (lf 8781695128555888640080) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 303139) (lf 1144046259834699888) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 927847081589604404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 6789203541226405904404) (lf 16443580645) (lf 16443580645)) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292645) (lf 1144001175226662940) (lf 97318390292645) (lf 97318390292645)) (node (lf 663631) (lf 122606285078542) (lf 663631) (lf 663631)) (node (lf 69826438324303) (lf 6789203550022498926628) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436219405) (lf 116561319460892) (lf 5436219405) (lf 5436219405)) (node (lf 132504104607913) (lf 864785697058848798) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827015) (lf 6493992579054663139336) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 114361021104176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6789122479188201341064) (lf 113262784528436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823350956063) (lf 7822320299542938452008) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 1062952875548573708) (lf 1040479) (lf 1040479)) (lf 14093884496544902529118)) (node (node (lf 1026915284114751620) (lf 774706007527112728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 1008922871206674484) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 8560226080294565445652) (lf 15638257831) (lf 15638257831)) (lf 3227955))) (node (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812884133) (lf 131952938975260) (lf 130304812884133) (lf 130304812884133)) (node (lf 7584096337) (lf 14161362986) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452495) (lf 114360215797796) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 15944596496403) (lf 94568940027934) (lf 15944596496403) (lf 15944596496403)) (node (lf 11363716797751741415444) (lf 7379562407478526738462) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777877) (lf 96766150443016) (lf 1777877) (lf 1777877)) (node (lf 2023667) (lf 129754318340146) (lf 2023667) (lf 2023667))) (node (node (lf 1269899) (lf 954870336271843392) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 116559775957044) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714764448) (lf 10738581518) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3350935)) (node (node (lf 57728185999399) (lf 864785696656195608) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 7822347334334842257472) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 936842191719497770) (lf 15638257865) (lf 15638257865)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 90119) (lf 90119)) (node (lf 31338833158153) (lf 1080958478770372632) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 8265096213702441074752) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 1062946279820984368) (lf 15638241481) (lf 15638241481))) (node (node (lf 900812293645844612) (lf 3539325) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707655931444491223180) (lf 113254932578332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159329751240) (lf 14161428530) (lf 123159329751240) (lf 123159329751240)) (node (lf 1974385) (lf 6789194543922755797030) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509573) (lf 878307491057238046) (lf 46731190509573) (lf 46731190509573)) (node (lf 7986421799) (lf 9298023791147809767454) (lf 7986421799) (lf 7986421799)) (node (lf 1777865) (lf 882808890184990728) (lf 1777865) (lf 1777865)) (node (lf 16577896681) (lf 1098981675520393272) (lf 16577896681) (lf 16577896681))) (node (node (lf 1279072873654419468) (lf 1080969474624847936) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691389089) (lf 900825490133680192) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 107761669537806) (lf 1892581) (lf 1892581)) (lf 3440913))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 9371810764144247308312) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315529741) (lf 9372026963314640552008) (lf 7315529741) (lf 7315529741)) (node (lf 15906726059) (lf 1071964474192019524) (lf 15906726059) (lf 15906726059))) (node (node (lf 1946263557) (lf 107212584681496) (lf 1946263557) (lf 1946263557)) (node (lf 16040419495) (lf 1080973869248479260) (lf 16040419495) (lf 16040419495)) (node (lf 102762974726246480931749908) (lf 720652915320127496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107217) (lf 8560081977201117233194) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893331) (lf 864783498371137576) (lf 10268893331) (lf 10268893331)) (node (lf 106115288604825) (lf 9371954882630858309662) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810587) (lf 720657313635139596) (lf 1810587) (lf 1810587)) (node (lf 8523833451) (lf 16376103028) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140077751713934) (lf 1008922875703066708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 1008922876307046484) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 6789140490831622602772) (lf 1876069) (lf 1876069)) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 163830118498314) (lf 9372080980121890029592) (lf 163830118498314) (lf 163830118498314)) (node (lf 131405532717199) (lf 9372081028500401651824) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 846768000416923684) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480967) (lf 10939170844) (lf 10671480967) (lf 10671480967)) (node (lf 7583834161) (lf 1144046255204073500) (lf 7583834161) (lf 7583834161)) (node (lf 581655) (lf 8559955857719852957704) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 101166881374256) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715631349911) (lf 116561320181844) (lf 101715631349911) (lf 101715631349911)) (node (lf 1126004373065121946) (lf 1008898681950601256) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389369941) (lf 91268860657676) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 134154378182736) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368227) (lf 94568200765464) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 1144019866924613684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 846777894947979284) (lf 15906676901) (lf 15906676901)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 954855485616750620) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223439) (lf 116012436684880) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735787) (lf 846777896021721124) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023082331209736) (lf 131948911812636) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 133052920774802) (lf 1080958479173025822) (lf 133052920774802) (lf 133052920774802)) (node (lf 2023575) (lf 90169080578056) (lf 2023575) (lf 2023575)) (node (lf 16443662549) (lf 129754184122416) (lf 16443662549) (lf 16443662549))) (node (node (lf 7969822190145161560200) (lf 138546787024931) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575583) (lf 8265096200508301541416) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 107761535320076) (lf 1826975) (lf 1826975)) (lf 1148555360443678942)) (node (node (lf 15503515783) (lf 8264852997332330070040) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877768) (lf 1135030259721961524) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 134150351650836) (lf 15503777959) (lf 15503777959)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 927825091356950552) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 8855446067257749012544) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 936846589766008882) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 11879669927) (lf 138546787024924) (lf 11879669927) (lf 11879669927)) (node (lf 131956429430984) (lf 14161477688) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856913489) (lf 8560090982201348735014) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235091) (lf 954870333990141982) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544167936022) (lf 9298059819944828796958) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1007709) (lf 104462731952136) (lf 1007709) (lf 1007709)) (node (lf 16443580601) (lf 114361557975096) (lf 16443580601) (lf 16443580601))) (node (node (lf 10551960982613777399822) (lf 1135012670153392192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288670369) (lf 1080969475228827712) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876131) (lf 130851414065166) (lf 1876131) (lf 1876131)) (lf 3178773))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 7822347312344609701912) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285802479628) (lf 8855446074954330406990) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 15772246187) (lf 13959954512) (lf 15772246187) (lf 15772246187))) (node (node (lf 94567463469188) (lf 927848735823216664) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040583335) (lf 1008919572671741980) (lf 16040583335) (lf 16040583335)) (node (lf 134704470204565) (lf 7231754255613330292744) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 12617859114) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546503) (lf 1008913530189774888) (lf 10671546503) (lf 10671546503)) (node (lf 105565532782744) (lf 94569274703912) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056403) (lf 7231790286609372577804) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 129755123646526) (lf 2072827) (lf 2072827))) (node (node (lf 123708011454617) (lf 1080987068958376032) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115941660810297348) (lf 1080987067414872160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 90169885884436) (lf 7852630117) (lf 7852630117)) (lf 3440927))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417387) (lf 864777994168942620) (lf 1417387) (lf 1417387)) (node (lf 8781650092566125297806) (lf 950367282642059272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399415980) (lf 8781397866791225835556) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 3288457229) (lf 105557613084700) (lf 3288457229) (lf 3288457229)) (node (lf 16174686381) (lf 7084306415907579953182) (lf 16174686381) (lf 16174686381)) (node (lf 1827033) (lf 792721504474628104) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 1071960077219250224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307817394325) (lf 138551552737404) (lf 119307817394325) (lf 119307817394325)) (node (lf 16980123837) (lf 7379562412976084877352) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 8707655913298387664908) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703836) (lf 134155988795496) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10773348927598900822020) (lf 927825091356753944) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893165191) (lf 1135017065582231604) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 101165002326036) (lf 7449944167) (lf 7449944167)) (lf 3244331))) (node (node (node (lf 1677795335) (lf 3178869) (lf 1677795335) (lf 1677795335)) (node (lf 103915728511141) (lf 1144006672784883740) (lf 103915728511141) (lf 103915728511141)) (node (lf 663625) (lf 1826976) (lf 663625) (lf 663625)) (node (lf 16175194343) (lf 8781478931584518651940) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422773267) (lf 138546786885660) (lf 3422773267) (lf 3422773267)) (node (lf 29140480991253) (lf 900806791724957726) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 8560036922513145774088) (lf 5973385289) (lf 5973385289)) (node (lf 16443547861) (lf 9002839868166017318962) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946378251) (lf 139648916504628) (lf 1946378251) (lf 1946378251)) (node (lf 2089151) (lf 9298167911833444024360) (lf 2089151) (lf 2089151)) (node (lf 1585320401457348696) (lf 114358605185036) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 31338833174565) (lf 774711505085333528) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 1144052852273938484) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 828752502127525924) (lf 62129453998121) (lf 62129453998121)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 1134990677303001112) (lf 101716168335525) (lf 101716168335525)) (node (lf 647243) (lf 9372026958916594040896) (lf 647243) (lf 647243)) (node (lf 7449976939) (lf 1071957877122252856) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 13086515228) (lf 10403029131) (lf 10403029131)) (node (lf 12819243175) (lf 954868679756480540) (lf 12819243175) (lf 12819243175)) (node (lf 1728707) (lf 1540191) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 8781478932684030279718) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 116558434312338) (lf 1080971123556745246) (lf 116558434312338) (lf 116558434312338)) (node (lf 3825639449) (lf 9298086841542593069086) (lf 3825639449) (lf 3825639449)) (node (lf 679963) (lf 127552476479496) (lf 679963) (lf 679963)) (node (lf 135256306679992) (lf 936856487249707076) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 105014166282395) (lf 1144021520621748288) (lf 105014166282395) (lf 105014166282395)) (node (lf 869299194305052832) (lf 1008916279237279816) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892515) (lf 801728704534691860) (lf 1892515) (lf 1892515)) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 128105521225897) (lf 8855392002071987912728) (lf 128105521225897) (lf 128105521225897)) (node (lf 100949364644900102929465414) (lf 8855446078252865290324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 15570567272) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 94567463469188) (lf 1135014318682636312) (lf 94567463469188) (lf 94567463469188)) (node (lf 1071961176731369638) (lf 1008922871206674460) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9002984002601856041108) (lf 720654014831771656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587504) (lf 129753781469226) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330428896601853558792) (lf 1144021519011135528) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16845889725) (lf 954857690277511208) (lf 16845889725) (lf 16845889725)) (node (lf 2056347) (lf 882793497290637324) (lf 2056347) (lf 2056347)) (node (lf 2056435) (lf 130855037943876) (lf 2056435) (lf 2056435))) (node (node (lf 123158188531870) (lf 1135039055815114787) (lf 123158188531870) (lf 123158188531870)) (node (lf 954873085387358340) (lf 1144046258291196016) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564517) (lf 846773496901402644) (lf 7852564517) (lf 7852564517)) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 1008893184392282140) (lf 15772000427) (lf 15772000427)) (node (lf 5436465225) (lf 14966390792) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574827) (lf 7674638258362913259556) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5436219407) (lf 113260637044764) (lf 5436219407) (lf 5436219407)) (node (lf 106114751766697) (lf 9297915704756752678942) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728711) (lf 1044923083607834632) (lf 1728711) (lf 1728711)) (node (lf 64329148440629) (lf 8560226095687728234544) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 119307817394313) (lf 107215269134388) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564735) (lf 8855301938875533361192) (lf 1564735) (lf 1564735)) (node (lf 138553499295956) (lf 101164465455116) (lf 138553499295956) (lf 138553499295956)) (lf 9335178535360133824700)) (node (node (lf 1026915284316102818) (lf 1134990677302804504) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259987013) (lf 1080977167783411764) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 104463537258516) (lf 16040927463) (lf 16040927463)) (lf 3244337))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812916909) (lf 113261241024540) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192777) (lf 1044957720103157796) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 1044938478649671716) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013723795) (lf 139648916504604) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 1080950779504132126) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973286937) (lf 846773496096096264) (lf 5973286937) (lf 5973286937)) (node (lf 8523800691) (lf 12617924658) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671579275) (lf 927847081589628992) (lf 10671579275) (lf 10671579275)) (node (lf 35738356228145) (lf 105564659515444) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709622460577) (lf 134149814779916) (lf 123709622460577) (lf 123709622460577)) (lf 3285391)) (node (node (lf 26940786663433) (lf 9297915701458217795608) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013061) (lf 8855337980866691924032) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282128667113555558440) (lf 1044926383753330726) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 97318121824393) (lf 7822284261949826400280) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053955576127045770) (lf 9298113886230101524552) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 936853186835775550) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 878288798956634136) (lf 13624270987) (lf 13624270987)) (node (lf 16040583345) (lf 1144019866924613660) (lf 16040583345) (lf 16040583345)) (node (lf 64327135043605) (lf 15839518828) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 8781695105466144456742) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 1144021518340046878) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 9298113863140357341214) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608356753915930) (lf 6493893502061884063756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134155989614776) (lf 13960183888) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 8191075032088930599054) (lf 954876383787122766) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 565315) (lf 954876382243618894) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 936836693356052500) (lf 1990851) (lf 1990851)) (lf 3375389))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 9298167903037351002136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644899552838074382) (lf 9372026969911710318676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873069) (lf 15973220462) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080497671) (lf 92369915805724) (lf 2080497671) (lf 2080497671)) (node (lf 1450033) (lf 1080987063388209180) (lf 1450033) (lf 1450033)) (node (lf 729111) (lf 720657313366704136) (lf 729111) (lf 729111)) (node (lf 1085497268139327664) (lf 97868346441776) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10330573028832560971784) (lf 107215270019136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819259547) (lf 1144008874627416104) (lf 12819259547) (lf 12819259547)) (node (lf 794717) (lf 10738565132) (lf 794717) (lf 794717)) (node (lf 14020088513050675347548) (lf 127557308317776) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 319523) (lf 1144052854756982908) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 954868679756480564) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 846774596413046804) (lf 15638241477) (lf 15638241477)) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292621) (lf 94569274605596) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 122606553661476) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 846774597486788644) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219401) (lf 123151745048604) (lf 5436219401) (lf 5436219401)) (node (lf 1080969475564863656) (lf 900814494077878302) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023647) (lf 6789140484234552836104) (lf 2023647) (lf 2023647)) (node (lf 64328208916533) (lf 8707908134668730171440) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 7969714099905612644488) (lf 116561319460916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8523341855) (lf 8265042157312772997160) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 12617613324) (lf 778271) (lf 778271)) (lf 14093884496544902398014)) (node (node (lf 1368103) (lf 711652307498156056) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1080980466318344244) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 114359142055956) (lf 16577847527) (lf 16577847527)) (lf 3424565))) (node (node (node (lf 110512261111941) (lf 3416479) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739076749) (lf 138550008840220) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 1044957720908464176) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 8781695104366632828964) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190509587) (lf 107213927727134) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228325427) (lf 7600923336363444011038) (lf 4228325427) (lf 4228325427)) (node (lf 14564368537) (lf 8560090965708674318344) (lf 14564368537) (lf 14564368537)) (node (lf 2089207) (lf 134152364916786) (lf 2089207) (lf 2089207))) (node (node (lf 1279038238836817932) (lf 1008911876090232867) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 123156845822004) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714698912) (lf 7010555459613533536270) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3547567)) (node (node (lf 57727112241161) (lf 900814493675225112) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 8265069192104676802624) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257833) (lf 11409817642) (lf 15638257833) (lf 15638257833)) (lf 3342663))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1135001674298916888) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 8855392024062220468288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241449) (lf 1071953479075741744) (lf 15638241449) (lf 15638241449))) (node (node (lf 900812294652502150) (lf 3359103) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8707709976289488486540) (lf 116553870114844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131955422773448) (lf 14966734898) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856946281) (lf 7674638259462424887334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 900827138461597726) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544570687510) (lf 9371810767442782191646) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 14564270233) (lf 936852085713534984) (lf 14564270233) (lf 14564270233)) (node (lf 16577896633) (lf 12617973816) (lf 16577896633) (lf 16577896633))) (node (node (lf 1302559) (lf 1080969471201927232) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 927847087897952320) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925349) (lf 8707800029585975410702) (lf 1925349) (lf 1925349)) (lf 3457297))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 7822320290746845429784) (lf 101716705222821) (lf 101716705222821)) (node (lf 7315431437) (lf 9372081006510169096264) (lf 7315431437) (lf 7315431437)) (node (lf 16846282987) (lf 13154648132) (lf 16846282987) (lf 16846282987))) (node (node (lf 106501) (lf 864780748853870616) (lf 106501) (lf 106501)) (node (lf 12819193999) (lf 1135017065582231580) (lf 12819193999) (lf 12819193999)) (node (lf 134705007206597) (lf 6493884492663606050824) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192074449) (lf 96768432144426) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671562903) (lf 878307491728326696) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 9298239963929923944478) (lf 12953526441) (lf 12953526441)) (node (lf 1827019) (lf 6124985642184786214924) (lf 1827019) (lf 1827019)) (node (lf 17114833147) (lf 107764890763326) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910169) (lf 1008922877850550356) (lf 106113677910169) (lf 106113677910169)) (node (lf 5704851525) (lf 1080980470345105492) (lf 5704851525) (lf 5704851525)) (node (lf 7315726437) (lf 846766899831537684) (lf 7315726437) (lf 7315726437)) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 163834346430498) (lf 756691601501437980) (lf 163834346430498) (lf 163834346430498)) (node (lf 131405532684431) (lf 630578720192692232) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 7674593222366639472676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892837519) (lf 13086654492) (lf 13892837519) (lf 13892837519)) (node (lf 1369155863667154984) (lf 1144052852273938460) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 974871) (lf 81372987424776) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 936852088397889584) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462601) (lf 123156846370912) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126003272882405530) (lf 1080956277062271016) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6241820701) (lf 846773496364531724) (lf 6241820701) (lf 6241820701)) (node (lf 1711436585663037532) (lf 8781713156148537688168) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1400995) (lf 83566373601304) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 927851479636181044) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 7010591491709087449108) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (node (lf 103915460059277) (lf 1008898681950502940) (lf 103915460059277) (lf 103915460059277)) (node (lf 7583965263) (lf 122609506451536) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090831) (lf 7674674287159932289060) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1204243) (lf 131952334995484) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 1135001674701570078) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002143725928598) (lf 6494001586253917896712) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664576213) (lf 130853695766576) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269787) (lf 138549404860468) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 8855392010868080934952) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 8707800028486463782924) (lf 1843297) (lf 1843297)) (lf 1148555360443547838)) (node (node (lf 1035920284480454790) (lf 8855148807692109463576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485861384) (lf 1144037459110920244) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 747687708834709540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 954846689523826712) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 9298167925027583557696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638012073) (lf 11946688562) (lf 15638012073) (lf 15638012073))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 12819243179) (lf 139646432870428) (lf 12819243179) (lf 12819243179)) (node (lf 696403) (lf 14966784056) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 7674674288259443916838) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235077) (lf 1008895937332641822) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 9371846796239801221150) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 7674728314962298044424) (lf 761883) (lf 761883)) (node (lf 16443449529) (lf 127555697705016) (lf 16443449529) (lf 16443449529))) (node (node (lf 10551960982613777367054) (lf 1135012667535679552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7121298999747529801888) (lf 1135012670757371968) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925351) (lf 738678309751390228) (lf 1925351) (lf 1925351)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 9298086838244058185752) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285802430476) (lf 9371954909019137376334) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 9224444023324234301610) (lf 1062977066146562152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9463480452) (lf 954870333587488792) (lf 9463480452) (lf 9463480452)) (node (lf 16040386703) (lf 1080977167783411740) (lf 16040386703) (lf 16040386703)) (node (lf 9003002018649834406084) (lf 8559919828922833928200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 107763548586026) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 711652314142883974) (lf 1134999473395925027) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819341491) (lf 864785697729937448) (lf 12819341491) (lf 12819341491)) (node (lf 1728667) (lf 81373255860236) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 130854635290686) (lf 17114816755) (lf 17114816755))) (node (node (lf 105563922088088) (lf 1135030264486920288) (lf 105563922088088) (lf 105563922088088)) (node (lf 125908377215173) (lf 1135030262943416416) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 7674593213570546450452) (lf 7315693637) (lf 7315693637)) (lf 3473695))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 900806791724777500) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125265038) (lf 1044957718224109576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413930598572) (lf 91270471270436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5435940877) (lf 107215269134364) (lf 5435940877) (lf 5435940877)) (node (lf 12953460905) (lf 7379454321087469649950) (lf 12953460905) (lf 12953460905)) (node (lf 1777863) (lf 103364831543304) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 12617908272) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 139649520787582) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091053) (lf 7600923341861002149928) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 96766418878476) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703804) (lf 130857722298476) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 95119098552453) (lf 954846689523630104) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486430125394151096454) (lf 1144024264971190324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 936852086518841364) (lf 7047274535) (lf 7047274535)) (lf 3326251))) (node (node (node (lf 2751668233) (lf 3277173) (lf 2751668233) (lf 2751668233)) (node (lf 97318390243469) (lf 11543150620) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096337) (lf 1004399484933111844) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735759) (lf 9002839860469435924516) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 138549404860444) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 927828389891833886) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 8781397851398063046664) (lf 5973385241) (lf 5973385241)) (node (lf 139104664461525) (lf 101167015591986) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080595987) (lf 139651063988276) (lf 2080595987) (lf 2080595987)) (node (lf 17114325151) (lf 9371954888128416448552) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 127552744914956) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162371)) (node (node (lf 22542605918217) (lf 756688303771942936) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 7600959383852160712768) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 936838893184614436) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 1143997876691959832) (lf 92919941079177) (lf 92919941079177)) (node (lf 614411) (lf 9372081002112122585152) (lf 614411) (lf 614411)) (node (lf 7315742763) (lf 12349341752) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 138551552344099) (lf 11476770955) (lf 11476770955)) (node (lf 11879637135) (lf 1008911876090232860) (lf 11879637135) (lf 11879637135)) (node (lf 1990867) (lf 1827004) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 101166210285606) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 954846693886673028) (lf 1134996726899245086) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543145) (lf 9371873817837565493278) (lf 4362543145) (lf 4362543145)) (node (lf 1007691) (lf 129751499767816) (lf 1007691) (lf 1007691)) (node (lf 135256306548920) (lf 1044942878306795588) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 88521357582479) (lf 954873085252239432) (lf 88521357582479) (lf 88521357582479)) (node (lf 869299194036617376) (lf 1080973873275338824) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990891) (lf 828750302298963988) (lf 1990891) (lf 1990891)) (lf 3473689))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289417) (lf 9298113859841822457880) (lf 128104984289417) (lf 128104984289417)) (node (lf 100948774286038799349235726) (lf 9298167936022699835476) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194661) (lf 1071986464424575084) (lf 7584194661) (lf 7584194661))) (node (node (lf 11543879812) (lf 1144021517937393688) (lf 11543879812) (lf 11543879812)) (node (lf 1071953479747289230) (lf 1080980466318344220) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9003002017000365523092) (lf 6493893499862860808200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8892402629997261095088) (lf 134151828045866) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573011789929414664) (lf 11544059956) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685041835) (lf 1008900885806055464) (lf 12685041835) (lf 12685041835)) (node (lf 9224371956932425629850) (lf 936836692819181580) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 134153572876356) (lf 2056427) (lf 2056427))) (node (node (lf 1008911880453079192) (lf 1135039055815114819) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1026930679425286276) (lf 1144052855360962684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 7674638249566820237332) (lf 6778560549) (lf 6778560549)) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 1400971) (lf 1080950779503951900) (lf 1400971) (lf 1400971)) (node (lf 6510223439) (lf 122606285062156) (lf 6510223439) (lf 6510223439)) (node (lf 69826572574823) (lf 8560081973902582349860) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288440841) (lf 113262784528412) (lf 3288440841) (lf 3288440841)) (node (lf 132503030833321) (lf 9371702681051725103134) (lf 132503030833321) (lf 132503030833321)) (node (lf 2023635) (lf 10738532360) (lf 2023635) (lf 2023635)) (node (lf 68727329300565) (lf 8707800048277673082928) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 119309428072601) (lf 109964249595956) (lf 119309428072601) (lf 119309428072601)) (node (lf 4362592287) (lf 9298023796645367906344) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 936852085981970444) (lf 794719) (lf 794719)) (lf 1139544861982818492)) (node (node (lf 8412490009117514285188) (lf 1143997876691763224) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 1135020364117164084) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 9002893894868871446548) (lf 16577798375) (lf 16577798375)) (lf 3162419))) (node (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577741) (lf 116559775957020) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223433) (lf 1098994318561935396) (lf 6510223433) (lf 6510223433)) (node (lf 17114718443) (lf 1098981674178215972) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 139651063988252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 1134993975837884446) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272277) (lf 7010555456314998652936) (lf 15101272277) (lf 15101272277)) (node (lf 8523800679) (lf 107764085456946) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302683) (lf 927848738507571264) (lf 1302683) (lf 1302683)) (node (lf 1441187619047669808) (lf 109962706092084) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764496) (lf 792721504877281294) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293443)) (node (node (lf 57727649128487) (lf 9371702677753190219800) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 9298059838636526469184) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 11141382182) (lf 16175145191) (lf 16175145191)) (lf 3227973)))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 128104984289447) (lf 8265006119719660945432) (lf 128104984289447) (lf 128104984289447)) (node (lf 5033730061) (lf 9371900862525073948744) (lf 5033730061) (lf 5033730061)) (node (lf 16040960235) (lf 1044939577892864062) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 94568939978776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040468623) (lf 927851479636181020) (lf 16040468623) (lf 16040468623)) (node (lf 102762974726248130400632900) (lf 15973736558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 127554489745446) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080579607) (lf 94569275613224) (lf 2080579607) (lf 2080579607)) (node (lf 35737953542169) (lf 9371900839435329765406) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 7010402336126691033100) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 15570796648) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 1008919579315667022) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 1080977171810222158) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1071944682177413140) (lf 1990819) (lf 1990819)) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 9371954879332323426328) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131405666967755) (lf 9372081013107238862932) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639725) (lf 16375873652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301854223) (lf 107213658325020) (lf 5301854223) (lf 5301854223)) (node (lf 4362477609) (lf 1135030259721961500) (lf 4362477609) (lf 4362477609)) (node (lf 680007) (lf 6124985639985762959368) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 846777896827027504) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520954929301) (lf 109962706092067) (lf 88520954929301) (lf 88520954929301)) (node (lf 855787295240175770) (lf 864783491727261736) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389402717) (lf 7674584201973245181964) (lf 8389402717) (lf 8389402717)) (node (lf 1711436586065756268) (lf 8781713142954398154832) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 352291) (lf 1144052856904466556) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 1008911876090232884) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 7674647256766074994708) (lf 15638241445) (lf 15638241445)) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577771) (lf 864783491727163420) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434569) (lf 122606687879206) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584177088541573222) (lf 7674647265562168016932) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1225023080049508360) (lf 123156241842204) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1466419) (lf 927836091842150430) (lf 1466419) (lf 1466419)) (node (lf 1826967) (lf 846766899026231304) (lf 1826967) (lf 1826967)) (node (lf 13724936101522781798452) (lf 8781695110963702595632) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7969822190145161576596) (lf 123156241842228) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581247) (lf 8855337967672552390696) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 7674701295563557027852) (lf 1843423) (lf 1843423)) (lf 14093884496544365527102)) (node (node (lf 10847144904496058220550) (lf 7084261376612771282968) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874249) (lf 1135023662652096564) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 127553281785876) (lf 16040911047) (lf 16040911047)) (lf 3359031))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884109) (lf 139649520484380) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178595529) (lf 14966718512) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 127554355527716) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 89620801290270) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228325415) (lf 7822284265248361283614) (lf 4228325415) (lf 4228325415)) (node (lf 15101272265) (lf 846777894142672904) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 882808893406216248) (lf 2023655) (lf 2023655))) (node (node (lf 10478164980977407000588) (lf 1008911880586788928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047669808) (lf 131952938975284) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976446263456) (lf 7674638246268285353998) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293449)) (node (node (lf 31339370061861) (lf 927836091439497240) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595131529) (lf 8855365002464456196160) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 103365905481776) (lf 16175145189) (lf 16175145189)) (lf 3375433))))))
set_option maxRecDepth 524288 in
private def p35923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c82c8b350dd610cc8468b3716762cb452e83530a9a06ac0d6904b159227b459e816901fe1c8483ec18120fa1e92846c43320b22cd43758b3b0d9e155c29f83530716412c59e87210e8221ec43e883b111615bc2b68453097613c43ad8b310ca611ec59c86090d7510ce6369059166a1bac59d86cf14ba0d4c2a6904b167a1c848458b370e8221ec43e87ab1076222c2ad8f5d13da15bc2b68453097a12ec278875d0eb62cc41aa8653201e2b240b48189017210cc7d78b32a11713ec2a7857aa1131d74843c88711121f9c1bd508586b6157429f901720ba21ec25d887d107615b2841c6f906b24172840c5450a762cec59b90798abe411a83ac3c7081d41b643e887aa0d721fc41084a2a0b3123c3678a5d0a8e407c59e905920d641b459b850120ea410c56481ab208e15ec59d85250e4241e44f684ef094641fe412907d9086220c3a0507b815201c46525079824e0d840cf504394ba41d42808547091e05a482184a309de13b44f68b31035a411c2bf8b3b090602cc59c864d20ef02a431c8d38a0eb14042a3848f01f204044f68329035a057c0ad857f09ca01ac229871b0bd2101459884ed074e127c839c3e720e3207c837c87d100141b652e8547091e1b3c275906d20d2128a7c9c7411f263d92836c4eb203e2cf452e8547103e21f441d855b0ad9410607c810113da14241949040a0d729742a3848f0d9e15942af8ac9166e05a4275906b208920864398820a0d72974834c1071659416680f8b3d14ba2cbc8298ac90aca2cbc80f8b3d14ba0d6482c5065a0ca2cb2829c35b20a5419e2a39060a0cb041c2a3848f20c22cdc0d489ed09de128c41088730f42418e0548184a0c3123c82f5059a0a62b242a3848f0d9e1be482e8b3b165a41640838b3720bf13ac2518fa11ec941762ad8721202e1d7482dc87b10fa222a82cc5010a8e123c367902b165a06a4083831113da13bc0909057894604e482ac81f10fa1e4a829c55b0a8e123c3678169165a041c0c0879f0f4221f443987ab1042062c25e84a2a0a3062c263875ca09f1ccc1b68766a09b1ea444488390ad9412e39986fd0ac60d8c3b35049903e21f43d550478a0240aa822c4a32087208443987a1030141060d3812702bd40fe2ea8764a07b1d042b68f939f2621ea81dc6fd0ac617dc2d187310cca1d9281cc4930dda189c2d150378a361d0281ac30f204e2972819c6cf0e8140c637186e90b4540be42187b0a05b21f43cf502b8aa215ea814c4e50e2d409e1ab8f71204b0dec811c7a9204322243f3501f8e6640761b6901b8ac6406637e8766a02f1c843a0501582d23dc4809c18120231ea4444879ca01f049c7b646518abe1942806c4fb0e2d072e01b81caa01717942f184e6a0133fd436380230b453f760e285e51fb9094612885a28f33210c3cc5007812e02b2802c5b90c9502de2e08750816702cc00580b6a0072dd418b8b2ca0031b242734fff89ca05827fec61b04913ede26784d11f6d092604882489ff7153c2594ff98a0a183c38c4ff78f921ed27fac1c90d8e0b927f9c7bf0f693fc61e4840e9fdf03cc7f6c04102213fae1ce849d07593fa60e48f589fcf1a143244fe589f2139a7f1c049095a04627f0c3fb0c213f7e35186109fbb01a40f34629809218a238ac71509a21c7242ac87110a93f6e0bd817900493f661af833e9faf1f343b98fbc8edf1dbc00347d78b9a1a3c2f8479b8386011c0ed477d90ea1f5a3abc77d0f351d3e3a785230ead21be03284e68ff30e7c1dd477580d2139a370c7f90eea21bc370484f8386010c13c81d28f7f21d43df47c38386012c2e581d88ee71dcc3e1477b9fa6185c3e785830ef6213a7eac3a100ca111c2ef83ce9fa7185c1234fd18c923f3e31086230a6d3f3616387bf10ea1f427e5c08f04891f2e3e088770f953f2616882d3165d3f1e1cf804b0b960eda7e2c4fb09691f2643a87c89f87189432547d990ee1f623fbc8710fed3f060e1804b0b96075a3dcc8710f713efe2d880330399212e3b9884b0b0519462a784f70af1193632685870ca13ef60df805303bd3eee44487a8983311b4239845b18313ee602885cf03bd133626684cb0136027429b4fb78abe15d43b285310891201643288049f6b157c24984f709cd3ece0fb81eb19c13ec62af85010af53ebe2b08f849f5b025c12e80ac87f70fec1f584e69f57189c3414fa98e6e1cd42d14fa79eee0694208c1750049102e20884cf081518a61cf84ad0b8e0eea313c6290c4e14da7d2c50702c13e8e28381629f4320ec7cfc87d103d3e760ba809e9f37151c250817f1f33208443987a09f2f15040bf856b1f2b1e7c7c9c87d10753e4620a842a9f1f106c2284f8d835a2932260c4c709821d727c5c24d05920ae27c4c72d049a0d3c1a24f878abe11f47c2c3c7089d3e0e1e3855f08fa112a7c0c7330ed13dfe2a7855116393df609d8f7b8f5222243c8462d8eba0d063d8884311210596316853682b70594269815a867f0d0429a833e9ef3173430d86609eef04ac0b981a49eeb0b142398f73815203827b8c55d02d23d9a7b7c63f0c8e168a7b6c177033d3dae27084d11ed301fc2064f6786ae3d8a7b2c55709d614ec2b64f638246062a7b0c53d08e210aa7afc55708f613cc2b84f5d88e23d6e27985688133025404c85369eb303cc1724f578376072a7aac041015d) (ReplayFast.packedGroup 6 0x2cb420f891f166e06ac564816906ba3d8c3d88843112210cc59d89ed8e424242219d0a7167a156c20f8433165a247c59b8a5d03562b240b4835d1ec61ea4444883921c227b485d8b32966b17fc88585a296670d348784b3181fe0602490c121026d247e2b3841f21c206c421990350e2a17a452e854121c227b45968373214e2cf42ad891f124215947ae8839107a2224439888710061e54598871709ca1bcc2eb86fb21162cec390875d0eb60d543298177034a031c0628b3303ce196459c85ff1f92168c12c82b496632cb487089ed09e6297427d8505166a2cc4820807108ee0f942628136a11740d4272856506c205dc1a6872d034a0e441488344883f43844f68a5d214e2cf42ad910f159205a48898b370abe1404845857b208e2cd429c8b3b091e0404277872106ba3d8c3d487ab111221f43ce881d106605fc20f84a0a22743844f6910f1592047c52e8169214e2cf42ad85411eba20e444487a906ba062a888c071026d443e5969107206a10cc38b910d89a64412885c63b0e561d32884c5bf03a944162b29104a1c329748538b3d0ab64424564835d02d2438459d90cd8e4243347b150e194ba44245648169086640d48538b3d06ba1c54596855b1ec61ea44448839221606b459b854121c1442e8538b3d0ab629748848ac902d210cc81a85090e2e0d7426e8f630f5222243ce84e502be411c07c8b370a820602884c433206a142438b8b2d034e441e26e84e5220b0d847b651038aa612ca880c889110e420286dc5411eb942d63f387ef1112210c3d48841216a062a7fdc4931ff52cbe7ae811f108a062c3d9c7f30f652cb65978a5d165a27b418c902722022b22596d103166e436c52e8b2f03522b245969026a20710cc81a8a5d0a822cbc38a90a7167a156c8818ac91ee21ea4444883921c343842b75103965e2cb4880d0a7167a2cbc1ac903506d63c2287fc3531c35436e59790351c2e2cb61888b2ca06b40d452e50c78a6a1d4281ad03521b60ca44f68121214e2cf4187855b218e0e241c290fd166e06ac564835d1e251f8643987e0a18f40d486d832913da0484596830f214e2cf42ad84331c7e31b487e8b372116411c8638b34a1fb15042798f5d027243ee41e90f990e61e5287bc6db20a543d637f86fb0b4543361a09090a06b40d45648a5d219a2cba846c87d10f61d0a81ad035211a2cdc0d4832ca1e71c8484350f18e5a1d42623c0a909ea01c41df8c47027643be2648791111220a2846ca5d165e429c59e83590a822cbc8538b3d061e156c1bd87ef1086210484650eb8fce1fbc44488430f5221040c5850f0ad940d659790eb20694096812818aa1d7429c59e856521d62cdc8238b3b0e422cbc187908786b2421c8405021a042221a876c7e706f143ae5978a5d21ce43ac4f650e98aca43a2875c30f214e2cf4865c359219543a61b58f6ca197156c2a090caa1cf1594872c36b201d438e2b18369033e14d43b350e188de11a459c86091661426e84d87a8a1bf1cc439785a2a14f429c8258b2ea1bb125c39786cca1b70ca459680ff13d93f162498fc4a1b322243d48f70a167158c85950d7892612ca86ac53f0aae1f9c41c887906fa15bc34b8742a1a718e43a350d1892612ba81ad0351591433e4218840a19b0c3c81350cb89e641f42b650c9824204e2863c6db167543160c090c3a05a1e4a809c169023e404c0c54f7b9ef604e2044c56306e219c43b54087810e002404450a78dfa429c56490c18e66158c1b88766a17315443a850b386e21daa853c733214d40ee2ff903aa14f429c4f6811f0dfa158c3b3876506aa42e485990bf8f52222485ec7e706f93f7e2ea85b91fbd42ee29c85511eba2cda85cc2c50ce22ce2859c55d2166063a853c3730dfa429c59c82dd058a142421987171c123ba40a58b2d1b720d5c1788ecf1da20cbc75e50a78a121bf42b18433123e248438985ff20761cbc85350b7816642b60548d5c886710cc59e8733215942d625e856ca167158c05f8b3306da1a043b650ad88662cf437e8563215a1d9a858c14b1e0d42be2f4830f0e3542b6219836d167942ae37286ed215319dc33e85a2a14f19c43b250a38dfa158c37186e90e4e428a852c101208b123c82250a38eca4286332866b0b45427e2ab8f65107222243d48f62a13b14240af50518ab6414284dc889107141462b6883911121ea44439050a0b3153484150578abe422a829c4ef091e415a821d055094510ce2198ac920862cbc82c8b3520a6297284ccf6520fb0dec42088430fdd410e8218a5ca0d314ec83e505f8a0a182438d504388662b2482c8b350d9e417c821441f883e147282fd059166a41a482f5097907242564448886a0bf416482f8b34a1271c847b288391112221c8485043966e157c8215065819605fa82fc547091e1b3c82f44338866416459a86cf20ca2972847c7212103156c37c83590eb910ce2b29059166a1b3c84084331676411c5968b3720c2041c52e507d82064182219d059166a4204367907d0aca3db48478b2f025605dc0d08433072a3fd4148833ea11f0d64710507d86c241f282cc6eb1676416459b87210ab61b3c84750918ab61be41ae875ca11f14fc3a0887b10fa20ec846c4710add41663758b3b165a1b3c52e854d20b241f68418b2ea0b315342af8721211606ac0d68ac913da05a407f907c8867)) (q (ReplayFast.packedGroup 6 0xefc20a80a901be10dc895c8130f013d6644487a9229533be20f90cd171a0b7405982c319dd24de2a5912a896704f40b4841f22be24dc7ac8a030646047c7b887a911121e443ce916509d213bc5d284930dd6152c2595165967a04e45d2916381f2448e27d91029eb324dc09e915f083e45947ac84f313f124de09e915f083e24dc8b28b7c926f3d64275841f027a457c8b2854102d2448c49b855d06ae42d48b64937a2c614243428936a2473d64275841f027a457c25e84bb09e245942a081690aba0d6c85a912311121e748b4916ca2d70c5c8b5516d883e400c5bf916b85820dfa8b4d1630a1245a426b84b316f545a628487130c122dda8b1c6eb16f53d6609e8f5922bd413638d85d909cd3d662a08169209924de396893712722dfc5c185630dfa406c3b28f5922c61c4a8b3c6fd0e2d41362ae904d1ecd459618e9026a2c71a8c197874ea2bf04f40b4855d0e5a2e2c2a0915f13f63d748b18838a2bf04f45c581690e5a14248af916391121ea48ae5161820e06028afc5410f3a20e47b28b8909261bac259515d8aba452c7b18b9106aa406a822c10720891dde00388370eed456e3968ca2a2b315040b48b2f8aba2cba8abc11f02714386249855321c1455686c883899470db465151538d461d3a259c5530965452e2ae835d1ec545061088ce48967060407c84b2a25302cc05484711a6d432e41d884190fa1e7c0c1413d883e21042af8551027a2b6c82385010aee2b6418e81af057e432c89482dd1b72052c762512988a6433456e80730a9602a4072818521cb40b43c150cb81f2041c86550dd90e64502821c54b20c52096421882499df02a46a7478b8fe61e2a09ec55f083e04f482381a920860c8c18e89f899c7344c67181f119dd204e4448812a08715442af9047035204f420f832d21ba410c16e50dd883e0afc7625043a19a021c681806f00e627f209ec55f083e411c0d489fb0636157c82381a913f6107c03785510a0224ec49e81770e5a410c3a6832d21b904d609e84bd0269437638b871509ae1bfc37d85b90a6e188c2d150438d9e1bac5ba8b8901fe123c2a384ef208604f2644c55f03524392420c41f19122b6c5718ad90aae150418e90dd13b63d7442088430fde44ca86ec72d19122b8c56c841f15b60c74284912920362ba41ac90dca25332245718ad90a12107c56d831d06aa0db457490dda10e0dec3f487ef10fa210c3cf884122a23d9407c90cba2062b827acc6fd2146371e38990dd2075328e2b18f5899131cb420f8ca319122df41b5901b1706371c4fc83232195371e2a0836b02ee159409381a5083e0afc2ab90030702031c3f78b7910861194420856e9913328c20f831d2252452c50180ff0e5a0dac80d8bb1065a0d646448dc72276134c095811502221bac2a98049095d452e894841f19460c74396850906d6406c5d882bf07021fa443e879f2296421c8a8c51b0a1a06028a5c0f9020e440c5d251299946107c18e872d22520cb41b5901b22960d64784514b8aae452c504514f8272453687c87eaa25315042ab841f063a05dc2b2872d024e14241b5901b034a031c06080c5057e0e043f387e90fde222443e8843110e1e7c420856f1eca44a424986eb0aa612bc881839f009203e40868181004a146c840894ea25311945ce51038926440a814c4650a82155c20a8f730f021e1c4448865102620fc21b84b90ad53dce054845b01c1328e8a28ca29eb319c43b4486390ca218a651cb911716155c5ba841f06260dac651914c9a4f134c8144ca396ea1be42a0855702ee159409381a50172031c5c384651a4e15bc41c884511121fcc40988870f16328c5c686592251328e284856502ee049c0d280c5017224ec20f911b03ce3dcc284911b0aca05dc09381a5018a031c49d893d057a328c8a882b504b23d62651c56502ee049c0d280c50182031c807872d0552328c1a4511b8dfe17dc3894f59a29e168a693c5410aae1bac5c4848f09d6446c7d0856a994714245ba893b127a19b415786692062453c1728f590b4600342ff8641015a1c743a681530aa62e240548107194607d4693514f892e1bec8a751518bfe190435a514f89ce1c4c30483cea29b27ec8a5c0ff2293048487e511b8d9e1bac88d8b88a28f1cb480e51458e5a0dbc80d5143875e12ba8a0c7eb070144fe0b38180a2071bac881513d862e0dea89dc56503723db289cc4ef167944de05480dea26b210442187ef070144ce15f8380a26311fc7d750258aba4092897d06d0fd144b62a680ff1662430c09c462d8ab618b2844c55b211144ae054817ea2531d6c28b8438a24f0fc427351258dce168a564c5570a7e1c8456451238f52221c0c5851b0eb944863ce8182a23f1e9442188828c5b18b40c5511d8a4614941a1511b820e128a811c18b20460dfa88cd02106f9445e24783a7093d1f7e44487dea22b19dc3804829911220a426447018e021c0c2d1511385be0c1a887c51b210143c628d9090a1c313f425950cd8abe120c27f85768fe31fcc3f850bb911e20664328818a14f18e484bc0a90859422e7b090418a32060a81ac071027534e61628380967b040409c4b3b81662ce60548d3c966f15741ae90cc965b02a469c4ac98eba425c2b64a5d8aca0dbc7b6491f85ee04da2b4c4f108ea15a23d8c4970a6d10ce2ed8610883f429c59e855b14ba) (q (ReplayFast.packedGroup 6 0x15c20e0c1c105c1077e0de81de848b06fc1224247837e091a125c1bf04950eb61ce83ac839b06ec0e644378ab210da251c48f0945127e247849e894b123c252456f8aae15ba3aec55b0eb906262ae8188831f15740c7475f8ab61d7a3adc55b0eb51d8e2ad8762887b156421e443b8ab210ea21ac559086910e62ac84388ef3210c3bc478990861e223d2c8430f491dc64388770905b21dc41747f590ee1fd23dbc8770f6d2036432880c8f0f21943c347fd90e61ff23eec8730fb9202e43e882c8fcb21f440546c191121b021e2c7e5078920de3f2885c906b1f9442b47fb8fca1fea3bfc8370efd1e3e42d878e8b0721d42c1476f90ea1dba419c87510b11b0643586c08b07211c2c14831909a160a417c8490b05147641a851c905b20cc28e44c9905a1322415c83109911ff641584c88ef320bc26443c58ffa0f12003c779000d1dc63b880068ad3155c2b451af8246062e2ae818aa35b13cc2b5c5570ad546ae36380f505c946a6093819e8ec3156c3b04f678aba3d9a6a1c5531a851c0e2b18702a2f711fc8bd500f8aca403a7fec1bf1ff93e062b18f809f1f15847c741db8386076a0ecc1c303b10ece1cf83b287730e7c1dc46cd892e1b3207bc49901ed07560e181d483af070c0eb41d38386074a0f3c1c503cd15f62af857c8af7157c2bd45798abe15e22bbc55f0aed12de24984b68963124c25844b5892612d220ec3a308390ed61cf83b4876f0e7c1db444b8ac2112a2bfc55f0afd0f3e1d083ce889b158422644498ac21122227c561089d11462b084508edb158c3b647658ac61d923b4c5630ed10b960e482e4834715940d1419d8aca06727b6c5651ed9067e2b2819e834315940d047678ac61d9a3b5c5630ed5469e393901a9eef15947bb51a5807e020259ac7170e2a446c37d8b34834b15940d251a3874e0f8a8d0c46f231b18e47a051438312146421b51218c7238ea827c1211eb713cc2ab813b21f63d6a81fc505203318243894e39807202026a1c4930dde450a381c703207d33be2b6854f19dd2cf620f813d1a862cf26acc561078e139a59ecb3d16e9350e09e8b7506a615b427d84931a861c1c70d8f25029612d46e98fc105f239e26a1c13d06a6350c0a28e1a9a8704f45c78d4315b605a459b904f1721350e09e83531c7215b427d8493083e159470d84e702a63f746a680b3015218246548d4303fa35627b1c15f02b6139403587190bd20f9a732c2f705f2399271ccb850f2a2dd409e841f167b0d4c1898f068f2b1e5409e835302a6107c40fc0731a151e5609e90fe87e70fcc273456d827a1e542b683bb1a991c7659b8b9089431b6c71c43bb8a0a2e245c7893d0c12120c7b189fb09421c7438d84e1080e103c2e3803f077512865c7854d061e048408084ef0a0a123c8298b3d0d9e1e4c389887d09c2207c20383a509413d8e86685232292157c2a681a915b605a40548f630f531ea444491209ec715748a58f6317220d5480c51498abe1414241857ea26f155c18d91489a9b2e3409e8d4d083d15b65c5813d171e2e248cd856c9c4702e489b456d89d615342ab856d107621f440f848f231e128a3cacb89027a2e3c2a6841f170a388c284850113f62e2c08080750aae1e52711cb89170a04f45c7854d083e388c4fd81012319465e4008793026e131423c83e4a31b0e9c03a84ed091e128440f887d0f26465a711cb89231a2e14276813d171e388c0d48adb02d2462e5ba906f8db6462a711cb89083e04f48c6906b170a2e3c5c4906f171a17b4711519f82d22cda8cec883101f210c407506ba31e2e3a71cc48f0a9a41aa412c8251105388e5c68b8517122e3c49e864d0c720e9c7178e391c4616ec1d9506f89da123c2a6906f03522b6c0b483a701523e6c8cdc10716e946663678714a0df157c276857f08a612045c383a700e602a47aec3bf1f220f8c837880a8f2b3d7441e88730f2a465e18d8134a32b05a40c051938b7e18428c6d18d203e2e428c8c7210a9a1d028c6c13d171e2e148c6918f8db62dd28c6c13d171e1c845c584ed0a9a40f62ab903ca0d71d04083906aa09f158c82750db8aae436a6a6c2dd05862e345c7864d016618e40548d4ca317153482251898aae15b23cfc87d0f3e061243dc87d10f61d028c3c55d023e062a8c2c1b31c1144260e1910886f340841bc51838e561ca42d1480390e6200a8a9d1530e2945fe2d190310df61c4a3f9c64122fd1e9e3f987a6a3031544866517f8c76168a8bec169229545ee3398f84910f22242ad88870eb940ae2af902a8fb721c43ed517986422dd28bbc0a9196545d630f864aa2e73f742735051a0a212f425d862ca2e302a469b516f814210b28b6c8130ffd3e162b280c71f0945a624784a0a2cb15942a88503035215ea257c4af075e192a8afc0ff21bb453c1c05047a1ba1e52801c55f035e15ea259c10120a504f6259813d083e400c20f8357057e411a86cc357208d400e18e9002a08f436487650238aba408a80ed02d0fd11e1640188730f0912ce259855f027a061c80e81af208d440e1df83e4a03b12cc2a8855f027a1cb420f85030aee2dd48af82dd220640745c851038abe411c2a885030aee457c5c682c322ca2e140398cfb0292440c6dc810717114596229855d08fa2e1c32c80bf082a3dcc8958438a2bf114c2ae90cd09022e145c38073017e) (ReplayFast.packedGroup 6 0x3e48b483bb027e0524538883f10c640b441c881320d6465456d91cf01f20dac063913f0349473e5c58b85171a11d42458b871a220efc8e783dd0876034434f506b97122e2c29d89fb170a2e3423a84eb0ad620ec7cf925d01f241ac2514d638152358a92ec3bb14e215b492e81b500f201ec0a1925f127624f49329263971627ec5c28b8d08ea2e24275853b0ad620e4409893b127a2e1c1df91cf087602e49315267899e138c0b0525f94e215b41dd893b127a49740a1807b00f206d492f8b8724cb031c931c36b10d5498637c91c6a4bf2e2c5c68b8f13f62e1423a8b8909d614ec2b58839212a204c49d893d077e497c5c887211f4f19647d3525f8dfa0dbc859886b0ca602e421d525d94e215b41dd925ba4a6495a92cc6070b45495e284832b02c149562e587f8a4a7049c0da525189ca058a927c819107d49360938162a497131421b524988ae44a2923c3a5081927ee5c58b8914e215b41dd807f0a7613ac195860f231220ec7cf89fb01f2128c8b486cf074a43aa920c6312481491628c8188a4870f1c24452418bd2183c35082c3083d48fe1d29168a47b425440987210cb21d6c261843a93f727ec7d2467d8cfa19dc818523b81520e9c7ae5239a05a05fa1ddca7107762cea91bc4e108a148260549208a0e70e9c2a1907322d148d6329875aa46701141db52318d963fa23bcc55b02421be43bc88910eb548be7e98242a45b43e48f9522b8eae2212912c4e5033d47b623f91eca43b0efc05f921d23e51e363c684a2a43b200c1f251e382061e343cf49fb8a0a138c272840d23c61c623cfc54502061b6c25143bb93f60eec229879f244a2e1403884f5243a29c40dc85730aea12045c380a90a963d741d283a7171248a637590d0a44f0f8c40191f2a43b0eec5c781b90ae629c42a689fb244a2e14038845309ea1e7c2408b8701523d741d28575074e2e2405984b113f62e140388353243a32a2912c79f0776120c0dc52238c621ad2910c03f01050ebe27c86ed075e43428cbc0b9034941862168d4d901a1e8a3cfd213077606e42ba8573171a114c3cf89fb035e29c405491971712353489186eb21a20e9402492090f2620548cc871520c212e427a8b8508fa2e1c20a91cf086946663078607076d465e53880a90a9627ec080919723321e840c2519993f613bc87c882120c24664251519794e227ec08084ef01522e341dd84530f3e17a43078b8500e20e9c9049196a43f01640414f93817e3e4a908c64d016618e4908521d9fa6486e0419219802a044290bc7330ecd485644681210ff9484e5c78b8d0c72193453880b3242302a46b8520f90321eba906c72123dd482e390875a877706e48ef83baa413152c81687e502fe14642155207a0aa04d2902c5170eb5480e28d875c84af095c1a2520180fa0ec420450f19f7642546b3d0f122950eee53881b91ace02a405992010a9e35b423683bb170948068ed81b8a3ff14540c451fd9f3e127a8fdc177034947e601d80829acf2e342398a71171a2e3c059864d015218e46b351f780360442838d071093d47d63fe91f38f5a205c7c951f18fca218434e51ef86ba477484844458c4e111420e51ed878e112a8f5d11b23061d428f4c121062a04ea8f1c6cf23c5479e1df8436905b17c44168852a3cb00fc1da51e3874a127a8f0c0930169477e2a891daa3bb2244817818ea3b714042bb51d9823e05a40c451d78ce611328eacf9f107646228e9c3a722d210a48e8c80d1045473e32c9145172147368b48f9f239720ec2b551c9825600928e3c7210eb947168a88740a38718e434e4d9b874e366a875c5050c1e43ac20651c190fe1d028dfc8350be146f62e383b6924313cc49051bb8a0215fa8dcc415086d46de28c8436a36b16ac7ab4fa18ad63e8425151b3825603da6a6c0ff16e920c62a5810122720e9c6a647778eee20c28d8c5bd076d1e3682a81368d3718e434d476f8ede1e328bcc04b0b96076a8afc83905c1457633791438e4e1d92894c415086943f62a091aca1d7138438c50d3a2ba452c3938b90a16b183c38a50a58a821b3c37590d3171d41864fd830f2191411621485170e853f2e02483b69a9b41548b44921a35a20f487c892099df16f41d9479f94e215b43cf8d4d08a633ba7d9c3c7080d35363cf841f13f601bc538813d171e15347d98d4d1f96021c05980a919493f2e037848320893ece3cf8a710ada33be328912917151e7e538856d09f606e43cf84531f651e7e538856d0372153c20f89fb00de04f45c7854d09f641846778b8509ea35342408b8701523d741d28fcb0f3e12c26a6cd4d14e14186538856d209f13ec7d9479f8f2603e43cf5045971640e618d904e9f9713ec7e584b0a02700fc804c5c3076d3f4e01d803f0961017e02f84e69f9703e48bc81349f7f03e425a4fb98b82170c38984e1080d3ece2a785769f4f1be43ad4f9b8d9e18c439e4f638a123d8a7cbc6e520713e4e2ac9142895f124c2574f8d863e457a3bdc1bf0ef52cc62a39044911314fc7c9487d8aae43f243bc55721d521d62ae901290e7151c85248718aae42d2435c5651f4d21962478f9a90bb155c7cb485b8a76418242cc54d1661215e0e49008839716dc0e54249837a0922426c1f51f6521260fe8fb8908f06fc7e54843837e3f4a417c1bb1f7d15c60d48f8c831b15740c642e18aae)))) (q (q (ReplayFast.packedGroup 6 0x45a41ce84a30d9e20f487c8839212a155c2478121226e21f409b841f061e00b4099807100da2e6c49f80070df21d6c41486570cb20f125c7c67b02ea2e3c5008ba521b620e47dd9095030e412c9204b8f8cf6356c0ba8b8f1406424c5034b8f82ea412c913811f02022ec443e830f171d497641d902d2329489e0b48b3706ba45645d74b8f823e04042a3848f0aba061c5d8915921b621f489b8303107220ec41e841f10523e7c87c84a322d204dc36783d70266497233dc175171e4a340d58a49138a29ec53b811f09de19ec8c08a7300e2489a949c4810ce61aea913d18114e615448ed8453090229d41d380bf077e489a33dca4914fa151408f867b14de040c948c31520a54a3e2908576a51b29e453b89c51ab64a325c5c47117154a360908a6f02064a2e18a8471027243ec90651538e4e428c37e91a70eca0e141c19152a5130c5409c52879eca4a1687888389c73017471c528386be0d0a940c03f0ff149fe1d18536a4fb0b6c1c8527b86c649e63388f80a4ef0b4c1af8390a41b14ec2b54d67a1363d925c7c175171e271453b8d6724190d061a087609acf15440d58a491186230428091d114fe15442778b3314de1b3c6b351d18e4e1bf48d38765070a0e0c8b3871b0ea61ba437185d523a148360ba8b8f14ee06ac0ba8a7d138a13bc524811f241a29cc03891e314dd483653e8a490d0a193423986391e8211f453a80bf2096483453f4b8f94f22e3c6ad89c514ee29cc7b2883d21f201c48f48a6ea4eb17a434f5093a126497e8258a08a4bb2b745cc90931735492e1b386810ed548fe27281a4a47b1d9c3b591670e361cc439785d50b76168a5c7cb8f14f1359e08f8103062a04e482987910a1e3d623f1c7e30fc240bc4468d66971f05d45c7923d1ab6271453b847b1eca20ec7cf853b247e128c0818a6ea47f0d3441f88630d9e48fa922c6530bcd49065d58d6715c148fe38a92410e9d48f66ad8a7914ee27141878a6f1eca20f487c81032191484e2e091d18c3e168a5c7ca7714fa356c5c789c4a33702fc9228438a317183c38d513f84b20d1287fc0bf01bd2e8e05f8ba2826701ac099923f21d5434e1678390a07308047624d5b9ab628042798ba49ab713bc2758a02971f29e47b2883b14de3e7c3cf4b8b80de40e23fdc7fb0f7919ee53786db14f919d633d86750b452e261d3810710c92e1e32c8721212a48f43af80b906aa068a5c2c16903152dd605486391ab529c61e784e682eb05d459d8a7095b7041c6e94841817e479a408c5431f22474424f456d901e22421ddc6db020e37420bac81102ea0eec53880a9016615b44208b750aa2140c56d814b1aaa1bac8688d751f8e0bd46a04adb9082448c2b6481182ea0eec53880a90a96210482784530ada15440d48adb02d2140c23e8b87017e105440880f902fe2cf63ce8fbb102624f692581889023152c25883a5085620443d3818292773dcc345842c9083210407c83bb02ea29c45c4854703522b6c0b480a902fe1e747dd90d30ad9210653880b3015234bc538919b171115b690981750ada153c1dd8a71171e15340d48adb02d2413c866845309022e145c380a9082a02fc1df84371082205238ec5c7076515b65c7893b077605d4538856d171206a456d81690e3a0eec0ba8a7103522b6c0b485030dfa1c6c3078b8509da462a49dd25f077505d659e83bb02ea24ec49e8b8b1a8644fa5c5cb8b21fd3f2620684ad0e312e468679188971749745388b8b0a822e445c284f1231220ec81680f920c5350e2a986eb16692e461dd925d029605240ba810f172229c409e81e9167a13f46a1860d03b63f24121525d9722448c0ba4b91971e2e2c29f9275170a13c48c4883b20da44fc59e83bb02ea13f4195860b24ba2e4439090330e2949d689f83bb00fe2cf43068b8b0a7e05d427e832b14e2494c92b80f920c640b441d856f20be114c270840ea4e70f1c2244b8da3061d3259ec3bb02ea13f459e85530dd643441d2927314e22e2c2a080f9171a11bc2b79209107549ce0ba91231679471641d90b5a05a41b48e250a58a2e10b259eca7117162e345c78b3d170a11d43268639091a3d0259ec3bb167a0cac5c58b8d171e14fc0ba90b508de42944419271a19e15ba937c4d109ca0572936c045076949ae284832b13f649a6272815e966b14241958b349c470efc89449fb8a12182c195871a82eb05d44fd8b8b1c4603e45c28b890a7613ac93486cf09463e7c41d84690ad549a61dd8a710ada4996305832b0e2947568ea84a2a4c7182c38a506b834a3d8e06080c50049388e5c489fb170a0e9c5c5853b09d611a42b5883b1f3e127c367883d1006388c1dd8f63065641aa92fca71065615b27c9c3bf1f25388e5c589fb170a11dc5c48f65108a1e2c1dd893b127a44fc53881b5024e495c035807900f60dac711886aa4bb1bf438d513f877641ae59e8a708f2b426c2b541758776142489f906b171627ec5c28b8d171214ec49d893d0ad220ec816879501f229c42b6832b232a2b6c093816300f200ec93180c7033a05d40788024a39f1c9c8c7c6fd0ec91e565c68b890a7615a441c8fbb077614248c78adb024e057c195879514e1463e869816914e144fe5c589fb170a2e345c78b890a7615a441d8f9f09d60e9c8c7849ea0d72e244fd8b85171613ac5c684750a7615ac41d8f9f24ba) (ReplayFast.packedGroup 6 0x93414352c582420f4a961c44309114b0601c80aea57f115c95ec41508714aee0838da0a083410421652b98c8a1d4a829c10320a54ade126833ea56b14c43b452b38cb21d82958c17905c94abe36582e4a39304b48e452ad815234927bdc10109de05a47bd522586be0e52871d2250af6134426990e2a44b14942918369244a0da43b352ab81fe3682954c3650345132640284c8a54f04046d044b38a8e04842594d6b869635aa952c6450e9d4a8e054854b03054a8606381a0a093040c824529f8b2e192a94ec41d0a6d414e2a29052a0ff41fc25147318e621db294dcf451df20bbc73d529989a615ea94bc5c903b54a5632282829ef7047c7bd9186a52301243fc4f5b80e23d6a946c50d23114a262a184a2880310041f784e68bb317642eb84e6a4bf1f9421652418b76490292ec1bf039548ee7928ef505de39e2443c6f9110e15aa8cac5c52329474e2a19052a32b09f40ed50a7a14e2c728a9caf121ef0d745f050a786ba30fa849c3a722d1419605f8d28a0c71b247f450498a8a474a802c091048915f6240857c9eb3143c286862c9ad70d7c6adc24d068934ae27f857a9a53346c65a80d71aed2e3623d856e91f715048ca467b86ae048c43b837a800f05d433d8007140202cc0548b7b022a03fc18a8d2b071234a2450d281080d21f618a912c87a703fc43e40898dfa0222036c0ff2511001e003867b02ea01b40d583d3140a276c47d8a0711422e345044b9581520e9c6b24b8da30227f427685510aba123c091917d0df21eb43fe83bf13fe2b7e24091da91f7048c0b4855d0a8e123c8258a090e420d748be86f90f561eb4817880b1122104c20a876313fe194c2408449077a0f1c3fe84ed13f90f4e0ba806d035619ec00383d311f62e524a7c6530d6923ee8c0855109de06ac2a391db08a6120447d8add15be01c491d48fb9eb215440d5850123b623ec3c686cf2236356c38a91670bfe1aac4a789511719356e1c28389234e1d3c3a8894f12a219048c14b9582ea2e5408085471eb2356a5cac1010a8e2e546adcae723a62b625cac1010a8e047c8259065176d0f4e0d58ae50f1a1b3c1e98bb30aa22cca1e9c16909de41bc5bf406d8cf6001c0ba8d5b00da0f4c5018b951409221e4438838972b0d345ca86cf13f2151c08391d4972b151c3a786311eca20ec81687e5016611c4054842f085a0e9c28c841513fa05fc4ff849d08fe35aa450c8a1113e454a1e9cd5b0cf62e541e9411b80de04d208ac11b001a04525cad049024240145ca831516f92e56080854720a61b3c38a860910622e52802c1210202151c18791390f2640b4831485d88e202a442e4b97820221f2432cfbb22f90f4e432867b00da356c0038175175a0484080854721260f4c8be8ae5214e1b3c829831516fd0f4e37c81210ab604042a3848f061e0e141c4905322721b3c3c8879321f21d3c4148f9f107a0ef48b4856b074a114c1e9872d16662e5c2928505068a101c12c9004a127048408085470f561eb47dd8f9f21f220e48b484a3227204dc2b586cf061e0c6c1ed8715083e183c5cb48fb95d223ec47e915280db356c33d8007212601b45038721094227e2036cd5b21ee01b45d7855b0df20484080854724ba44e418a8b80a4bb123c3c8879321f220a47cf883d077a45a42b583a508a60f4c5cc92278a0a1824203406d9ab601b2908c071198d01b6824806ca3a7048436d9290a3a30c3c89bc12110f943de5d9872109422dfa849c17524be219633d8d5b000e21940ba5065a44e43dc5c1486590ca424c824c1010a8e3d9441d8f9f09461b3c090913710fa107c5d4c30f24c521968258bb48707151c92e8f64800f19ec0ba8007070628045d4855103562b844a1894523b621945d5917d0df20d743d6902f21f222443b0865916f62e7407f831508fa04d40388b92975306ac57081691752412c59b8baa870705d400383830cf51e3608f816909de04042a3878d094620744138fbb0f4e41940c44383835648441c189db209228248be902f11220d7437c81690246154431687610a2e1c7c32c834d13fe1d4c31885510a8e476c229847d13f227f408384ed23a5412690883831142227c432438383561a141c18f59020215442a3812116662b643679290870706ac1c188fb11fa2ba4432c55123a10e0e08f816909de04042a8854723b60e0c054817f10ca0e9c3ce8b9b1f7611f45d181888707469c1c183550d9e062c82484a2a3a314048e85211a51a4844503528d83564a347ac8ae724231a149084f598202151c0b480a902fe3d643ce528d8d0a412c9088bb6a14f429c38a40ad808602b2853c34d214e49062dc874ea44f0c545c14383a34e0e141c187150e9e16e43a787270dfa45d43b2400782ea001c33d834d216d429e396834d02ee0d841a28fc30e9d424e8258bb0971f031c2284007971e19ec0ba800715c22e9450090db10761f9441c9095175211ec2a6904b02ee0d845d587210df21d6c329865921262e72003cb8f0cf605d40038a03140e276c7b2883b0fca20e484a854708f6412c0bb836114121c8437c875b0ca619644ff9093818e069427184510826429a49fc63908590f16221848a82671c8425040079ab619ec0ba8007175e356c8258bb100db1c842508b7c800f05d482585470202436c41d902d030205b40b5851b0202151c86d883b1f3e)) (q (ReplayFast.packedGroup 6 0xe404253b391b2236c0125071a0e20f821d4c46b0c6e0ea421453b18ce649ca9d2c6590ec242ec95e53a381863e3a48bc9171232009296bc36b25ad4a660d081a30a4a4a629cdc4ff08fa15e29a3c65908b21a72849c54321254cbe2a092f8a0a71b6c82951e389de478a036c12100d947be09191eea0e713b48394fb98b723ee2444c6db11114ca6312939aa63f00ec9944cf3840e33ca7d0c53b1f41480617b93468d8313e4900449189221b0274ec5631d3938e610e8e38a637049c98f52f1812e4cba6e0c03d1b81496628091668f3f13bc3cf41cb8376072a8e6c4eb0a76473279dc1271e75441627b9258a1c7140c98d507f8356438a828c65925e21d7a1c1c107070515a6390835b20a111d62b48475107e218c3504fe5835a415a79dc1a722093ce62498fe4888b14dc04e8444885f11c421793a524193c0e837851b094106760bb819c9dff105422e4e9d892a0e8428486fd09cd354e7818d53084e3bfa4a6c367234d252e4a5894c9cfb1b6c83f494b8c72252a2b6c4590ad9338e27b854f21a1336666c8ce303fa08247264dcb80fe4ec26d5cf391daa1a2c79d4d139b46372c1738daa845308a40eb4ced8a6a1d4a66ccd131d3a07bc73e484d99b24e8c4268e49040233b29d8c39f0742141c20653afa5aa3e8a9d6c75d2757131c0c553a98e5a1d4a7b4c507073e0e843068f689a5b02a469653a78e5a14da92fc53d08ae105492f920ca74b203441f53a399b233e472b81ef1d11489e1cf83a1244d432e29d90cb24194e86115937ea73f13ec258539d820603fc46d539b84be192a9ccc12709cd4e5e083854720294e561d3897aa727266c1d389aaa38711cc8e14fb388fe3eca92cc54f096121ce2fe92588e8f13bc439473f8e7e14343a3539180fe183c121538f8abe15940d8538da50a15ba597c50d0a362cba9c5cb5906ba2b329c4c045270f170c3fc53858cda19a42d153838392071c1a3430d8df20c32424c1bd1091312e02e8080989331246255381a5b217c2991c5b726454c9e0219326a6ff16fc9bec04303ad4dee30d8246a6f31afc0e0536d8b7e08c401e81d698eb08949b64c4f8a5614a46ad4c499892313c1008c749893080c62453778bc2079a999c4150e424cca63ec405010931be0a581b2989731bc625820918f94dd62ed81e6a6e7017402c82b6a6e31ee4417536f8a9241729b6c5db26d701740f353698c2e092a624c20f18914d9e028935aa6cb024412553638c36092a9b0c68f26bf17342f95291895a4a429aec05326b54bd697a87b4a6b717440ef53598d0a4cf29abc0530b9e077a9aac56f05c2142c25c8436a41b13ac90653538abe15940da53518df213ac5644b4f96a6115c5a7534f906a1f1a9a6cff704954d2e281857a861b048c1ae87e306194d26284871aa68f0bcc73b4cf384060824679534586ca4c7c040534380563d5a9a0c02f1ead4cfe7e383b7007e090a775c3f91f8d397e047824a88bb0efc22e84369b93140c0d6815e9b5336a46e48e6705da3baa6dfc039260936a66d48dbf05e6397a6d4c2e705d236a299ec61f0c9148a66d08df305e6385a434cddd1cf60bcc786480789f6154c91443e5900e21a41f2869f077a194c228533b87fe16f401f83b8a1ff116c87f53398b721704389533789e211742b5409b81e2026c012533589e20b8284dc4b9098a15ac84d818aa667118c32c9331a6621d6c25d84c30ad6493c21a5331911e224440c90cf086a12e42b54e31807e16f41ff83b69c0f38dc70386951c614cbe13180aca1a70c9c8694e8d90c620fa72dc5530ff1339e2e185c70e9d3366673820303ee083c66c4ce79cb608240f88ce69cb7396c66d4df5801a02ba67eccd51bea07bc6f84ce999fa08240f88ce899fb3a340f78cfca65b053c08a532b80120054089532982920202993c5c503ad4c9616a8390a6471ee40e64fa189d63e82990c78b10894c7e0d3819ea63b02a4072531b835a40aa0eac5c903a94c6606680db0f2a062298bc793205a05f298ad0cb0ad53bb61778de49cc30b9c6f94e5b83fa39026e0c22903a536ee00d81189b4736ec6e08e6105ee368a6e0c2f505e637026ddceed1b760be472d4185808204620bec17d0a1e0612989c5530c821bbc3a653118872142c2b5530f8a7a4c36237856aa61702cc69e5309808a4c12983c0d11af54c1604980aea11720ec3f2902d0a82422a981c097015d4c0635e84430d694bfe0598d5ca5fb07140e1823ea5f7011c02584b0a5f34a148c452f786aa456297ac7c9048d4bce126833f25ca4ba292fd25f107514463d788190f5a157405f83bf0ffa144421b52398152152c91c52f18a2e10d2977d19f15e915b620a8659085a15b43ad52ed89ee153c973d0d125ce435a975cf6f0ea54ba686b90d101e64b9e0248110a5cb148c292834486830d741a0917ca5c740bc8be52e1889e1134271853303494b7e0548d60a463188c20e5195808201142584411868a48c419f412d82e6068c0d0812d082144560219194927f11cc49f4769a1be1d9c88a8768a5bb12247164f5b88ee3d6a96dc4f323114b6641a87bc9acf048c0b4835d1ace062a8e5c7e523954b5e0bb81a0a5ab134c271840ca5a70e1470d52d18df22b220b9c1730256067a967c6db10b5475629d91d4a59b1be418351b382e646ca965c36103414b260959104a58f) (q (ReplayFast.packedGroup 6 0x541e40c84b9087553de2b782e10a1653daa82c53f0add540e1ad950188ca483ea598839241d3ee62828fb8893f13ac24f509389da424a2b4c53f0ad11446230851090fb048443e4f9388c23e4a418c4ef10612e262768b889ebb11547ae5237a46e1daaa7fc5fb0e2553f63058086a9f7183c20654f98d8e1bc291ac3bd098648d422854e786b619649d554bb824652ea7acc47b171a3d64170520f817e1194a7382e10a1e142c25c818d241e4faaa7bc4bd28e553d6287856ea8e702fca398438a9e71bf4a78c68129c1466e05f846529ce15bc1aa88390eda3eec4098653233553be1648b4aa9db0c441bd545fa8be21127acc4bd09763d62a75c465296513060c6818f0a36130299ac477266953a618e8380a9cf11942b794b31071539618893bea9c71454414467b862219eaa70c36d0ed521ee812837b0a3621ec3f454df8c161c6a9d5cfbb212a1d7c3b0851b27554a362e486f090ef0d6c3f387ef10ee4254867928d098153761878718a9b71c84a6cc311210d11d62f68474a9af0a1c9f88280a9ab0d7c78954d38dfe1c6aa68c0730bda3452a67c8390add2d6e0388b5aa99b43ec09b54cb8b821bc26bfc7210e85247e48f813a9a43348406b8d7ea9931b3c80b54c78932125c17245838b061b7a828c76109864142a62c6fd22ce530e389860b0659530627983190cf552fe1ae94b2a96f01bca5b5187a19e40bc96d850f230d52f6279811f06ba1be497c8b2f0a1e18b2a5dc6f90c5952e6304840aa96f0c6c09d54b58bfe1c52a59c8131f7602fc8dbc18f031a13148db54b1823e063aa56c07f295952be03f8160a95b141c96a8160a4ff125493f540ba81620e2a55c46517dd52a623b847b17e9529e29f9016893f14ec24f54a580d60582a50c2d3258d49f6193927ca3375284232919aa94702fc8cd94a1898a10ea3d8c5a31f521ec2a4fc50f0ad524f620a80bf12794c463d78fbb103220e4988549d855e08fa928c04908111346268925084af3f6c12b8024a937196454954998202128aa4bc00f00420442415c7fd107912de86b84b709f23f1a289c3bf0a2620aaa44d08929120deaa4ac8370f8d524e1ab907ca37b12c48de90d6a4930efc99a8839102649225c8cb910fdd524666b8df303de37daa47c12306ae063aa46c507021e5152a45c169030552263f4902d22a1521e8aa8f64a90b07d49b35483951e040c55d54818392071c19f47678a461d9aa3fc83b205a23eaa3ec3bf08aa0f8aa3dc36d1f0151e615c947780c6079aa3ac5c30b824342a39c81b0f660622a38c6531c45447e88f8742a8df1b3c25a4f7d823e3df40c44e7d8a8a39f2a36c37d203a060aa35cab9074e2a9aa34c5230691519e1ab90238246408a2c1c58310d951962908f82a8c7162c01241cd8b560732a30cab705822992a2fc7f106f95176162837ca8b7026420e508da11a1fa2a2cd195015d515e21494190e7951561d88fd3232a4bec02650bfa17e062a2bec57d0cde12042908523089213843b254538c721534054847303064ef63d187a7101a22149de4e2388aa388aa28c4151a9a10aaa27c77326b5513629f9188a89720dc3de50458a924112a24c6730d69511e7048cd7040237ca59ec0bf082a2cf40c15247877a491aa22c24d0509510e1608380a0c302a483092a2a8830e94205543f8c722af2a1ec3bf2859209e3c58826a8771054a1354398a86127a1e5c129079536066a78cfb01963602a16c0bf082a50b2a1bc2bf16d550d61319006a867170c1d9543190322102a17c4ff08fa15da8b7c283050218c48b754219f8e50841db542d831e483ca13542b88b63e42a14c6530ed5509e22d8436908311b420a8840a4f30db493c4ffb89ee3feaa12c4ff078e11f42045423a0da1cfaa10c5c305053f0e39683451f123f0aa0fc78101c5507627b919527f5228623e83c709fe22849e2541b8fd60dfa319c6330eed3ede16481748afb19bc240857d1f6e15da25fc55d097d47b6850876490172fe48f68c02897f105405f845b2782062425f880b0f5550661d286cf19c539f60818e7ca82f048c81247d986f640943f4851b21191f063e087d90381505632185c90509504e02193d6a823402c0f353ed8b0a4fb2a07c47f0191503603989f2a81742543b0540987f20fdc121925580964952a03c3b507663f1c01f85bd048550163528764a80701c466b540199ce0eca9ffc04703b11f8e3f1835d060d4ff62b08682a7f713dc7fd91bd22094fe61fc8fd3076d0f2e1e58f38a53f162494f53f78386071c14053f5a7e6170c29b87370c9146c61fb91b0a7e7170c3118648a7e317140ec53ef8c4a19229f6c58f0c914c1e66b93071c114fae05f8436a7d3016404053e794720e9c51553e584fa19329f1ce3d1c121a3c71a53e184ee19329efc5890b2e19229eec45705c14f6e1268410a7b318c414353d78b9207629eac24d05714f4e12682b486c70d8c7c053d185b20e429e7c63d0b454f361698394a76311fc9d85243881a490c20553cb874e3cc29e4c44d08a20f1c2464731a67a1cc432453c785960e42257c4f9095d4f1627f847d20e94f0e15f841ea783105405f8189241e10da9dfc35b204a146c84453bd8e86429628690a4a77718e439f4ba397462ba29dcc3a1092a139a07bc12501ed49a62689268978f2f2c32c8bc6a76f127479253b580b2) (ReplayFast.packedGroup 6 0x10eab02c32b02c5371e37e8dc68ebb05a485f837d098e1f9c3f49095205a45443ae5603820245a2b00c55322461bac403874d00924022affc35b22b1502ea0590daabfb1bf490b55fba33a1d0aafcc1770a6d57de389871710e60cb2a4cc54729314706410851b238157d607f831f2bea05f43d0902d21f21fa409a80dd070157d606d80d90702453409a52b5a62e04d291bd2b5246d43fe054893d0f0243faaf9c7331ad557c60b492a2abdf02e4aea55ed8072020caf5c013015d57a62a3810102fd579e28081ab0afd4cae99591f8abcb0404821502b835640aaaf1c54b2bc302a4a1555df8aa614daaeec77b1d6115a60b48568abb7140c2a885770dd6201c891810f2b6246c438a55d98c6235faaebc1272bab0dac8fd55ad8e2a54bc2f495acaba70b2c9ea55d182f23fd2ae7c0f9126d0386070856ea47b0e04071830f29492cf60b480a908b62cf21b3c3670652142491e55cd893a1d02ae5c3a728f9572636794a6a83743e4a0d47898f121fbaae3c5bd0e2557162c285d52b871bc438955c1824a4272adfc505081d56f62e493ff067e4b9436387c32a5956ee2e493fe8ecf1bf43b38fb0ab7305dc399836f0689555e2e8861b2aad09263df87c91f7a160412455b783be4d3c2f8512b882a44ac21b55b58c8a558aad9c5b90c911db61b880c70eda14c429a845109c60692ad8d05702963feaad7d4c71fd21b2c29b4fa380fe3e8aad6d26909a203e40359072ab53276c52495ad2b522b8aad6d0572b570d343968373000e154c3758750ab532b64ad3c4f32b4b436c41e95a3a1f201b2ad0c0cb026d458e86c86f906b20dfc3f387e9212a40b484790812b42146c56c91612912458c57055a195ce436453e559f812a02baacec6172596023c9a6559b8392071c1a4559995da0e9c57843e188521a1c1f05597846e056a699cd330196333202fc12900bd516ea2d8536ab2b07140e382b6ab270d6c0b487212112131c81255918152348a782cf071cf207b474d4e659b8a3994782558f84564422ac6c311204d45862a39160ab17119ca51558983523faa8c5c5090656462aac3c541202956161119374ab07055c0a284e6ab03053cac04dc184da3702ac0c03b04664fa2965c5b1268141060d592ca833b049c0d4819ca077154481d480f8a9a02a46bf88830f4a203c820557f8cb2119c39091c310be130e40990952252130c3ad557d8c722e9aabdc5850bb655e63788718a79b0d949e64745a33a1d1204dc09b034555de2a694f6aad305dcab4557597220df2ab9c8392ae34254847556f8d9e4642ab6c35b06fa43c43f3503ba076477aab5c7212ac955a61b58f88aacf0c7c07f94438df20d64a4454058dfa430281dc7270dfa5014851874c8e5f40ec397918ea2870c74a21467d8dfa19f48a1520386563fe243bc7e710ee21c484a84bb2405175e3a887150e2e175c8c155658632421aab1c72d069e1d4aab0c4f300d9408e1889022aabf153c7e993faa81b16e438a4fd7858e1f543b9935c96b73f5c1244a27944e01bc5ad4a27a81a289a9b2c61726c93fae281857e8dc312743708feaaabb134c0334ef38b1e184273bc08f26d1019e7ee81e700ce139a72ec013001602126decdbd1b4e39dc1788e5c9b7b3bcc6de82ef1ba13bce17c82ed1de5556e7048d7b019a34f2aacc013001602023e3c7c70f9e555e0ef8005049555569848dbf081121d61ad8874a1930c64864503589ea40d2950c3652541554e0d6934aa40f481c849493d90263eec0b4893ca8a3152c7fd8ce301f20e94a28817c8fc71be43f153a588b24e92aa8d55105e60bb477755519b9a0b9c6e14e8b83de0804745554f9b420bb4707554daa92490c2464ef59cf2374c1768ef4aa97342c1ee8f18aa931414280848caa8f106422855458d1e1a547a7476f86be1dbaaa1c8392a831964a9a5321a05a20ec2b750338a16038699080e082bf40cc7fd409b8a120ca40b1815f00b200ec04d54638386518c0ec553f807a54f62df81d8aa7712642498118a6274c4c770868d1db54c4e348868f1e794aa609381a7255144962a99313224a1d32a9cc153010154de2329504a47f111491f545589f25152633c1ad000d31966328c670a6d3216a638c84aa6b204c84a8438aa671514a8654b58dfe1bec2d19031296954c633791ceaa5f142438b552da73e1bc2a95c203268154a67288e6903ee390a6d2cda505e239baa93d00b14e10c2e37c830aaa4b0b34a91d3850d6953de07f88748edf0b2c1a5838e82131dbc08454f5898a4faa285c53d08e215ba21ac85f10ce204c867856f05c2142c25c8434a25744ac7b954eb8aa61c9c3a64de59bca3c441798e82a93f03c408852058926125c37850bb8c1e01fc9e24439887610e42619204887b1194a51883929ea53da0c6c18f031a131426385190a3610f485d8762a6231194a7593111072527a49dc41508b602fc2a580a902d20624a3987ab0f5e1f943c3893aaa43003400482e50b22079aa54d4a917e611e4606551f8aa61bac599551d86b24464847551b86ae048ca8cc169217d545e37e89faa26b0b1489a8b8caa2b13b4250551386b60c7c1bd551186aa427aa87c0b316595436080887489830d6c260550b8e4e1a048c7524b8dfa492aa84c31106ed130684a8fbb0981527e0c7818d097a527aa51c8131f76528a988c7af2622))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa43f59095205a1f9487c90812272146c4ff90ed174e2b9c40349ff973a573c8914945816605d44e28a0513fe0b140548d4f228a28241ac86591ac20a746b94513a0f206ac0ba81a90a2627144a18a01128a0c3c4fc8107228a510c5044945940227140ba89f9022a0c440838dcc8a27144c4a1c72d2c01144e83c81a916ee144cb1681151b71144e83c91df035206ac0ba831902422ddc748910f128a250c5c982c509ea40d45d387910eae40ec240909517562e742ad86f90a264202887d079035605d418c812122721e4c8168791212a04048a2883117363e5688789369d2329cc53b84f500e240d43cb88051d220b1453d84812b9629d2748ca7300e229dcb288f9496ef048483c81ab02ea0af45bb8a731d220d541ac91a714fd2dde83c81ab057a04840ba831916ee13d47c6963896ef2e4c2778f8d16ed3e566dc932b19f52e7e11b8f95173e438cad54b9fa2aa3e5411b8175035e048c1ab8b9f058a546428185510aee114c162835729d229d485e90f12a1629faa74c2c506ae52cc3f394df86fe29be1888a6e973f05d428185510aee2e7ca6f84812a4e29eaa6fd52714e92e7e21894df23022e7aa6fd4df2c6e29caa6fc0bf2863523ca1887ae9fe715447f9514da29a40d28aacf95046e45540ba8a49035e04f405980a906562b641888d54a47319f48b35155846e438cad450ed858a0d6482890ec9fe714048014f95a0f208da5d7c0a914fd2e860389642970307b47614a7da932580c2c1c5b30b05281e08f93be87a743e481a4237846e29f45038b81062a04841e94237846e2eba573c3a52bc529f611b8baf0a1620ec8168ae7254629f2573cba115ce05a453e4ba19e762e827c1d65f0a152ede1889134976702a42858f9502f92e861a990b714f92e6615f94e8967745542b746378a02537a262c4672ce908de53e8b3b15ce08dcb1b8ba0846f13145cc8a7d247205d4059846d015235b42408bb30c9a0b146b88d4f0c6e0b740f48bb71ae61a1c6b7821f045608dc6a28d4119663fcc9b34bb7853a2edc6b044c5a47259ec53e8b3b035e2b9c0ba8501016602a42628ba108fa583485d8577278614846a7829f1f051316054845b098a35b42418bb2a47329f4b3d81ab035a2b9cb338a072c76413cb3c923917325904b37523982d2444491c879296775a140ba8b3b0352281c18c9680ad0b06ac59d5683acfa1e4ab40d679176e0decb3fc7e92cfb40b4821567981fe2e02828d095102619642339050976f0d54afe8bb72cf20d54afe8bb72cf606ac1ac8174acf702cc59c8a7cacf30d7457343d387a629f287fc45b21fd59de1628a7a898b02fc162893b098a44aab3ac35b031910e622c86390e4235fc32c84c310f1063632c8439017e0632407c63908e6203a5c3cb8710f158d68909634ace7195c32a8b5aace3031c96b55719afe55c443c5119a2321d7a890d1211a553fce7f99342a24359c459d86850aa219348908a7cace32cec8a48a7a9f0b194c23e8f84ac830dccb20566f88fa2ecc49d8ba0acdb04546d0566b890e579ab1acb3b14e515fe240857eab5306acad48ae6ac5b58d4b16563b823e58ea808d0110e29590e18f9642acd30c7c0819156accf06bc940c373000d417e28090cd0906182482f854f0e2a138494056658df2048c3fe511189ea4442916c0bf08c20efc08f922d2069346e0548d1aa52f4bec94b521d89ea01c490e5663838a070c11e55278a961ea605481690f523d9a940c4072b7e171c94047758eea549a838c4ed074e11541df907089670c642594827904e4c72b30c00f292e4fea808d04f1ff6338c02491b0831705a447d90110315597e7ca92a2acbb05a4b2dd17d2c961eaab2cc405091905960b28348acaf27ec30582d1296a18ec33486b4acab0d7c1cb4e8f8d8e3fa2743c6ff0bee1c6a733c6ff0df6484a723ce471d823a3c0f58e669c8f3a1c72a81f31c8d3a1e0f681ff1d0d3e962728f6b00fe18a47d252138d7a484c35d521b8076486ab29c3a714e5594624d81012c594ee600c8023025e4ee2b27c4fb0e3559360908e918632506c81a4e859d22080c742472f8dfa1cbc9a443678dfa0d9ab25d02d254559261d38f5cac8f01241da5645a63a1e241bb56438206481ab20d149219a153c003562dac5a29bab1fc4f3296f0484a5b51eb900e1bac2a98ce723d558f61a6922482a305440a084e6a44b0b4c912563b8246276a839c075020241cab1ac0ff2c6956a61b98007035656a2b1ccb7710622deaa0fc0bf2946507aa86c5472a192e7e53d8b9f2c6f152c59e563582022deab19c0a9262e40d2b18c4530d7558be0d79056a1431b94850562d820603fc53b50fba1f643229a7c5bd246538e602e8e3902b30564a084fbd8b9e17cc9a78fbcac5720cc330562989fa4342b13d2692691016e02d81470101589638484e6ab6f173c02995b68867087c21956238b9e0144adb537987a248ca075c0eb26f15886396874cac3f1274713561d8b9e56da114c03d0451586e2708712ac331c4cb0bc6fb05c958562cb86f08beb4d3c2fa5613844e1c52b08c37b0fd643e4864560f863e0f4a9d5c35b275510e63d988930f5e206405f86590871583627f847d251e49ca8dbc8150f5646da3fdc5b7075a1fec0e5560b837206d409391fa9ef70d5c18c8f7aac13472427356058a125812b03c3bf08c2) (ReplayFast.packedGroup 6 0x11942b788450fe220e484a8011003e02bc1ac9081227a1c8c44b889506d64b7a44bc685073e201c43a84650ace225c304860b090a24a49e5892a912f0dac4d3439b8d3e24d443a84650ace0e6c4df8897082a14f42b788391076211484a87e50fe2200c34286f906b242043b0913d0e461c9432e893306d6182c5c58e1f1e5212147b481b8971720b42d485a70851269e1cf839b1e4e3cac2d4882c900726fc6d189b88d3f24d443a84650ace0e7c1d0904b0dfa02248a28e9d216612244dc8991116a194c16284f3100610d434f89990bd2141420349398c1e020249ac7390b16166449a86490ace122443a8465073e004400f8f311e8202bc2138d6c926b24e443a80890a7e11942c980190ade20e441e8813212a43e449a899524c2105439084c306aa05d4329824d059a0ae415a80b903ce3bfca13860b12e212e46e588a925ee47a44aa49358e7221d429f8465011215bc41c8813107a43e484a839f0742269cae584f32446048418c8b8b206a04ec49a899b00d6182ca50c5050819488e232853f2ae615ba4d3c08910ea119409395ef1dfe4af4329836b211e164c00c8951133609341668f6903ce0ad249ccf3b011214fc43a84650ace004400f80af127222dc44d8721082a02a44d38d6d107220ec24284c30fca1824329842d05a6488a49ccf3b0a7e11948d6883b205a1f947cf893929421e7caf288c6a9430dcc29f84650022008c00f8019276602a420a842d1a7a001c318939f8696528249cc53f08ca46b441e90f906c23cec1cf80110b3a008c08882e5273e44741a588c32ac224e2b21c59d00461cb41a682e50685590619381e6a66714f49994b938c162e4ab1dc2d32ca9529607c94a49b230bfc6c851038bda440ab1cc2b9049a2542b16c1071bc5580618c8b96ab9f13cc87d49a7a1b6269aae5c8b5134e55cc45b55ab81fe25ba820c177208153ee399836f02ee1674011824d05ca0d2282dd05b0e853346008801901060e7c011801f20ae044ca7d88d327660e9c0388cd0a9f753ec83d8996a9f7040495652498c8a1ad2401d30f249e388a1f0c463241a20f4401883b0fca14ec27883bf082a0e9c1f09248a7bb0c6481a5337873e413c79883a711b54bde03892f70a0a25c297bc39f074201ac03894fb12e13696038806f1251368e43a85990b261a1432c868309123d0a689cd131b460bac1778da4970b20e49ee47958f2a2e12705c2f31c15245e1cf80110046007c00c890d100e245a4d1c9a311c615342a3895a934714fc4d1527f8a6a1d3268dc0bf1a3543161b2931a897f047c25f4dc98db6420a6cfc39f0022007c4dd89a120ae02bc9c980a91a69269e99b856f1156114c23192271165268e2a0853b12811e5e0088023003e00649d988d302420c64277903500e20e9c3cb880528f926862419226933f01bc685499d873e26ac40389be92b70e7c4ad49778cb2367a4adc9af100e269a4a0c39f0022008c00f80192766201c479490980e210da46bc39f0022008c088910490eb25044cf855f10ea268c28086fd24fd22b60b490c522ad21d6ad5890925ee26844a088ad1b9225dc1cf8807133a235c4ad81070a8e21d2ad5c99f25ee2684ad4c5511cdf1cb473752f7928222b46e4956b12ed39f62778e7c933f25044568dc912ee267c27992f7134656a497189a0ab534bdc4d18941115a37244bb899f09e6235c86d95ff107a242487c872d1cde154c4ce953f8202432297bc99f128222b4a0289092a7e26848d392f711ad54fe48488d7128222b4279944d107640b40b4885912b549fe86093b89283235c4a089091b9249fc4bb4941928232244cf4e9d824e3a72a8cc0f90a964052971c35925a125066e4897725c624240938e9d13460d64a8c899d09d64b444d09569128154666e48977073e201c4d094db12b54b8e6e4897711ae49feac6895a9cdf15940bb927e9a27368c68982e905da39ba90ec2312a7d372697180110b3a008c2c59519133e046490e88ad0652438c6e486f11a4d4876971899d2a32267c46b85470a02256c82489a120562424825921d29ed5466a8c904b13455466971895b2b5222b44ce853b09d64be4a8c55a9933a4a2e275810302424a2a9e7c1011ba54b8e1cf88071342412c4d193cf25c6546679d8908a79f53a44cf839f100e268427d93cea9d30e7c0088023220a3f9408852e38e42424444892e311ad4f3e456853f12b60e7c008802311ae0444a37903aa0df13b4837532ba05a57c290ec35d134533b62928ceca32f060c06f8167232d075613681d4a3d7047c90e51c5869a0d2c326516d8c864f3a8aac5510aed443e41b87ce83a7011c0e9510d8a021c4a81dd0db01fe47127cdc5c929f13a4615383909ae708b49eb46638c36198a6a2c0cd194910de1df83a7082a51f48b6843689930efc264947c974f433ca824b7796ee0e7c4034b9da89a12ec8e34b938e2a3e6c35a4b7789f647aa4ffc3ab0eed251632c84c28beb4434815451386d6388210dc237173e41e48ef81ab035205d4289918108fa251418c821b14f629d4876914514fd086e83c81ab0352144c8c091df08fa25141e8813d0c1e04f40ba8319016627fc5bb82c5043645145d7421b83d235bc6aa8d4f0436089c1198d451a8232cc2e785ab0bea21225bbd145176927fe18c835913fe0dfca7682c516fd27fe09083190fce)) (q (ReplayFast.packedGroup 6 0x105408f80e328e6528c0b3881d0f6623cc3cf88c69167004400c8559003e032443a80bf115702bcac847b38abe0e8c24a8551274d063680f80e30ab221d40c687b30a9a2cf23d9c8ab0f6626749cb896e8f673dc43d9889306ae0e7c37c88b3100e4acc4d4939712c522ce95989b891573dc43d78819115522be2a895b49157268445585512b6a2e7a455c841133106361ab80e30abe21d41d18495115623dc47991df0aa21cb4229853702ce46bc3d78819031a23ac4d0884111a522ae47b908f112240bc1ab812310ea02fc0c747978a8a3722071c0e30f2e26cc1b680e30f2e57f44d9479781c6156448888e302d22cdc07185591222256c471816912c245f43d5902d22c11566071892d0ab21e5c4588e9d136622ac4d79569129122aea6d89608f2f038c2ac892d06e604c40dc87972ad626cca7d89488f2f238c09880110046007c4ad849b0202044c05792ac8ab324b443a8011004622d40d488d7022626ac2ac88ab0f2e50144dd479790ea004400f89a1015e1e5c044839f272656ac69648ab916e022445945598352235c1cf8011003e156444d88b3115e26840578b951155156646b855912ee23aa2acc8d7063204842ac89a922721e4484a908f2b5226e22acc12106321be446b85590022007c00c89a1015e020c4d68c47132d26b609083190df2156424784ef22721e4484a8829211e0efcad48998935722d40d4892d10ea16642c98685280a1a0c4d5865906b20dac79749ab91ae23dc4d588b7058a56ac27789a78632411c86448b5925a41e445a89a70ece26fc34280110b32007c2c588f7015e192483b476786e21d9a4d3c501116a15ec43a90e7280a367c4d348b5a0f221d487389ad170a2ce445a4b85858a55fa59cc31921d926b67d88011003e02bc59c89a78a9e23ac44d897793421e5a496c92d0022007c4bb81ab015e415c4d68023134e23ac4d48f3b015222cc08981011a49269e28089772056162c2cc89ad03561924008801f015e41fc4d388f720ee26fa4d3c8750cb21404815858b0b3206ac324859320fe1a0c1b089a7129638da4bbcb8521ce22a44d6898910ea00442cc80230b26233c46b897b022604041b595fd132a1a0c4bb4b858022008c00f81a91152235c08988cf12f6040405780a91a5d26b61cf8011003e00644d080af135a25c446780a9170a06a445488d7010601c49ca8cac970b02a41cf9057272a34d24d6c9a110ea0044011801f003206acaf3905708a626b446993b320823cec27680b91212226a4d6c1ab1f6214e482b85012056268443a80110b3a008c2c580191e76441c04181132c760c9c37887130bd226b445588b5115e229436d9070935b26b407f810112b926b66d28cbc925b038c00880230032260c79d83611162238c5c2834b135a0b641c8896102220c9c07f892d010201bc66049ad81c6238c82589b310ea16642c989ad0d06196466d80a91715336e008801f015d2e2e0718875135a119c2448d68970b038c4a449a78b260064165876f2c824f4a21cc549087125ae42f934691fb54d4a67469f8a7a4e321f0c20d040e336a1cdc4f11c46204c5c240e390ea007c00c839b01920f8407188fd0d3e194c43a846512d61bf490b83552622246495e924f2a6d25ae329887508ca10f448c891d0e42254234fc69f123214f459e88f28d3f1a7c4b5947b123925ae23295012a0a20e41aa893d12d60d5c467496b85a649ecb1c469f91fa1c848f7869e91fb119405f8919203e247439089510ca61a7e47e82cd0d3d254629e841526611a7e12682b906aa498444890cf2a6d038e1f08019003e03242b38875073e0e8434f84850a0a1824206806b01c602fc39c891708ca004400f80af117602a4906925f108a18c43c5931d057a225447e493386be0c9c1c84895869e4b1a071c73908ca038c48b853d09d622ec2b580a9108a1e2c06f40e38e72038c87f894081c743fc232920d10722114a51878b0ca6038c15e924911851a7e23292270d3e02fc6bc8567036a06c441fc34d10070ca493b469f8e720e7c008801f122e241c1d380af1ac622ea1f0c87508ca159c1cf83a10912225440187390d3e02fc48a8905122e451c16283e1241a2474483883f0cb21414203886324e91a7e2b384890032007c064869f10e9200e44a85670912006400f80c910ea11942cc858b0c92200c37e87331266361c4a889150a7a466a4a8c465126a483c21e8355285124d631c89189267119405f891512322414a7082c50ca610d48e148038b16166432485670912006400f80c910ea119440191a11b1202fc48a492b8e4247ba44ac5670912006400f80c910ea1194825869f017e24546d1891c8d3f11946c4439b87363cec49a869f116a21d4232853d235a20f487c896b2ac223ca34fc36102ee590a1cdc69f126a21d42328567073e00441d0801f0736264429e880712f602bc46784eb015215ac41d88450fca1e2caf1939512e2141444a8609081a01ac06f80b912530dac44bd60b25ad22564ca88750b32164c2448683131219646b4439b8d3e21d42b38011003e0e6c05788950912225c232836b2ad224a405488c292530d646af48978022007c05784650ace26ec47b82c5015240a469b80b906d6582a44ac39b0d3e2254ab48950912b14f443a84650ade20e484a88950df20d643b04895873621d432d865d0a7a) (q (ReplayFast.packedGroup 6 0x18423b4c0e30ed21a0a3cdc5c504f61e6a88fc541264205f288cc5190a3657ec21651179b7e342a886d2e70229441e0438a271a1541fe27b92e6a0f707140e382b4a0ef002490c4e9d9ce20ba47314cebab763a725d7cbaf19d541ce31c8c0ca0e3041c07f8a1ca0cb002c8fb50618a9a4a8c31c80a92779411e03892b4a07713ec2dd86ed0e2540ce0818a948b7716f42dd90d0a04313bc8b095a30f413da600680849ea706a49a54f2f86e23e02795c1b31c352ebe5d78e989e531bb47fd4f27948e06a45334eff824e06a40cf4eed8a463ec2751c2af1d353a763e185c92a593a26023953c9d0b074405782809c8b1fa41be4baf84123912449d01f11262ebc0d48ae92a4e29fa5d7c89301662ebc69e4e6fa1e22072449ce6f0d9e086c82c8e85083e3a2453d82c504360d6493088930fe2537a744c32b1cde1b3c10d86370de60d649b74e8584363a061ac9261204244f2737ce6f083e0c5c9e18e811d0a06a45249163203e2ba2742d01f1d0239bc9e1841f062e439c574916314913a0673793c3083e0c5c1ab951b06fe1f9c878901f14fd39be737832b24c659dc737832b24b229fc6448e6f2ada2922737c32b19124964931821b1cde546ca8e8ae89cdf39bc0b48b37058a2ed2737c2c515c939961b5906a95b7045456d4e49833206d2721c3f923c9390653f835d149138de0fb93569c5f1f5442a85f09c4b1a9499e47db8c364d8c34785cd0cbf1f3c41b865e81d71f6c0754e1f8f6a1f241224e0b97161c6a703c03d045a54e2702c68527c9378e117953c9baf00fc9c34dd18b5607c42e785f29b971a9c9614dc98b721aac3084da786d60d226d2c6b10e35361e020953a8e931d246c34da38ba24d74a4a86609b3f3f1cadd90d09b0f17049024d199d463d340fe8d189b0b13b488b44c1898220e26b9c46d1a1d35a673292011b4e0bd46e84d6397be0e9c5e64d5f87a2402269dc55126791f2e30d93670f96092a69ac3b30e3a571a696c0711a2d34960a495eb23f1346e35492c290ef0d6c43b4cd189ca55722acc4eb0ab132f62a68d7e8ff7150c8384037806e1fea656c4ef2c05311e27b955e8beb06ac2fa4b9f8dfa4432075c2f101d52e562779498971700f46b94b8584de4e825c0c27d264d2cf622d93c0885f14f421747e382461f8a4dfd409280d26ee2a892b89373153ca0e49af808e04424d6c6ff0bb64d224d5c5850b221bfc2fe964f0de11e562a08794935311c4819499d8a96267428c8517223e4a8a4cec54b015210b4830880d0a3622043a1415f81521524816906d254605f428d80f902bd2666162946706fe143c3f790cf1719265e89180f90246062a4bbc03923c1252e50b8101151d24e67a48e810412345a49ac5b11ead24b61d88554923b0bb41788e828dc316cc37041f3925a2474a9481f303f6395a496c92d1d0a07fc1038e88925b390c720820d1c9124760f581f11701246668181ef1ce1245e2c3961492133bb46d648f98b624d0a45bce07116e1a2c3478e2e916f38143438e02916b0bb470548b39c7a38b43448e3a9157297427290b28edb1a043b6417f86e21a040639236820b109c78c40a58a8e0294082817e914b150481d489d815221d60388cb28f67004400c8083003e02bc45488cf20f625c20c6cf53031a3cd22acc10123a90e162a98e6e831b12746f140e3873e00442ce80230b161564071818d070a22ec43a89a1120e1ecc48c94e9121a0e9c48081190de21b6c0838dd690eb06342ac80e3070a412c48e88750b32164c48a86830cb224542cc858b114a1ece45d873921c615443d98b33122e22740b386cf0e8d0e162ac818d01c621d42cc8593070a407c341891d11760e1448a8659073e004401188ab1232245c4038901023258b2455c905058a1c841ac9118914b192449a8f4e870b407c48e88bb1342004400f80af070a22740d78cd0870b24144d080a90022007c05783850a96241c19592630d9e420c48c89170f6613b40b38b3112010e164838011003223e40428073196506360c68385114a407c4ca48a5870a038c43a904b11ee05a409188a51342116c4cd83bf27812296091904b070a23dc43a893b13750e1607188751156148c29285511166116c45b8573070a22942ce802305ca4a0a452c58b0b3219241a5894b1e810e1645588b3116e0e1445a80e3035a153c2b9887508b6154493b80110046044c2cc859d0b160d2c1c5864f03b61bc417286bd1a26498c2f488a5118e255c4ae907312450e162ce8023070a0e24172911c916f038c008801f015e00642ac80c9116a22cc2c991bb090e22dc1af963b05a60c9c0f382ba916f21d400880190d5258ec194808320c922d607188ab0aa2162c2cc89a10c921d642c986831166156443a8011003e006406480af116a22dc32c8d1b11d522de1cf8e371c4a109c69d48b58a020e7c00883a1003206b42b9840712721022459c0e31156153c45a48ab9156038c280857708a622cc45ac875031a02fc00c8559003e0324071839f116a26844b893951b0922ce0c680e310ea22cc46748b58eb221d42cc859313121a0c32c8d8c91670e7c88280f9100e26440b4854d030252fc3ce48ab81c6156443a801f0032554c06488d7116602fc46d8011003e22aa459c0e30a0215dc229955310ea22cc44d84ef017e22d432c88eb1342242446948b590ea) (ReplayFast.packedGroup 6 0x20f487c94b721a6299226bcb43157215544e78ab509e614f46da8bdd09ae2aec39086f9272620e441d883d212a41b487c82d30eb6194ca5b8b9314c936d65a18ab9139e2ad4279853d156e18e49878839107620f484a906d21f22f741b0904b15761c8499986f924161cf455586530d9e031c8fd92e1296e13942468a65064e3fe25eecb43156a273ca5a8a5282370c8408d4b4396862f748538b431b6a2f765a18bdd146a43dcab48a00a1ef2f74519846f168651cc2a5938d13c5429e1b9963d2ad2001a6ead3c909112f765a18bdd01520d34ab492fe9b6b06c4b1e4bdd97ba13cc5a1894d292a528a5eecbdb01fe045458c8b43129a30e41af835d1ba92d0e2a58555214e0d845a18a33146e283c5ee8a3509ae28e439086f91766142c41c883b212a41b43ad94a70e86280432982f90c620d2c16c8e79273e1ad493b93d3044641c25eec54b08de02a488c906096872d0c61b95a717bd2d0e2aa90a717ba135c08a854b015243dc5a18db4a1ef2f6c61c80ff02fa1e9c884888529912f76853817721fa569c5ee92d121ee57cc5f050fd933a30d287bc3730c9a55f4003950e933b18e4239899ca14f429c51b95c713c5429ead184f321b620ec41e902d21f2412c87e915902d2429c42c90f6a3ff0b7ca148308a3e706c470d47fda4aa3c622aec7150df61bc2288c11f09ea15741df922d23d602fc8f9830f0bd21c6c379851123fe1ff2adad5b5146d579629885331ad5577e0438d0aa83f2aac32c941eaba730ecae5d04b2b55571e82595b5a33e28e2ad5d19f187955ce79d8b1902d230dc79d9573163156a62ea871aab472c6461b904b2b23467c61c5573a4f62cdc61c50e582fa4394072436791b2236c1b3555f81b615baaaec5411719554618b9088aa8701fc0ad550788ca1be41ac90512566196441c888f2a0e4c3aa2fc2c528be2e32a9cd5430add54a61888380aa472c7c57894db163949c693887eea9f756345ee54e98c121adaa6fc65327a5533e22880e2a7b302849ec4ba7974e220aa5fc4632a6952f622884e323f552d6a5e904b1575507606382b8a21336846e9838906961c548848de4a5a3436c41e90f92ac220e484a84f30df252f439092d11f4e482c578835517a2194c5bd80c72ba52d0e86d883d21f2558441d906d107242542a086f90e421d6c32982d32c7e2d0c5c9c32717254d9e1ac831909e650725c8c31917212eaeab48baa8f831c8c0fa87c126cd2e461ac84f306f62e44ab254a3a8e62aeca4cd5a717c1525686d8839107a3eec87c917d21fb01b45784db5822a28e455d8be1255e55843c990f9205a20f40be90fd01b62eac1a582d91b690da61b495fca8e7253451c5467865258eaa0ed41d06fe2e462868b90a8af09341af92e5067e1cb43a895d11f1150a60ee82b289af1ccc26b4da5833e13946d2839685b7182c16d54278ce6583226bc1770aca0dbc86084d71f01455e1959656923f047c1ad87212a261b4c36c831f0fce1fa43f59089204a3eec9d5906d21f212ec37b816f02e252c46bf891f22ae185402780290eed5076840940986320de28e5d43b248e12e48e55247a876491c7c854078c7226729f2c28b050251d49f7522fa5f648ba9e5c549220718e482dc72120b64242261c6590e42152431c84150986202443c945680eb13d403a91029b3f4bec6cf93d7096d4f0e28181a9024e05729e0c021001e052c0884fd9838e07247ec53bd8aca0b94a6386cb2bf141c6021953ca06741c481989c8a753342c73c82091e3d4e9e818874ea74307c474d53938a7a46229b7c311062a27c24f7cb49169627bcab58b3ea6bb1cb46d34eef8a4a0d1a741ce831dde398c17a8efca07f4ddc1594f119c7e0be46d04e839d0639c41778f108c83190440390f5009240fc80453579c7634f42138e26a68f3afc15a5039a07239c472c820b19c940e681c8d0303fe33ea81cc20520714cc61d083a30892038a993c4cf2c354c861a693a8a637194c584839b162136162a18d848dcf154c39486e70ea13afe33980e327093ae675f8db505d23ae2988c4932bbd4b7e007802102314b1e2848e87206252d4a9752b9802a002408c412d9ec604b204dc36501354ad608a92a6a55f041c07f8a389d3b554474e8dac90cb23ec432879c9b77002c6dd4c7185d631c2956c149250700ec0884de59bca4a0c17a82f71b594a0e6e682f91ce144269319108a4eb1b8c374860b2a45497e1938242a4a70af406e80d11a41332e66481f11995492600a800d010148fe396827704ba1d3c67683471fea37d600d8df4a46f0cfc95783449d8737bc70882e71c1939a698d85251ea5395e73482050416395a734cec3040239a204dc1a7024e026c8d4511988e618e488c469b88de1a6a913d1510e85428e8519018910f0d64443415b8656056c92b521988e24834083967d1075485e0b0815ba4a6056a907c83b0a15480624e873ca3f31ccc1a451f786460c744ee51e1a12a433c5ce51d58a9a11cc054863922324a8a741c2e705d63a0a26bc4d7247d406628286fd2031189e26b862721e90b6e93182db1cce1c6a85ac54d21693f2e6718fcb1ff53e6624091ba9aef3e648494cb59aee035406e8cb49aef33340698d76a387380466980d71a6d46be2218486a35b16ac1048f568f97023c0f787caa3371b8c366516389f6139a2dfc5bf0456)))) (q (q (ReplayFast.packedGroup 6 0x6e42894e69948a310c6228e691ebd4aee1b981b92575144e1ac8512a577126c08a92bb25fd51ce18b8ad4a18705a427790c2a85329144188c26a83f2bdca03c10727054f26277953ea74b0d6439d89e89063048418c8830a73f55ac4ee53938e4a29f29c1c31128854ce637c9488a6673d9441c883b1f2b42548168f94a65705a4614835b213e2cdc5f24c2998522f9a990c16918520d5ca868a3ea61727944f592e313d14bfe1b99299023a4b3e9678a17142a2844968c35926a14b3e18c873b172e4a961ac8be68e7704042778b4288bf1c8451f845f0e7612ca94cc36b22753dce36790828f131e247b95281869e4a928dcc3bf08aa204c8dc50cb9eca20ec83687e50a8e432c5d995e30a36573293ec6db216948ae18b9026a44f51e49e950cb88e202a486552259e260dd478350c3acd2430c8b0460385ae180a907c5c3081547c670483751c4144e62a3913923ab415465651539eee0b92884c371034605cc071812c83470dc43b680c709ca068a883c36f02ee0d2272ec0391cba02ba676cced270543fe9d4841e893f151c24f84a5020e2bca87ec1531c3541c61419071050d29c600a812514e143de1419413050d437e1888a10a153126c08a8373036642a44ee81070622365a854c1010632365a5cfc4eb09de279233ec6fd0a12437c2a891df20f21d942b1867d215249645cf874d092e0cac0a284011fbd437e99c85510dd21d32869c68101c642a2853d0df231d418618b8311168940768c48839108a3eec3f88f7129da2bd27fcc10706221b6c1c090b50fd13f0e08392ce9efb040427789a697a33dec5e849a7858a269a776c1771eda068426c8db49cd3040427790fa88bf0404277854721921e4c816906d244d01d622f80749b6b15542224ca5ab1a2842614c357213d2f465908b93824258025b0c46f0d392d0e18c9610966748ac3a14b2d8fca18e49dd849d208928b67a985251dfd180e32186030d79289e39c88af915e086a4b5c3592c99236e37c93a4907f0dbc44b45f5835e34aa1ccc319204d0d9e22c92bc864334e480e91d481370c841cc88db11b20d9c04d8a5286cf0c841b3883f0be918be20c862e8beb0e64190836721c62ad429e8ab708de25349c68aba86cf0d9c1cc8ab9064225ac55d89ed1122433c2fa946692d749ec1b345f587320c840d6850b15690d9e1cc8ab9156e18e42a4836720b62aea1b3c32106ce0e66190896b107e17d44b5839906423cec58e904b06522c7c2858839212a4984570835514030d2c9e8496b87320c8479d896b0e5a17d458d955d107640b45708d6b02ce4a8a2fac5f5073125ae1cc83211e76152c054850b107640b4a458b1b23aa2c722fac50b265620ea1ccc3211e7617d41908399035a4d2c2918525015235ac9854399873255cc190439986423cec1cc85f5a1c6253458c965d18710e66190904b065217d41cc896b186d0e66190904b0bea3cec1cc8b1b2cba30f21ccc63906420ca40548b4306960e644d4ce3b04ee34f22facf3b0be925ae3b7821a927b4c0c14147578252058a2fac1ad1632564461b457b91221446867850a89af40b490743e586ca39a21cbc0b913510c861cb84d7064225ac53b4321872e294c2fa832109ae460428843218bea135c2a88397156e4c8459985c1129a2aec1a6847314a6273c1af90d31f8629940b3853300de0b0c190942f283d0c861618397139e01bc2398a53023e2a842bd84f50bda2a1c19090351efa1d5c05c83e48beb0e5c52985f5072e135c49e90cd0a4614946b58a76927b0e5c26b851185a62a8423689cf154201c428085111556120494994fd1a2117d62fa8397059629da2fac5f506be0e5c55b8ab909ae412c55d8a770696093486992e514ca50bc161957f155517d61cb89cf154201c41af8ab714ee0d2c8698a65010e0b0c67d457b872e2a842398a53139e135c55585010a210e5e26b83970bea05dc1b081ab033e134c2bd85231ad628022fac39713c6135c2fa839702d258dc516857d2cb628e21cbc4d7127a06ac1cb46018c86180435e493d927a0e5e05485f505a60d7c26b9149244a0e5c1a583270166289c652493d927a148c2928d6b250124f62fa84d724f20d7c866811525020d2c93e8a27010e331c68680ff22a524ee00495ea8beb24ec26b81ab0bea24f44b5c1ab02ee3bb46b5493d8c9a02cc10d957d165924ee49d8b9313c628d426b834d0aa251cc1af90d313e60b0c239872d0ea618c45b0942f145a24f44b5493b97260d3426b835f21a61cb42a887530ea217047e1893b16362d9c03790ff185250bcaef493b869a135c1af90d302ce02a439685510ea618c44a6854b08e62d84a17893b163e2c4456884150cb20b0c8f8842c96c30d341af90d3220d24ee08f893b08e62d8403782c3263a1e0c8168bd101fe24da5c9cb9313c628dc51a847302d241825c9cb932ba62c6a5c9cdb51726135c1af899d163a307410d811f0696093449d92e5273630aa6dacb9309ae0d7c6da8c3b163a307408f893b185611f4940834b049a4b948ed4db5933a572c58d4b9387a22e4c825835f1b6a2c7461f928106960b2c1268391067e0c3c16f87e29b6b412c6da95ab163536d62369406994b021c6524bdd83560d940639298972702a40388d3d2bda335a5a1c64d016655f46b844d79686135c1a689cf156a13cc5ee83610a16) (ReplayFast.packedGroup 6 0x15ac5e4807f1ed626fcadf456b877e50ea22fc9a7136a117c5b982bf2bae42c405c90291865117e305832b17da041c27585090a8e575c85880b9186611942b58fa1239a20e441d86cf074a204c816871922c23dac28c845d08bd26d67e190b121962f624d3d0b1185e310c5f395d701723c0c4a5c9a709722054a1d493786b251b4880837c91430c5c899486da1e64d44830445f984e2f3c7e18c228757029422f8a2707551d8e23680732639128e390951487572e54052845f0a02407c1b983ab0c020cb482f84a3145227d450a80a908da0afc039810721c9128e1b9832d0e42128c36786db0e2e27bc37983592aa1180624d860b10da417c241830f21e6285405486f906b2041c10d817d05ae1e743d186bd0d76180484a880d0c62194c4508763145e116c852486d90da28a450a80a91263041c497cd7702f921b625186cf24c60c3c87944a38a8e420a1d5cb95014a117c2808685203e151c24d8373148a02a408a894b142e05f436d879d0f42204c41084a32126129425c8a2b074a0eac82f84830c123ecc205832d146208840f4845b287636bcadb8dda90630404280854720be120c304830f0e261384adf840700d60e948ea81348efb18242828fb288bf029422f901f0efa20c44369333020e55a44fc486daad2280a418d01f014a1cec3bec77d147e486450b4785823a4a623bec37309661b3c94c84d309ca530c693445fa03e117ca03877d12d225947fc8a148efb117ca0383590df255ac9678a11097a2b2222fc45f148a310c5f6875d863e4b1222fc45f1f864b3c0908a1688bf2f9c51f845f1cf918b62ac8b970d9e53721a0c319062e27da07ec6f906810296052875d23be114c07e901f0efa45943c285510e72151ca0386f906b22bd40b4821b21e2048c404862d2ac6145c31890968f0b2ca49cb8bea8efb02943ae80fd203e0f9c3be940714263dec57a477d94862ca48618bea8ebb03f4052901f0efa1d746208b2907062faa3bec77d2ad2501c5bf477daad22ed23aec5470eba13ac1ac901c8ebb501c5f147478e72086a07ec0a501fa0b1439c821b069e3b3c91f90ac88f3546c57c40fd81fa029480f84790e8e4aec162951b0a391d1e2a395d7018e48f41628359280e0df45e990510fcd11e623c82c52ad22ec47b2884517061fc4a9440fd814a0dcc07e907907ce06ba07ec2c5203e1d1c3ae80fd09d6126c08a837303720b142a3957501da44d41ad91f713ba27640838d930592276a07ed01f13ca03b407e8a108ebb1d1c80f82c5238203b23a3d01f014a0dcc0dc82c521d255a41b5811d0e8e3d9441e90f927922824a0389f88e8f126c08a8747147e501c5084747820213bc7c692a51b311b7e4f58831161d18665f3939716491476a038af288f311e40b49397185111e657c8b2506223d9484c883b06aa40b48b081671f122ba21f3c7392ad2086a180c359168503b69908b25172627aa05ec3172671029618080ed0a3a02945f48c89272e2c9a052c51d01da0c0480f8619191202f405240fd86b6041c3ae40bd86b21be4a038af702d2131409190f117ae18b440490bb0a2e2f3423c8547093602a46b1842a817711cc27680730bda0e9c98e878507cd0296162854706b21be435f816921b2048c8788341062e18b43c0879d1012195432b8931125e145c39180a5015211cc49b8f75085603f405e80bb13fd1afe37c8359058a2b54a39916b21da1f9c3f68b15212a1e1c3b0865308e63dd498e80b900e63e1c586461997da32249cb8b2a8b675194a17451d81da0c0480f851d0b6632243cb92ee8b672fac64493971651147664280ed0602407c1628c892a363d7c57c43218fd234e20e0c5470e8d03b6180901f091e0c847be8c45148226dc4da855b020213bc1ac86f9279204847bd831909661e443c990f922722c9c3ef9095105240b47cf87eb0b660c1c185821b03ba174c07691512a121d8c15e865306d64f4a076c6bf09de156c2a3848f14fa1b7c392886d0ec61df430c81c101da14727fcc55b091e048427786f927921e44414835906321f7c18585d309660c1c35f87931f3e42542a39407272642027bec3211efa407c7fc9407142944063f3851b220147061ac93c90632506a39dc3590e753fe67be8a448643407c1908ff92ad61e5c5094ff994862e56080968327910c8664283208e8f1d1c8e08b948643407c7be83210622285a4d3c10724f90c064d3901f06023fe497f940717d1160e7b2883b1f3e13ac2c152ffa03e269c1808ff922d24aee2a3923d86b2517a8b4d40717c9160e42d858322d1356e0bb836b1ab542c606395d69ff3407c4d383010a8e310c734cc45176e2fb2180c301190a536c8478891219e3d945f14c85858a5472181c2911d590c061808c411f862faa180c5090a8e3fe47e1945f06aa0c04995900f15f10c067fc8f651072123c2ab84eb1f86151c89a945f06060c0441483bd05fa321418b8b4b06aa21143c587f108f60b141b981b50aca049c7348353112e02e4164923d1d7a418c2734ff997ce3d7e1628ff89cd3151c7348fc3058a44d4767831729de2e0a734cbe7020e0c448588dd297a306e470d494b820e252a4d3d01f2576269c7348a3b86b24e940b48f7b213e28f24d3d2bb134e2f4451d89e70ad2290a4d3c9a7173f55ac8cf8b9f2615269e99089eb173e04044d3451386e6)) (q (ReplayFast.packedGroup 6 0x117e83e850a872f02941cb881b08bd250eacd906a9037206c891856509261cb40bb85530a6e104c40383a501f202a47b08d4d02f9206e891881b021a049c4038049070a45140bb89b11cc9206e403912300920e141b9949720ca1e268e4929888bf02941cb89430f1211c4054881b0a96022427d83730a162ecc41d884501f240b43f2906d0fe24a8c45085190a3610b42158631074a12d436786e50dda1d044de8b73046e42c41668ebf0c16550c22f481b811202a42a584fb0a162ecc41d80f9205a1f9483692a30a32146c7b083a5096a1b3c3a08bed01fe29123c4c789072d1fb63f695088f1302244db95d70172049c4d889b309f60dcc8588c2f1036308c4da954316de0afc3c488a09037105422d80a9077e479c895881510360afc816878b16de05f406f832b294926de044837303724b5c05c8a3f0152031c6178be701fe05f43ce87a1102643e4a1d84b9219126d6086810f1ec5250e052839709f6152ca0289430152142c5d9883b01f240b43f2906d2546146428d8f61074a12d436787411cd1250e2a58c41115e310a319c4570c664afa497c6271f56177c27348ad876212d21cbc397228a2eaa1cbc8ad06e60e5c0448c391472152c05484711766142c09380f91076211481687f10f1622845b4836b02b601ac8cb439786e6152c054892f058a22bc61f8c37072e20fa497c0a9115a05dc2b28373186a30f451a84711766142c37e883f0e6642cc07c8845258636d43f88c59114236fc0ad8b66915f02a488c9452915b22b40449499187122b61b9813103720c642a588ad187244d461e48ad8aca1bf41b787331dda42ca44ac7e71f2a1fa23e0ca3d21be43ca07dd0db107a43e441c90950fbe13cc37c8359063204849b3845506164204a058307027603ec3e048118df20d6418c956b291203e407f912317c91ea6844837b098e12ec8a7473b8e7653b23cac49328ea3f423a6d1230dd6154c249856502ee1cb44a187510e9a0d3c7e78641095d1cee22b92708c67493c2b740f7821a03da055c0ab0c651b7e2728d2704461c4a30cc6390c321d0a31dc44b01c5186682291510c030e947df45838c722d8228ec72b22461bac27d849325ce525c077918321ea176438944a5838a071c1594455ab9e436a034c4e700d208ea21bc0a917110eae2768455086d04f63908e7c81db03e480a40a5814a0eac07684a5027a14742a387a88a3b289c28e810706b21e5c054892f02fa2c34816905f0fd20caca8482bf15a914762a3849b120223fc054851d2302477c2a88aed2b32114c24084ed15de20447ae86cf00e62cd4565451d8a8e2bdc8418e8121e61b3c5d48aca827b129480f80a5075603b409e9487027a4e5c28e813d06b605a47b887ab1f7640b43f3854706e606040c180f90142160c830837716fa0af432288948b0706d4935451d827a4e5c995413d8b061474a0f81e9027a2bcc1ac9061020e0afcb3f8376893f07a41b98600827b1cb40f4849b06e63d9441d8f9f027a19141a7928119da1b3c37486e320ce127c08389012b321824a924601a50204f22c1c51d283e160ca038aca8b07126c1b9832b13f6498c36781b524d203e496f90671222595a28ed2d10a3912ce31b92630de61b3c82e44a5a03e02941d580ed094a12cc51386188967160c18784b309d6151c0b483571ee2048c3d58fbb205a1f9c0c1931906ed160e2528739115e129430c84b302d213ac2c1939712da25bc5a583571ee2048c96383171f761e5431d86690fce114c1bb82bd0d71160e305926305a21b3cb318b3112de595a259d21915f1129625995270b06151c5958af9020e1b6c054817d125e1e8458788212292120c30484a502a651022c1c6190b062cac7e18af88967549c25945838c02160c30c4601a72e2fb22c1cfc3265512ce5958af9020e3f0c592905f134e2c3a1a0c6ff0df645b2076c3410756407c259858301da1b7c1b98ff30c011b7e18783731fe61c944f245838dbe160c4f546df9ef60dcc7f98b93164912ce1a083ab203e03b425986df061e564c9cb8a148dbf0c3c87989e88967549c4f540ed86820eac052901f0e7603b222ed56b164503b62778101061e151c45680ed08ba1b7c3678830868302941d5901f06e60d042598ff3093604541b981b321524a9c300cd67272e2842259c4b31ef6160e9cb8a168967160c2b390a888bb12cc4f54341a03e02941d5845d068218047bd919f245627d2300d3a521e655ac18b89d8868318042c1816906ae0d04a0b4583964a417c36f445da03e02941d585830c020dcc0d7849b24c61b3c4da845d20be1c74a14849b1c4e07049f349b586aa0dcc0d78e1705a247c2300c56701d9160e05283ab0b06498c36784b30c01160e80f8b9f147511765928c432a6628fa1d5c0a50756160c22e49a7815224ba4b4c60b1f4925960638f7690db3afc1d18b8f01c5160e2c1832b06e655a409e472586b242622c1c1770e5a0dcc1b595692162566c0719657027911761d58c8908b9117e24286b688bb0eac052901f08be21b496883ab2bae42c405c8f65108a1fc441c909510260eac09385090a8e1be41ac9407210244f43b0896917ae259428b87250e462d2432e845d0656160c5e680f9295d21b68b489a706b221b24d3d5d721620b4405c832b0c1614242a3849b29b6420c8478bd30d9e223c38c881909c2) (q (ReplayFast.packedGroup 6 0xfee403839f22461bac2a984fb0926158c37e91a7239e1c9ca75916720761c4c3a8861f0e060cbc8cd85a3292e0cac0a083fb1fbd0dde22e87ed0a820ddc58f835908f111768d3835508ba11e42a0837688f3150458d8af108de49c4a76445da34e0d543ae85090e72256c5ed8c35163226940b4902305822d94195923888ab18fc87a43e7a24603e4ac3439b81f602941cd8455141e0f9a22ac3e7112a49e44a143e788aa0dcc0da845d07ce49e423c8af716560c442b4c35908bd11e693c850908f20c44a6d85690af60e0428887ee8af71a1415f8ad715d20cac305824d1c2a384c6fc937b0b9a186c32f45698ce62c5ca9b88450fe2228456b832b1c2d11e62bd8af888bb49e449b439b81f6117450780fb08ba257c07d80a508aa0e6c33b845d88ba407c4db854128be44d41628359062211e222ecb21133a2c8a22ac4550eba1174407854102d20dcc2b495fd121e0d548ac887129da228a487c4fb0ac61bf4a3d94c52772266222ec75d08aa117493c89bc88bb13ec1b9845d121e244437e947b298a26664f990a08ebb27dc57889e30eba2c6222ac4550735144e1ab899888ab11542898a0f8a8205a47b887ab205a060c7dd88392abe546a289c80f08ab144c2a0845513ce2edc4ee44558a820c6422a913501fe2bd2289cb210a2611724ffc471271927de0b48f83073228ca4fad58d17cd27ce27d86ed0bfe1c4a4f5c24d244d26fe08f831f204915a62b4880e937b26fc4de94db273d26fe4f5875d15f126f65c889e8936f2bd459494db164d259e19f92b10689257e44a8943ab1a467c5f3493795e62c8ca6d8b248cef19dc44ad58d17c919deac6854d0dfa538434080e30cee13ec4af90ab2a36409c80a82bd061e418407c8b7d0e32480c25a824d269e56cc4a145698ad22254aff811f2c1e2fb22b4c5692982563450b445d93ca11745924895ab1a2852407c3991949144e591890f0dfa144c30cc6e50dda1cea289caf313ca153437e84fb0c72144c25c94e10ca61a0458984592252205481687e520da186239dd0d329c10f9e2a08af12a4651ecafe866f06aa1cec588439b8fda0f9c2a6839b06ef0ddca7d439b8fda0f9c2a68b1b15e2548c23786fd29c215bc3298681107620f44228b1120da43e43f8839b277655848a18b090d9e278c9018ad08fdb2c64ac68bda87cf2c7461b8c3b0a820dde2378b3a81f703ec1f383768eeb448c8b288d7292e1d321bbc0a506ee03ea2ddc6cf28a10e5e24080c7251e475a1bbcc8906ee0e5c3f6880f0a9e4334b30836b11ae0dcc2dd821b0c9f1bb43728ebf0a9e476c24090cd1f620dac24981770a021594166824d056a0ae403181970eea193a407c80f142a0d644df480faace2fa4162854b015224da3f6c377072e1fb41b9836b0b761b3c82c464f8c9e1ad23bac54f23b6120486687050bee0f3c7da464f9f9e43d4327877527a516ee2a790cd0a023fec671907f1f96486c7e38f770b7651d438a832d05a2527435a47ed872e1fb464294db14251fb6ab5839686ef32241cb87ed101e28dc0548359063204845ef80ff02fa1e743d0902d102643e43f4806d222204d41bb84b9183a01ac068943b0c124f14615480faad6152c1ac90f31d020c3c25989f28fdb0e5c2a580a90fda30ec16289368fdb203cab58a34872f32241cb47878f0e1fb23e0c0a928a10bee367803705f50e5e1cb854f280a1f04522854d133a290c8ed90cd08a6120451580a9146251443678a09112a2054816906d206e4a8a44ac4151c46479c32980b906d60b349ea47c1872e153ca028895219a1f045f68c2701fe0c7c4b347c18a9e476c24090cd0a9a26dc07c80ff220a2f3c5ec83a50f8126de2a791db0902114c8668319136e2f3c60d80a928a205f436787a10f4640b43ee880d0fd20becaf188a1006d26de09083192c652256a028895188a2fb416280ff063e59fc1c04895a80a22524b3c0a9208d225618c896701fe22544ce80a902fa1e743d0902d102643e43f4813521920e04450806b01a212e45b8943b0c1e4f1461849678a9a22bc5f5489582420c644ce963318491f06054807109ea3d7228bca45133a290a289c0ff0a9a21f4864851b16650e5ea028c3f17c204549578a392bea267461e8ddd0152120c6978c1f2bda484207dc397014a144c07d81270e5a145c1c29123021a043c408478986b222541be451786b255a45d2845f06222dea07dc37301f60e148918807292e4194024878881f70d6428b850b108a1fc4a7680fb141d145eab48ba48a270e5c05289b70f82145c289457b8a1626c45d9883b074a03e4836956f0969145e2bd83590df215040bb836b2162575c28b94d9062253b438f87e70fde1f7c86782372312093425e91130691145e05c80e306b20dcc4b38bd7136a11942b78839108a204c84a87f1210244f428b8b4923ce550c5e6457b8af6423a289c513072d1f064db89bd0f8127be1629436937b0d644de8be5137f5364a76851b2c961fa24ded0b101c6575c27d83730a9a423ca8e90f32106536c44582bd20c21b3c4af8b7d20da26d41268cbd096a550c318930912873f1c142481182ee0dac4a147c1936e20443e049b7936e142c42287f1107242541ac908f29da2f7a4dbcc3729b62f6a4d9c50b17663e0c4d8883b01f2146c1d2906d28de1d024d8c0a92116142a40dc66f231d) (ReplayFast.packedGroup 6 0x1f064ce8c148777153c05290cd02be2fe43c9911082b7374c90d8d0a826704cc0ad88b10f820eec4a5c35128ad22c60528a1f1422280c40fc35109451f06099815b014a05d4327d5691601056e39c80a50abe086c2a8850120f2056c871916515d6241448195db15fe177e083872d069e558c3a88c931ba6191c31f814b027e43d4826903082b714040ad835120562774251d51f13ed056e052956913bd04ce052813302ea056c50183bb9e762b8a0adc133046e02940ba815b1fca554c0d685252c6a431456c8ae909462b820adc0a502ea28244ed89f90356415cb1a84a3013504ce327813306be0d2c0ad89e516460ca42a693d1115e2c820adc24d06be0d2c19f94c725ca313c7ec95e5059605dc79d8d5b277a56bc4588a3d14221cdc39a812b02b6026c1dd8f9b0de21704141415b89f64ba437687b121ea402c27385df27a504ce0528c0f177e2c0450f8c112162575c5fe80b902b630144a5813282b7575c06280b9014a42c45fe8c0f18221c8437c8509024e0dac2b2898312fe093424989b50f82276484a881f0eb6056c329941105692766404887923221b3c57384b4903f124c5fe86f90a12204c84a875b0ca60ad4a08807f0ad62fca3e0cbfd18220b3414f8c0d091219642338f428cbf0774a6f464f8c9e197c3d2c2cb06be0d2c0d683948cbf32240528aeb160a2c1c64487a50a9a02943e08aff0db6041c32f47c19912029439086f90eb6194c93083550a9a09343e088af16051f062a780a5059a476c24082b9219a114c57e80b902be2bec20a881523cd1e962a680a5111641b480b86cf0db60f9c57f464f849a193c16595e506be0d2c972833f0f4a476c1c88ecf064e276416189e709062784043881e8f4b06ac96493bc8c9f029451289df014a288c2a68a0b0c9e287481986db0cbf405c44187a52085193e052836b114e288c454854f133a288432f864f23b6286c22987c0941f487468549f795b6026a4fac1eb1cf127ce095913a93c73af41768e58937b05dc73249bb92ee024c056823a936f402414549a58cb252fa4ccc7cd0495257e1ac92b292b73cc49368d6c92a34794b2393c2928745b4321893783c64d1a03ec07d25a9246e1288344922b486c623491389ee153c8ca80af20ca26e2488c45712a1243e01c8d24921b05a459e46e18ba2198201ac0350dc11b7e26986de92171364668445d87421172451c733220d228601591ac912b1bec8cd45478a8e32b2438c5ab2a5519be04d8a948cd701148d846658cd6199433780e30b4521b62c8957a84af520412b480fa53e1d3a230c46123d51fb66948d3301a235123c4c54f09ee0a2c1418787812e51623c1c09928b11deea7187908ecb402c9a34763859a4f4a3aec0cd19751c9e44690808e073b3c79086bf8d2a3c7a33ec6d30ef519de16694448cbf031c339848125c1190618f81348c5f199c12a862e8af7465497d8284896720eca82445d8b161674436439b87420e8ca6743778e5a204207dc6eb08b903b637e89f30dca15ea05ed4192775029605280fb017a0ddc076839b0966597425983e70dd61b3c82784530a9e433424f835920b251cc5868ad500e60afcb2244b3aa4e12ca24fc9fb0656182c1f386ed0dca413c24080e30a9e433482b850105a24cfcb31849f220915ee37e873323d912ce827848108a6153c86684b324f22c3c58b8ad7015201cc15f876321ca1e0c07c87e515ce4412259d04f0902038c2a790cd20ae1404a8b860b065627ec93282d1123648bc37d86ed27f6127e9c281490d6a090c1a0929688f3460c4dd439b873659741cd854b01da2434485835908f22b44195965709662c7223cc3591d020afc7bf90cd16122bc43c387628737549c93c8b1e81db0dcc28090030a46328cb178ff3073603b44f1956b16390e6e1b985012006148c651962f2a4e2c7a1cccfa902ca168a1bbc0bd06ee03ec1cc952707350f9ead8901087370f9c1cd95db136d0e6e48a89130dfa1ccc1cd90ab0ec90f9e80f899d2bb62cac57b831104360b1435f832b05923b121cdd5b124b10e661bb80bd01f60dccb174377817a0ddc07d80a50732549c58d82c507362c7c1ac8af129b2146c28680a928d90e6e485890d0e4e19f21ccc0fb017a0ddc1b98ff286ef03ec0528377203e546c1cc82c518750e66a8d919f058a30f21bbcb1b163a407c6428b1e81db0e64ada40bd81f60e6c1bb83e7093e1504076912301f21bac23c926507f602f418885692886246a2b4c8070dd60e7c22ec4fb2236154c885845d224502f61fd912301f22be456583590179127e24f95192245127e23c86eb24ca127c5694479900e0e7c27d86eb2236154c8859123292e1176320872d22490f9e1cd837701f602941f3445585d2383a1f3c3e708aa456cac6854113fe2f8222acaf1062211542b48b1e88ab242c48691cf2a62428c98d43e797b62c640b4835720460af41f38455174a1914940834f049a43da22ac9a50e72256c8ab43e796322f6c519854b29ed0dde07d839b014a0ddc22e83e708a903b6076912288ab448c07c847908aa4e0c57a4455a24603e49c188ff06b21be4396880700920e7c375855309f61e24a4482c1061e2b2c56c834f23321d5438c947508a911e62a083fb15f22edc594445d87f6448c07c845d07f627d41ab912301f205a480a850d2975117657993831649)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac05580fd02620c3440f8c43015603f40b5816910b21e747dd91d901721f7cabb8355023e0b2c18a887d069612ec12691ff067d0c360b4830d2042026a186c0ff0a9e13dc098834b062a128c1aa816d869609340b6416b815603f40b580a5233e0d9c07c80ff02022f0c8918bbc831303fc1b3416b81fa04c405580a518222f1407f8189182e15440b54189862a047c0988169030e0294458912d181613d42a785f517f103f61a8818901fa2df45d880ab233e0d9c11b81072a3e026a127c24f207e0ae207ec351031202ac28b834b05960d7c126833f05be03f432f830c8a2f28fc1a581690a2e3104a2b94531885145e194834b24ed128e78392d31e250d460c480ab014a0d445df8c05020e128a1a8c351224603e405284a398220d9e0b4851721e21e748a84351814a303c8cf8c10831302ac0c4873904360d9c87183510946597450b451786ba52ea1b3c73906ce086a1ddc4930f050d9eb2e80a5144a140c052899513262f142a8855f20f2576c2ef8c0a831302ac1b381890716467c11b438b86ba0d2ca6a4367815606241b38a170f4a2e0a1b3c0ab03120d9c7f2809b035a05a43d2823720de58d21b3c18914120eec28b904f090258dc5184189831202945e1919f17890626b2e80a5182e048c1b3854d02d20294b1b80a91806060c240879d23b6413c7dd85211816062483780b910150d9e05287c086871f0460b41d38cb20d9a099c6530ec502ae09980ab03a6193c1a18af316fa0d442b28961026216cc2a988070dd6339c28e8750868704cc05581d30c9e0d0c1c58ae2868704cc05581d301fe04c4396834d06c205dc1a189f71ba61b9c7f4464f8e72086c2ddc3512a3e16ce098817c87170d4409884a283a702ac09980a502ea074c5df8aeb014a04c43ba8115177a04041a78dd283a702940ba80ab0266193c05281d302e90e1e038806f1699074e2a880ff026205ae396834f0ea2374c0adc6eb022902ae09980ab02b605ac5798b7d03a60d940bb834b064e2d14098806f049a48dc0068f7727d2342a18dcfa91235074e0e98b7d06ca05dc9928131168a0c6c0378cff049a492491b41d386962df20b5c1330156056c09880ff02d608dc59181d3064e2db41a5836102ee093491b841100de00347bb93e91981074e07f85b282d704cc07f80ab02b604c40b58ae3164a1c8473e809b09f60d2c1af824d25ca05b619f92e91d1e374a0b5c16b02da03fc18a81d30b760c9c20f806f2d0604d20e9c0ff02620e2c1c48327070e4b246d0841f03a6044401d944687170c540bb8361128e25243908e7d0136159407f8131071626745d6963b1b9a41dc36c84fb09263a1c93186ed0dca3a3c25583988db3107c0e9931f20710e2e1c58e168b6705dc1b0834b062a16ca2ddc3151e0d05b607f836102ee05b22d9d3db1b890bee1c68e1a82db0d2c9ed8dd282d72ec42a680ff02d622bc620416b82620d2c1b093d11ba6386c1939077263e267c5b7415b82da056c57b854d02d622bc57a416b826205ac8a490cd20be153c1c4817d813604549e7416b82622bb4038816b013604044d3415b82da0bec11b8b2b01fe14042dd8b2702b602a4239817d0f3a1e8487c86d9162a11f41e385b32aaa35b236cc81308e619643a0912882b703fc0988b0d00e20d2c0ad45bb81fe04c42dd9149219a417c2a7838913ed16ee0548131161a269c038809b078324544898cb285f705b417d854d078216ec4578ae48b771c8473e809b0a9e03fc28081310b7650bc1a58dd320ca41dca2c80c91aba360c06580cd1a163b3c01d82d5010116ee07f81310696056c038806f159e0b5449943c18e4239f404d854f0262433448a89130782227456e43c182621c8473e809b0a9e43344898915209e120407f82d90782419483b80c90696360c0ad83c3819635721e0cdb9198e035c69742fb82622ba417d83bb869627da17dc54d05f622bc59442fb8a9e04c48668b0f122a244c44e416d826206ac82b92b5013505ae48a891322ed057e84a8fa6815704cc052815f160202ac0528c11014a2efc18a8c0f0e4239f460284fb01fe15344c1897f026222bc05481b9181a05f4304879d0f421e9c84a90f9110a498409a919106aa01ac36788971eda05cc96a92e7125a3d8a055c0a5177e02945f98c0f182225f44c084f501fe1c842a6887d00da0bec0b5816d0f260f0c1e0902d20da42d40be87430da61b6405542fb8ab6048437c85ba838303bc973415f82be02945e1854d115e2f0417d8bbd020207044d386cf10622ee217dc0a5015204c42a790cd17722454489887482bf057c052817505f6302427780ff2d0601b217dc3bb0e4239f405283150df21534098811501fe22bc0548c0702fa1e746e98dcd1a5e4254196827f04e61d6c305894e82bf057c18a8121093603fc05280a902fa1e843d187dd21f22034888813517ee01ac0378b570c1e4f14600845b2bc60beca2844c388b2130a2ddc06d0ef621f20afc3bb0a9a02940ba85bb115e1c8407f80a502421be418a815f0f262054445806d222204d4930875b09722fd4035806f06aa194c5aa860f1f164f1405c943b17fd1d0625c806c8b771c842a6854f01fe04c405291db219a114c2408915122602a40be8cb30f4e01c44428bef0b761d021ddc0a5182e0eec60588b189de3c0a1ddc0a5182e029407f81210776) (ReplayFast.packedGroup 6 0x16a423e80e307a2324c64b80a1019a4fdc70d8d830ae601641268ead050e0a0404782450b8a00f470387cd1fb63c1c42a8fd1041a4d8439684451e45177e0298ecf0a9a3c742f58c93192e17d46ae80392bda02bc1298e1b284215cc48781ad1e3202644dc872d0bbe0b1455283a7156d17d62fa843100a63b3c2a68f1d0bd602840668d8300b246bc791824d1d5a0a040479363007a1f3c042883704623c7c3478f788bd7014c7678d0b0bd602cc3b8c0d71ab917ae68580531d9e17ac6ae87711086120c3a348b18e4222be843830f20bd210e68585eb1aba1dc41e880531d9e324c64b854d01a23c7470d8d8308fa15cc0499309015e3c6412680090082010c0648dd31cf20a0c0bb956904023f3c32480370b824eda3b8c0531d9e1dc43fec0d11b051dc63b880531d9e1d1c24080e3012602bc004800f0086032473c824d1ab60dac644820105061cd44a1889c8ee3014c767874701a2360c0499309235e02bc78c8f23008639e410081cb0f6a1f24126937b1d591d1e2a68f1c8bd7342c02983ef81ae3b3a12dc0a11e4222bc145405380a6096c53c80b31aba0fbc2f590cd0906153c78e87471e42375c2118f188e8f02cc0538d5c86070c0c6c145eb87de096c53c805305a2021c169889302e90fbe12d80b31aba29e40298d0b07de120c2ddc0d91e390fbe12d80b31aba29e402983ef1e421abc2dd43ef84b602cc6ae8053084a3c7435882d1084e3c647e090fe84b70b3402940a7884a109c78e83f91e31014e6498053157a23744708a790f4611cc78e848d07a20fbc533825b07f210142018f191e3e16a42f5874704be09dc1388ead1aba39e405180a703e2081c74d8f0705323c8c30d824b0f9a1ee43fb884b039a0eb436a849b1e4a1c1c6ac81472356045477a4747957a299c7908517084e1a1c3a78d5d1e46504c14c93a11cf1096e5338abd08e63c74685825b04ee09c46ae8e79019607bc6c1864f852e3a6a12dcd0b14ce3c8428b874f2ac6154c12d864f1aba09bc73c93a9040a1c34783464f9e42028421387fd0511096e12d825d275217466ae843387ee04121f7c053059229e2029c05301cf1d1c327405387de097c13b82711d5a357473c81bf011e00bc2e88d0b0866148c29285510a9e4b941a393df1bae0a5414d8f191d36360c1ce824500a61f343b880e705c910ce2e88d0b086613fc1f782771aba09c473c825f1d5a023c1648d2b0aee0b2c1fc8405048a3c6478f87cd0b6e1ee49a082071e0e054c19645d187de09c473c82771aba097c75685d125ca0a7414a88b08ba310cc27f83ef04ee35741388e7904be3ab40478577048a1f343dc88a101963c7c6c183f7052e3c6474d81ef039510ce1f782771aba09c473c802f04be3ab404782c90ba2210c685843314d211cc0658f1d1b0646bc48fc29711633c8c3e58e9a8867342c73c93a903de16e42198e9a913b270c0388a608ba317d41388e7904be3ab4290855125ca4fb414a8e9b053a0a6c791844d1b06186c2e88dc916b622160f88f1e9087021c9a5815302923c1c6e98c4705e650cc1228f1926461f321f7c2c91e4209347568885113a342c458826f1cf20fbc972829d052a210c7918e9b0f9a01440f7944e87df0b241268885113a342c458826f1cf213fc7568f211926325c2bb88430f9a1ee447c93a903de08141f78e9b1e0e176c485962491633c846ae8289084e1f0c78c489d9d5a3c844588dbf04de00e46c18e79015e0244aac93690f9a1ee44178d2b1fd64b941fc8405052a3c6478f889d1d3520be0a981491e0e374c179882e91633c846ae8289084e3c6492a8eeb209d22161268ead1e420b246498c97116235741378e5d1cf2342c01582cb10861f343dc8935110a4ea40f782050a063a6c78385db12371c2403348b19e42028414488af9f8e04122ddd04f0b763c722c0c4211e3100163df87c9200a09141238d83000a160430d81df1d463c8a44ec1f1039522160438d0b110a39e447c8205065a3c1a442c26f1f8e04146ae487d8126360a43ac8491a1521667918e9b0c2a368a2e9c3d10909015e2e9805703bd20c648f9017225e544a2ddc425084616ea40fd36b1a15202e7678d83019a03446ae8d0b0072088498182b28f83035406887c08fbb27bc60682c316a51f0678e8d0b00fe12323d3c1a706ca02041c8822105651e96a4d8a9c8f47122478e87a308b630b23d1c48908e63c723d0ca1900e627c23cec121063245341bd454d81b6035406e854c8f2707dc0f581f51e3e283c73c4783949e0e9c529477b839639e23bac10309de4a223a0c3a715511b6605f8a928cbf41cc607464f8c9a147479045f59832121c78e45df95362a643378a910c720e9c2ddcf2128663c622d9c5491afd15366c191171ab9147653d863904350e2e1c582368a2f50fc55f44a38d2a169cb0e438b8c722eb21b3c4ab1f9d0d460fa8e4e83134f04741416d81e606120b5d19f178503f61d38bb8815702ac07e816b02da06240b48b7d166e086a0b6c0a502ea047c0b4818717622e0c10d80ff1162216404d879d0f42153c7dd90f923b244445d1942f173505ae055816b071605b2186c34b25e505b60b580fd061a2f9c0b685bb17d905b60b6834b0b6505b6098834b0e720b2c827854f0a020d7c126839102da0cfc19380f925d22d2cade8f29220a1c349fc93a8861b)) (q (ReplayFast.packedGroup 6 0x15d21f7c6a70ba9077e02d8d5d1e4215340ef8d0b00b635747908ecf00a6159c0668427014e360c78c848d090a38c498041df80b60fbc6ae405b83be3c840298567016609bc73c84210bea016c43e4421816609bc73c825d1d5a159c68584711e3a243c47c87b50f922374059826f1cf223e43da87c90f7e09747568d1b1e46555c32741df83be00e47678f2100a6159c05980af012e0a0c42a86e10e8d077e7678d0b03be010c125c0af01261ff20efcd0b1e423b3c73c820111f21ef441a80530ace02cc1418097015e011478c84211e3a077c791824b1e3e1a54aa58dd101a21c0a216c2af1b05092e6e587fc83bf342c10088f90f6a1efc48f40b1a1fa3c1a000c5ab0b9e374442888530f7e1edc0ef80011ead02469b180031ead022e73c8ecf007218c4050856708a624cc78f82030122401c0588ead0116251c79186a522ea12343268ce707a2092a048c56712663c7c10184530c6202841358ead128e3c8c35292c3091a360c1e883f90122092e78c925d006e1ed429d920d0f9220ec12587e50c3a10b24a3c9331e3e16ac101894707a20fe49b08f1910a61edc92e494792663c7c3478203090a404c2188f191ef2512c92e49338d5659623ddce8d261d1e9e35291748b6f16ac10087bd106a03443dd425b9cf216ac6858ecf040212343528f2304b63c64aa5936110a61edc0e544179cf23b3c3358f190b6e159c355848d07a2114c100863101424d0c01b87b50a7648343df87c9107603443f28d83085a1e9c20b8f2326c652144998eac80b707a401c8c93192e216478f820703e23c1c74d805b1c7121f601c8fad1d5a16c430b88591e3e21f41e883f91e321e3c0e58f230f7a20d4470487d90b23c7c01c8fad1d5a12343548f230b9a21f49da80851b0601745ad8e9a90fb00e47d68ead043a0b5c74d80b116b621f242cc6b12cb11b860f480391926325ca1a8ead0dc23c7c0fb820d1d363c1c02e840380b6021420194108dc3185c2028949091a12149da805d0d0a1a9c2188d831d363c8c9b2910f0dc121562b385af0beb11c478e45af9d9e00e47908eeb1e3216bca1a8ead0bea0f4420289471e3e360c34a93651f7a1f343e48e9b10aa1f4402e8e1b26c20b1c7038f23055a48922facf21091a121421885f51b065124342823112921a9c02e8858929300e463e49479e423c7c2d38ecf0d2a010c04980b104c63ab430b89431d360abc79186b526c217342448851086258aa4a1c5cf0be620d43e3493385463a6a48fd4851d3603442f5490f9cf2342c6498c9703d24ea40f782050d623a6c7838489091a176c388890b078e5892470c68726bd23769b28d8290870a6479145ef9d5a023c0668d830f4e3c8c34785cd26c61f3442a85ee87ab0f546ae480b8b8a09c411447db90e2080c3de8835019a1eee9b08d831e461e9e35292c28f471e8c0f8864e8f47186c9a681ca8f1f346c14c8d831d3607c412487b503951c0e7518d8287ab108c78e41bd85523c8a084c08d00a6159c0848f1f11421ed43e480cb1b06346c1488f2326c63ab2084c6af00a6159c2dc93291d5a032c2448d830886247a074c1bd073a13c41ea83a710520154074810888ff39e40e5887108fd042e6ae80530ace042c2468f1c8beb00f402c9301046202122eac5d50462464a2f5c2a31b050c0e34280530ace109478e86b10d523c8c18185df88621212181c6151e3e173468584271e323f1c73c93a911f258ac3da408d811e023418145758ace12342a6c4251e3911fe0f58f1f18ea3a6a222ce311e3106fe78e8f210d7a10840df425b8b8648ca0dfd34f1e31042e21284231e42404c78c40e78c9256cc907405380a63b3c0738a790a9a3c740df825b1aba042c6df80391b0602bc00982531c36111423f8aad017e29541b587a7112d111624295ed02a642c493b81b48217096c6ae81bf00a63b3c073854d1e3a29e446f88e31a1603446c18093261202bc78c8009001a009c02080431ba639e410081cb14ce1eec3c7810b154611fc306824d019208fc1418d5b03c6190c7d4410b80e20e9c4e88ab5021613f425a8ff51de9096e0df868500a63b3c073854d1e3a29e405080d7014603346858e1b1b06016412d83d1014e0fe42028f21049a3c6478f86a51d5a0a042d48f2326c6381c2e687cd1e0e215410685f284b7014c76780e7014606fc342854d1e3a29e412d84850d561a942188f1f1e4609347569363221e3de20dfc0e700a63b3c55e87a3058a0b0c54b8a6724960d7c5608f1307220d7440580c714a9039e0df80b31aba17ac03580531d9e15340668f1d1c36360c2ba857300b2039c2418481088a05246238a7514e60eac53b4445810648847e98f192ca629da0dfc5eb00a63b3c2a68f1d088a120c24081bf1aba36fc01c95ed1b0602bc0ce82531c3650844878f1913721e0c05f8aab074e2a7a0dfc0531d9e153478e8445090617ac05080cd1c36360c2b9824d1d5a0a1c14081bf011e1aac352803d1dd63c7c791921f1e3216a430d93630b9a1f6c7a98149073a1f344258c470e4647bc3c1444580a63b3c2a68f1d0bd6177c1fc84051e323c7c2228d5d1b7e00e46c180af0026022c1298e1b1d5a09143e687b90ee638dc74d85f504fa39e410181ca8beb3c7c76782830e06381c10b8f07041a29a2222c5eb00a63b3c2a68f1d0bbe0fe478c84051e3e) (q (ReplayFast.packedGroup 6 0xc40528432878b00c40528fb680a73c841ff8ecf00a61a5c78e868b1e4600cc307860b0b0208c468580a7078a360a053c0d11d9d014e1ff8ecf0066182c01880a503de014c6ae8175051608c406b8d0a80a700c43058ecf1d363c840f480a1039615d40538d8304623c1c6858ecf006202940dd80531e4516067678031014a00cc0ba82830552360c70d87c1037115d67908e9b1d9e072c6c18031014a07a40ba8283222e11fe01880a5084a06f20e5c1e9039639e4118844581a2342a0e5c031014a16c416387d50f724d0c0e584451a150ffe01880a51f6e00ca0dfc22d1d21029e052832b14422f04ab080ff262d01661e8848c806700cc7908e9b1d9e0ffc78f847f0b0200f40df8d5d019a360c0538058837f3b3c78f81f7083e06fc790869508fe16045b585a70b5e098c78e8ead0aea185c1e889428b033b3c0fb8f210d2a00c40528e79083e0a2c00082c707a21f549da87731c6e360a23fcecf1a1607dc02884a31e410ffe0198e9b08fe342c90e83fe800b0b1c00287d087ff11fc6858f211d9e06fc3c9841f05160ffc78e84051cb90ffe34b8b6b0aea0ffc2c045758d2e11a45af447f837e00c4767847f1e4114462138d5c88ff037478e80a50f26109479180d12586360a212c68b037506fe7678f210d0a06fc78f86bd0d6a173c2d381f72b6e17c46c188510f7e1f2443a8511055216bc7568e771ab906fe7678f210062029430487930aea342c23f86a71e3a06fc2128d5c8aeb1e4c34281bb1e461a9c2a6c0dd1e39144676781f70062029420f82830552360c248cfcd1c6d11fe767841f0d0a00c405286b91e4610147eb8d8300b24ed401e828a88af00f49eb44339f9a21221f9c7050e160fcc0e640338066357405480308863560c0dc422984524db42e48714882f40cc505425d814a274a019c25d00650b665aa80a514d107be60680a5157900ce16c8f211d5a00cc16580b280673a6c01880a1057a0b741378e7900663c140f78d0b01c3042470d4033814a2d545a9854108f6038488f824900661ed449a425d84ba02ca16cc2d904de02ca16cc3df05b2107c17d8f0487bf0b3401880a502e90f661ec8f1707be34121ecc3d907b63422201c50906590fbe2e785ab0be24b649a043b7975e0edc0f881fd19bd0ede73a8d0903de3a621d6c49322c50e764eb8071155109f6372900c83af09f40eb43058b221774ae2430393561c5217fc5652c1106968e481a484fb037406b8d5684bf00f4625425b819201844374225817e0eaa0ebcca901b634420e6c085010e142402f406180c203220ddcfcd290905562ed87111235042e02e8039080503a60748cdf041e39d2074c2030402342205bc3d1090d02c61e883b6814731d4685408d85fe3c4a045c9771b05016602c808480b710141f7405780ba08944a4405585fe3c1a029c2ff05623c4a018c05b016200c440580551e3a11c402940559cf2015405880530ace00c402d86af091a0fe478c83f110b23c7c244845303be357404682bd0c6229ec02b86530d3a144443340578c9a3c8c02b84512a8e148429880b70c95015e14887a31d59015605880530ace00c402d86af091a0fe478c839d10b23c7c2d5848908620f4422981df1aba00bc0dd808d04be3ab43c78f230b9a186c3d18d831ffa1f343e787b90fee212c41b81cd075a198c36a920d0e461bd442d883905da1242018cecf0e8e042c78f80b1011600f402d85c51d9e014c6488c9508a63bac78c85a9222a357401880a307a203a43d381d71e4607a410b822d0d1e17342f98e9b1e0e214442987bf0fea4d6c02b83ad00aa0c14275882b241903a605183d10162022c7758f1900b644546ae810b1e3e16a476780530ace09942f740a380a6159c24280b1011600f402d85c504b6075c10b8e9b222a35747758f1902163c7c7678c931922325464b80cd1c36360c220921f026205540a481431ba6139c379803114e64cd405180e91071096e0298567091a016c04591151aba0994756808f02163c7c02985670d0a1a9479193630f9e20dc2ef8f788217022c058805b26da38c413e8f1907aa016c05880530ace24ca045cecf0e8e39e476780b100b6014c2b3808b1aba042c1e884051e3e16ac3ed410b9cf2014c058805b01163574767856720263c6423f810b0f6e1a1435586a50fa63c7c79180cd0406360c4a38ead1c360a9c1638373244a04260a981b88163016c68580b103be35742dd805b0162042413891790162016c357810904e2014c2b3958f2a99042668581091e3a096c06c8d5c84b702c40ef805a8213342c73c80b100b6077c0848d5c83bf09dc05940b19a163b3c3b880b1222a016a082c45714c502c66858ecf0ee23b3c685805b00a602c41e887471cf23b3c2b384171e3e16dc45040b19d9e016c02987471a16159c20b825b1e3d016e790805b1aba153402d8d5d1e420c0c0588e791dd60412058c05303be0c0c02d8d5d1e42029c2b388591e3e123434286a91e4610cc0f482070162021a219c5cd0b4e4e04965430380b6357468583030196360a181cd0b03be10cc78f830303fa193a181c30307a23c842198f1f0b4e077c02985671a363c8c47088511066173434386150aea122421886608aeb077c2ba82d1083d15d616681de8607077c02d8d5d1e42014c2b38303091910ce0ef805b1aba3c8402986b10866) (ReplayFast.packedGroup 6 0x342c0a3803080ab00c401683c4806300b46858ecf01a203746c18f1d1c3606d40638488805b00c4016829702b200c668580011d9e015405380310402083c73c8f1f17021aac02d4031814e01543428ecf005a342c01880a5000201dc6c182af1e46035c06e8d5d1e3a2e0405986ab1cf209ac78f85ab01223ab203bc4451d9d01567678d0b00aa01dc06b80dd1aba3c7424693092a92490a053c0771d9e342c02a80d71aba024c057804324bd01560168d0b0bb6029c6c1947704460aac1c8402d805a0b4c01686851d36342c01880a51d9e07d402a81bb1e450156685802d1d9e0004352854c805b00b474d81bd05363c4c70d838d00a906f601681599a16051e6c1800103be0f0a016ce9b1a1600c40528ecf03ea01dc0a38f23290a03743e28f1d0efe00b478f868f037500b676781f500a200b20a3c0771a163b3c961854c80ef342c3fe8ece805b122424680c707a20fdc78c802d00ee04c48f940e187b2038208bcf6f0165023604688de81d3141490f40e19e36341c1ee8f14815b460c3668f6e814700f40ec409789f61b94389408d814a25fa045c3a1074618ea02ec0a517f9016e0eb8cf51a8e0364763405789b20582029c00f0042045a01cc6e3101d00162e0940c800300e40008053000a17ac10b8d0b051a029a029c001000a17ac7908001000a00e41468ecf00a6098c0668d5c80a73f0478c842725e2357201cc00500020a9402b80531cf23c8401c8ecf000a0004791868b03d23b3c01880a505420b1c1c887d504421ee447c8d0a80af00c40528175049a0012029c039000a0004029824d083d014e73c808d1d9d00e6002828d000100167908001000a00e40298ecf0d2e1a543458f1d1e3e3c8c02d82af0ffa342a029c039000a3c8400088430d0a1a1c3448f1f1e3a176c5c285d10b7d00e60028031014a3c840008e7900723b3c14186950d1605d478f8f23015a107c10080a28073000401c8f21043e3c7c0028687108500e601c808b0002210c01c8ead1e4239e4029800080733c840028031014a00040ba828900722d4c42186870d123c7c78e8057084100e601880a502ea0a2400088431e42001400086870d123c7c78e8057121d00160008039000a01741098217042a342c1c880a70556360a02ec00503d200e47908ead006202940008e790b6201747678091012e3c8a056c2230159024616387d50fa21ee43e48090812f025c11080ad855a0e4204bcd0b014e10b202ec03105aa42da002c0ad1d5a025c7678031014a038478f80051d9e325c6498001041a083c7838d0b01d201740a3815881d3097c00040e180023c8404b80ad1d9e41c47e0841f1e3214449bf937d1e3e1614107881e815b3c8401c809701160bec1658f071f823c640568f1f042208a468540ad970a144204bc0011cf2025c7678283083e023610082030119025e7568e79007200044218f210002022c029c2fb00a5022e165841e80a73c1c1028295052e342c1c98d8300ba4c7c7fe8dd30f9a0bcc9b84039800200e402982130432085c68580a71b060abc7908f1f0b4e3b3c0f48031014a3c8c2e68e2f058d014e01c8f2100620294000817505120a0c10e82d70842303201ccead0062029479080010072014c7678175050e022c1578d8326ca1f243e882c701a2035468586e11e39022e01880a5000200e40298175050e022c7838ecf192e324c70d81b9021205140ab8d0b20160344a3b8d82811700c40528ecf0002022c5aa820d041602360518f1e8117010c76780010d6a1ae402b824b1a15014e01c803107be42b413782dc807300c40528ead1cf205d4141828900620294790817500020a5c16680391b062d547839365040a1f3470d8d0b0f7220bc0dc4039806202940ba8f21059a303470d8109084100ce0748e5319ea08247644001806607a40188f211d360294029808d1d9e022c0008d5d012e3c7c34a84911b0600e40df81bc812f3b3c6ae81e9019a360c01c822f1d2100e67908ecf1aba00c40528e7925960aa43db8f230fa61a2c16340019d9e3a6c79081e9012e3c7c34a80ad1b064bc478f8e9b03d239e411f823d00720c9400083d1243d02b601880a50921025e04b8ecf1e4202b43458f230552360c76780d12582342a056cecf03d2072c6c1847f1a1608e4748408b811a3b3c01880a51e4200cc0f48ead0c2e022c6ae8e5f2b3a1f2473c80d70fa2342c16382310d7d022e0468ecf0062029474d8f21006607a40458f1f0d2a10cc2488d0b1b7e360a045c08d01160a0c74d8ecf00a600c40528f21006607a4118822f1a160e4405384251b060ac4791408b811a3b3c01880a51d363c8401981e9015a3c7c34a84330922022c68540ad811a3b3c0298e9b1e4200cc05686971e3a19ac78c80e11b060c9c4dd40e19d5a07a405382491a161ed4118877a815b00c405281e9058e072c3ea8d830f7225dc0498d0b11f202b473c408d80a60b3c01940538062029474d8f21006607a40298f1f07fe3b3c34a80e11aba03340ba8d8305160a1c0de822d1e0e386c724808c837b03346c18031014a342c0dd81bc81c3014c78f8f2107fe3b3c34a8e9b006607a42ba80e10b5e1af478e81ef25e23c8476786950b4e3ab430b8469128503862ba805307fe00cc070823c8aeb014c78f8f2107fe3b3c34a85a71d3600cc0f496231a1510ce7908ecf0d2a)))) (q (q (ReplayFast.packedGroup 6 0x1494af3904106c202e46d2832702790e361ff889d00e6272a09ec09b043604f44e380a7139504f609e83ff15060eac54243219586274c8248a8a862b0c541a58028862b00a40d5912085631c74677871484ef58dc575402985f600a2137c3190622271a131c64d044b147471d420b814e271a059c4ed016507d607c91232905072e07c9123206502f609194e4805302f40144147902651c435a40bd8e720d3c10d4029839600a40a381f5153a2b1c4eb8ac5058a082c52d80bd0fd209ba105cac7158a18e4ac48f5308fa153c5548abb12a20e9c7998ed304ea19320fac147039600a410581f5044a2a649e58a4c844b32140dd41f583ea272464289d284172a6c56189d5058a07d4ab68a5883eb031c0ce4147839600a40fa8a9d13ae2b145598c89028e296a0fac1cb005207d4105822515320b545498a4d02de562c43c4225841600a40e581f50e4209dc18a8263155d082e01481cb03ea061c10589c915322a4c2b8812708e62e1c0b7420b830e00a40e581f504163d4c2a782b115161e5c55b420b939a10e44e941f595362b0c4ea8ab1075228b40ce83550172236a0e5c02903962a6c4e48a9d03ea12041ce904f152219bc0538a8083eb2a6c54981f509062a446448a4d1082206444789ec83eb2a6c39091bb03ea15c20e5c029044a120482781cb13ae2aec1ce8aa90e8211b4798871d24aa33bc8f292651cf63cf4688820914d9072e2808225090215dc290904f1f32072c390838d035e0e74190820b23ad0e762408f990a02417c304815320e90e362808396844b072c2a48029044a275c559845b082a0e3452d80bf06a62a3c1ce848328622aa21cec8f501c6413c55d86db059a3d1476d82bf14da182c73389fa871b56240ce8f53090602e42a78aa923ce2aec54788150e8213b436d91fc844b072c2a48721044a22bc1c6839d2c5e3dcc1f3439d86b60c141e28aab014e2a121c6d4db1495029e2a480a68643293c52582490f0611b436d8f310e3a3d12182ca830f2e2a82112c029039632240eb41cb8052140456389d50396120482785770a424ec43398aa728d6112423684e11a6a3cc20e5cab108b6322452c835b017e46dca598f9f0fce0df41bd82bf061e29ac82f849f24ca2a9c55c946b0d9e13b4a1c41bf8a921d14214404f8eba32ca014c13100522a745638a8f063e072c56281bf035e013c52d41cb817a0c820dfc029153a2a3c18f8353158e04c4182812120920e745548417206a2aec16b8791209e24544898813090233ec6598ab3019a15aa027d057157645247cc839d155208945594029826214042af802915362a0409e866f209e415c2a781af02ee013c54c87950c72130c549847d1522056648a8d2c809f04c454d8a81027a19bc827855b090612045488915152613d40388c51077e0e32014c131009e06bc82b802922921082014c159158600a452c4159826206fc0ac404f87a60c640e58c85009d0f4e1a98131060a0c6409083592aca0dec39087eb07a62a9a210d5650e422ae45538ba11519105e098832d010e0ffc681430582ee14044d090cd0906417c30485230a9e0cb416b86030d7a1aec134863d060a0dacacd83490682215c38943ff826201bc44e43df89360294080841687bb33bca1986b287b33684b0f8e3e878b0efc420942d1032131c44791c6828f0d5c0a343a9814a0ea41c8427784ee295a1e1c4f500e211b48d14147858a051c85e43a9956213141c943a3956202946004393982602945614391960a029452c438d82421be487791e8864b48b48578460862b02fc8f742fb8ace02aa0e5cac303962a62179c5ed19890b563d28a98814f1b6c0539016805302945468ac7063e00a2158c0a50562322452d42b1a11e02f44454277814a10e452840bd88e602f2137c2c506ae0df2131c2c5014a2acc23980bd06b6391212fc5450db6405a127c55f220a311c1f68f3884971294127802484932bfc0528a5284532bec0528a4e843f0c54540421da33e2c0a10ccccd1c0608246f442138d0e3362105c0b923dd07d636c91ee825b05cc0964159814a23a44728a8b13a6056452b41dfaaca27120ebd4db138d06eea6d8a8a817b41b405e81ba839755ac56241bb814a05bc9dd8a8f0db62aea05ec63920da02f40dd41bf814a0dcc09881af0c7207d408f81d7063e06fc0e590531575072e31c81d7063e34e43f38813037e0b1408f80a50a9e194422981df27362acc0e5841509724faa0fac0a514b6292c0b7831f225e34e20efc639014a047c0eb831f058a06fc0e584f51551075e05281bf151d072e86e838101f21fa40de9104837f1c84162835b023e42fca2e850f211906f61d281bb8fca41b4822415986b605620b8d08f06b250220b7c6390b650566418850f137d051e23394b28277119caa0404f858a0e043f39095014a1be41ac896b21da1d845538f85156100a61ad811f014a23c447693bf204a0dec25d86f50dee143c28c851b02de05c43f387e90fd61ea47dd94e727561f9487c94b11562194c32a813b0172013c0148f870eee0ea455340dba1e221e206cca251446467c4ef40b38a865922053c8251b0902462ad86f9242a423a03bc0d501b6328202ac0d91a3900c60528a6d2a3a29aa000c02d0062015416e80911e4600c4000807705223ab4685827704e2357473c87cb0c9d0246018829f00ef) (ReplayFast.packedGroup 6 0x139426980a500da356c0ba406d8df20d4c80b824d0ec61b3c1a481dd0e320b7c187830880c74b5c05c80c702762eea016c36900c60d34016951f02f9018e01684f321b620f487c806d00c60d9401690db107a43e4b1f8b49064e04dc11b4063805a436c41e90f909e601b40748365005a436c41e90f900c658fc5a58327026e2e0a031c72105a605dc1b2802d21b620f487c883b20da20e484a856507ce090424984fb2c7e1be43ad8653083e0d2c1268763246e0ae4031812b2821090604d8115020236841f791d1026d03a601690db107a43e4279806d01d104de1a593c681d300b486d883d21f258fc0bb83650aca04dc4b7896d16960c9c1678b830696356c12695e507fe148c2968735246e21cc00d800d02563ddc74280c70f62078c15a824101d224ba09bc17706ca00b486d8839212a15942b387210df21d6c3298137018e4a848fd8f77297a0e6c97084d309b21484298841b2bca566c8e4848d07de3f4c1d783b128aa4b549738e8f0bf61b941cc4137a1b620e484a8721107a43e4b1f8121107641b43f284f30a8204dc04d831b17aa2d1c23283272ade0f5c18683a524110f5e07c84fb0a8a12d218dc4fb01c61c8437c875b0ca605dc1b28fa716f22d044ac834b1ab6093416592e50e6a104415a90d703c61bb418d4137a1b620e484a86f90eb620f487c963f024220ec7cf84f30aae04042ac8547172e0f5c09b86cf074a0c3c5e3806b061a43ac7d38b408a8b0e94af0453d84a648da1f3c3272ade498a186c137222201ac0378bcb21d62d1a016c3612bfa00b41a6951f13ee00b44a589f8805b0c341f3853d1482159c01682368a7b2914aae8839212a08dc1b08177069615121f3c30d0a7a0f9c4fb4545849a35ac91b871f1eee3e9c0638a2e861b14f42b38fc3013613ec4ce830d005a1514504402d89f60d840bb802c8a8b1c84169889f0a8a1b3c37686e52322082c75f888309e2433c4fe95050c1258c22a2c4fb176618044d8430d86c2290c2389505107641b48c886cf061a2812016c34b27a20934016832725ca0cfc91b8fd301ea00549a2453d86c2150450b8a150e421be42a28a130a1620e441d909520da1d6c329853c8a8b1c841b081772aba20e44fc9095069609347d3923712ca283229ec2d32bb21ad42fb860b13d627e229dcba702dd0bf670e8e0d05fa384229cd56902e914567e389b68a23149486343ef814a001a111c1f107dd042e110810a82ab088c0aa43038bfa0c0a286c0291e3d137e0148f20899300a478344c786564e42137c0a504dd12fe39b862e8493026c12440978df6025a13ec6fb04f912e626f890a88bb168422e44a58e52225224fc53d2395124622d924688f300a423c40bb858602ea243c49914e1059639b816488ff137431344618dfe4132222c6ff10d910e61958968886714f4319442d870a1d32212c1f72b6d10860148ece882f031c0718f6287ff1cdc89f43d7891e04042a3882907ae04da190c35b06410f9647180a513050f4e52d80a5160d0ea62348886873b21e48f0888287132c040528a5486431f9c43b8fbb212a143c28693ac862b305c0528ac685b72e444ea425d84ba2882158d19f1531089629d945e841714fc81e41bf83c608fa09ec4f9115900a680f82fb005204f418a4147a372202209ec2fb064204f401482b12376415c7d88453013614e41128147082e06fc10583292b5a1b3c6c2882110fe05bc21241bf949e440c5524147844a00a41589057013646ec2298321027a3e641c48147037e0b6c19495ad0d9e361440e8813108210e20dfc02906420ac411294671395051e3908f9920ae026c8dd84531382293c528878306521054ad686cf1b0a1fec0df881d0bd218c4169814687133e6424790790ab62a9c52c8ab109da0efc4209665102d08961c48029056208921c4c0290562415c04d83210a023e641c4811f073a108454f807123c62a121cec02906420ac482b809b1f3204c483c83a8871300a409e83210562415c04d84ef1f3241e452c8a4f14a21e0c038947d10023e7c3cf839c856300a415881ad05b70d2c4e242b1882e0ac42a4863920b60ac420b816f11061e64190813d149e01c427a91e914950ac6216841700520e240d683210a020f4c08f84210562413c24084388563140404d82b107fe01c423683a723c62a1446288c709020b6c1f243ff8a02234c4688a9f150612048f182db07fd108608f85490e42156c22d80bf097e145421084f5064a0efc37991f488430d2c53943e5810e343a1e9c029027a0d2c524432185f60c841e9802886431084390832107ca00a40d689d308e605bc31c8879128a273423e91c51e8110861908029084241e41f34421805206b41a689d486430bec01483e5064208961a591c504490c861f2802907121084a17960d086611f420b832108e64632219c0051a750c860148421285e153c04d834d02620f941904421882e00a42108433098610e61a58a7488670f94216c029084b0d2c53d4421805204c41b9834b000d105e014834d07cf0d2c11b43e5805245241c4905e87a70f441a59634827b0bec014813d062b0d2c53f413d85f600a418a95e7027a2f74243413d80520d2c09e439d89de156c2478a83150a0e9c1ce43a98ab6123c4ea946b154e2ac4277839d824201c437c84c8827b00a40d590570a0215fc1f283151f62)) (q (ReplayFast.packedGroup 6 0x157c1938fb10a02476c0d5817b00ce06f4240844303060d0a0ded4c7019206f412d434393d64f4c2c285910bb61bfcae14067a98e0ae415985e126ee019c0dec0152c2d060e0bd854f037a1f0c0c190d086133b4468680d71ac107ae12c8ce503d633c212cccfb1d1639620bdc17b04b10ba65628639158d096600d853c8433005417241b183620d840bb83270696093416592370036003405794d683630d2c1af82cb065206c41ca42018432080c1008cd484170d2c1268d6b2ba20cfa0ded45927c9060e3e195bb27ae12c40068ff52239047e279811f299a4b6a0b3c73f0d9e03e40de84b4826f11bc29d411b9bd60ba46f641018c3e1a0a031c0f910c900e639084f3041500d601c8063069a200c01a40fb802a3da201cc06301361cb41a680fb020e00d4194835f1fb204dc01c885b1ba6259c367810104b2046a080c011033d00d604d803501f7018c4a6809b09d603ec080832906be04dc2a08182823754bc38a924121e903ee07d832906be04dc0168ad8806b041c01a40638136018c1c1809b0a82018c08384eb23123f0c11b883d21f220e484a885b0d9e00b42b3904b06962cac1af95e5049a0b2c627833f25ca046c28483290df221740b3851b2b5e48dc3ad8d69002a0494329816127a6085c22281e6823706c44f4838f02360c9c56a406380c649ec04d854102020d0c0b483088687018c1af8101005a0ca45008ad8861313ac19481832a2228020c1d2f91705018e8258063005a2bdc04d84eb0a824be45f64063a096026c275854100c6060c97c8bea80c700b457a806320962be2031c02d0a82026c275918910721c840af8aef15b20d2c1af824d25ca313c16595e511fe240484a81010a120ca437c920b0ca64f4c15c8445018651dc031816707fe48dc3d8800d1d09018e2758541231220ec836902d00c50b4e1af81368307026c0b4847b09d615048c4883b0fca02a431c90a509d615048c4883b20da02a431c842f24022172099c3552bf9040604d84eb01f63d94080854120964be450b4101907a43e441d902d10723eec0b48101023e4764ad095e881f7159c01681b1013627740808ad9226e0c3c3b740639afe4f640c14035805a159c08a81b11b4100b60998063014a00b40448995132600d407d8bc52432302a016c02d0a12049c03185650ace02941698309228a1bf441f90b3075a02e432983bd088e0d0c06f8c128687029423d955d1072204c21d899d18010b4e03180a50612451416983090dfa1db40528063061245141a1899d18110d0e1b78177014a018c2b3883f017211ecaae8175049a47e441c8813005a1bf48598653228a049c2848565068610ec1de94c709cd0d0e052834286130da41844133805a049c2b2854102ee04cc2838399075e1cb41c2855326225234209850b08e202a441d87e508560e94258810d10210ebe1cc802d0266141c3ac8063014a00d406f898c87330da43ac8063014a00d44bc84eb0eb2018c0528035131a1c842508952826700b4858813284830cac9634133814a018c12085390a8215bc41c875900c600b40528035038a25ccaeb836b017252044d2953506a604cc4c2436980c6029429c431ba31610e493242c78dda3afa01ac02d0a12018c0528035182e2f147e18c0b01bf15044d94035861200b428480630a820294aeb90b1017200d460084650ade20e442288130f16037c031802d2162029460095d7017215ac5fb4035805a1174aeb8035136a142428583691361037e30480a901be01ac24f4035805a575c06280b921620dac342850900c6049c2b28541014a00d45e18c091316263c600810708ca216c47e86dd0daa194c32e865b10961f343ea8175048e0934166876318f650440f4860b105a0b1c7524035805a575c05c90b106d6142403181270a82029401a8bfb08ca142c054883910762114409902d0fca1e2c2b5919717e201ac3048490806b00b4aeb80b92162018c0528fc317760c6c7e184eb0e42082c3688bb3006a26c218dc31b1ec90da61d2883b096a41b4ae4434397763f0c600431ba37220e2184c063014a0d0c01690b12bae02e403185410ace02942448309130e2f046098bff08ca23f478e856f0cba0d4c41d824d20da3ac46bf94a7061b16b433e4309805a575c05c90b100c61504052955d08f620e441d9541212a41b45dd8c0112ea1be490581751afe529c32b824d0c6a1b4caee42d3980e2f047e18c12848311dca5541a3927a0a2a0cfc023073e201c08c417d9cc2383a036c6871db1018e79d802d805a13ccad28062805b00b4052806d01124514510899d144501b603195a700c6159c052802d0372229c512806d1446072c216966c80db2ecc01680a500c6159c7e18a1d09f6229c0dc854101f211c4a828839107642548369261202e0d5436782f9112e05cc25a84172612012c0548d3080c701b493c806280db00b42b381b9014a018c1b7883f11560abc03680b914ba138c3298a0b21b620f487c963f167e20e44098953034644245dd84892c0e1b045dc406d814a282c0908115177a0f7c5cb8d911b31018e1b5802d014a159c0dc8a0b21b620e45e28063178220f487c963f167e182c0bb86f9024220ec83690950fbe254c4aa8541033e134c272862d177a03ec5e18721025a0b443ad865300da148c8ca8fd30277335c70480e981ae34f2036c177033e) (q (ReplayFast.packedGroup 6 0x67c04580ba803f067c045801f017722a4052889a8047040c320401f833e007c01180f911d602ec9ce88c68177067c045839f093613ec46b84b51282047c367883b0c72508a011c0a501fe255200fc19f0116038c1cf80110046164c2c58019003e020405d88cf11d622fc191806f026a43e441e811f11ae509408988d30c220bca08fc3e5134613cc98640bb80320044045801f0102067c052892700de02ea00fc19f0116038c0088019003e01ac04185050c1e0b4c229847d07ca268c490401f833e007c05292f7017702ec1f289a3005a047c48240bb833e022c071839f0022008c46b9425022625c49ca8cc2803f067c04580e3073e0044011801f0032233c05d81b911ae50949d988d300e20c6490340bb8116038c1cf80110046007c00c80bb11ae509408993b31b36234a05dc19f119e23ac1f289a309e643ec5c6408b833e022a048c7331035022e2ce85a10b1602ec0ed8091014a23cc188808b13460f9489a94db11d623dc332947a8117076c04880bb014a23cc008801f0032038c01183110116336c1cf85990b1600a47cc817511d619246a9863906563b2ca3183b102b1024605d808b19b6038c2cc858b119e264404880291f3226243248b748123233c2ce85a10b160f94016890502d22cdc048899483b7255405288c68177022c83c839f100e0f940ed821b014a24144bd80bb2a16038a10dc08b20f2076c1f2873901c6233c45d894106ae4a1c47b86fd22ba089447541dba162038a045c0e32162022c0cfc067000d022e04581b481774a1c4ca408b99b600a407185990b16022c240847d03b6192432580bb049a0e7c4038cdb00221674011821b06560b940cf8263014a08dc0b4890484c705d475c88c6846f02944aa897b086e25c210dc01129ad02ee1cf858b01c6336c04584810b321924403864b08fa00a42b080110b3a125401183a10b26006413882c9010a1844172819f03be560c3838dbd12ba258c4ab88c70176248a0efc5091ffe4d220edccdb00520044011801f0032077c1d8815928c600442c582c903b5077e66d8029035606b61268006811700a407185990b16022c99891df0ce60aa414f864903570a1c0034175919e0b1447541598512001a06fc35710f5024637e873a806b553c6f94007800e02440ac4007800e02940ba80352a3e08dc27d80de82b302ac0034091800e02948258174800f056453c80071492024453f90f1034f20e42854091a9e60242003c09103be0244063815914f2230c46081ab02ea0d949548f77138a1be40d38839107a425487c963f083e47ec96b8327059e134c27180072a3e08dc905865304b21144aa38521245e4b9c372887283570244063815906e624a20d3c1590a1629e20acc1a702ea086c39c809104c606b40d589c50a9e413ca17848114e6193428e815884c70244280821b0e7215fc13141ab98ce05d20d3c091034e29240d581df82fe29fa0d5c21b0e42224c0ef41a78122069c53f835b035619cc240960d209e29cc258846d074e0f7479841ab834e29fc1b98a7b058a29ec10d87390c9a14747728f2d05ba0a5414e828f053607a47508f4f1d6a59cc6c541a784361ce4048857d0c9a147426f4091869a29fc0488a49035605d40d38a750a02224c37e8324869b02445248a75017e069c495821a864b27140d783252c6902460d3821b035605d404881a9138a5014ab58a7e812329d40d39635077e06ac0ba876720ae29fc258848f09da086c4498091138906ae0d3834d035658d41e8966b035600a49e6434d949229d405f81a70436412c4958a7e834f29d453c853902ea069c524843d2a02194c1b18e40834f14e40ba8365034e57f453f41a794ea29e42328539069a29ec0ba86f90cb214540d3850b000e20e484a920b2a3e08da28ac6591e764b5c4e280b90a290d3653c81751e7649ec4e28a7f09e60b8441d883d20da43e4b1f841f064e498c93b86cf069a529c11b453994ea29e446188c106e614e4524853b14fe142c41c8845212a1fc41ac908f20a244f411b836b14f6107c8ab81b91c4114f639088888a7729d453c853914920dcc232883f01721444797867114f60b1453783808a730d5ca80451588ca13cca9a915e8a231f9c3f78813219e4d52258c09b02ea029453b4413857a104c21544a187da0ff4273405d88de116402e8aac893f00b44654491930a0294473444792a602944624445924a029445e4251838e094221dcc791936082462a4439959a0294523442fa6263b9c7a586991e8501b60368ed51dba1a2476f406d80da1a4c3468ee280db01b476b442b9b561a4434b8f4688271a3c34c8f3e87df32cc6a082091add0f9e17a8e3e87af1c8448843b185260a441cd43af974e529a1ccc6ff2b510e56547802d17cd0e3e76d80d11b110e168c192ea870713f43e192fb27ae58a21b4c47108e611b4610436180e235ca027cd81009e034406b8d2286bf3a5c67882051c9d0d462c885fd0dfe55e21a5c5fd29a50d0e2ae871a85a70e841cf8406859701e43ab425984b2138c1e6886a84b33e3c22885330349019e03382d283db07b4672420b9cfe3c3c1028d1483d718fc7b790f529fd06f601680aa8363007400780af27ed019e1af806703621cb410541b186be019c1a585111f11060e024851482f707ac12c8e8b06a1019e1a5835f049a0cfc97282cb0362) (ReplayFast.packedGroup 6 0xef4ab184a510320c4c95e86ff0bf64912257c0bf0f5a205ca7a818e83d7153c27b802922461bac40386e709ba038c3a780490e5640240f584ae8023004400344dd8052339c3778ce289832adc0528c06896302ac54c44a7a2ca295a24fcc15014a2b120f7c19f03dd12761ac92cc892b07bc1c980bb15320d5c188837b0fde433c2389504870b0f9438c420da6ee0832008c01107090946008825083d700440f5425980220962120c011048104b6008812c8497004412540ad802202b208bc011022d11fe008917e85ff004417f41a58022069223cc011214d1176008847881db00440764447802226d221ec01110210d060088340886f00449d3441f80224b1a1f3c01124e90f9600890f487bb004423f43cb802226f21d8c01122d90e8600887f2873f0044909439b80221cba1c5c01121550de60088dc684af004412b4377802254921b3c0110f610d960088fda86c7004433a43618022350a1afc01123050d4e0088f96869b0044380433380223ea2192c01110d50c4e0088f6e851300442d1402580220092126c1692629082e105824d040e0824681424da28239c2106d3750d69062e189936e80cf0e2c28b8067014a197a02fc3d10c21001602f84fb002209342e0805f001e1b94002861f0732168a002c005033e0d4c13d820d0052067c02f824d0dca1704002835304f64fb40c5952d0a3e0a2419281b524510c96249812702c200a413d83271d3a09d47fa800d064a52b44f54327891a0da4434432592660fcc434860f06d10a2674e8029051206e40e48ff486473ddc7fa42f38022139c17f81971f390a260d992288317067c014800506a609ec74e8339049a017c24984a703164fd2126c005033e0d4c13d8de48237093445a811a849b36546cb82e71b1d08361978e9c80bf00140cf835304f6379474e85c129f1001610681150a12083402f80050685083602f84fb041a137438d420d841a13ec02f819f06a609ec134827504fe00a4b2786fb1fd23a0c143862902ea1e547878e7102ee080c126420d802213ec02f819f06a609ec134827504fe003c0148715012e001438d84ad09ba43d47f48289050e05dc106824c85c33c3c7388eab1aaa21c416ec08f1c3d08360ff820d1cfd0b4e0da81291c2d0b3e188831314bd017e9ef805e850f396476282e71d7909360948e711d563554785808f048a3fdc92e4129836a05f2034c029148e297c5368a6b210a299a02fc0111fd216e40cf835304f609a413a800f27da3ea414383490a4a14ac0bb8e8329961c143858069021e017c7ed83cb0c2101a60cf80290366093202fc0110a5614bc0878fdb0252017c03442c98dfa1cc2143cfe9033e0d4c13d8333050d0a7614e8c7319160bbc640429d853a31c463b429d85ce0bd464142898e920d9ca6542879d06532c38584ab0f2a323c63c82e7190d0a0e73d82f51e89098e70b83e71be509360cf835304f631b470b8df30f2a0b9c19c8e0e844b142438c41f99aea359424e8d2e83db3adc6d9849d1d5d07260b9832f2365071e1af891903f207b20c5c5610912041c64c418980223a1c8b6417589561552083c47308b611c461640e3805242e2046d1b3082d014e01d925080430044afb800f801e005e0cf8017131a0234010853f1206407c4ff89928043067c007849f011900763228006802f003c0cf8953011a232c0168903024606244bc8107002e264c8d383550315005e46584eb005a4cbc481400f802e0234007853f01c605d405283111172048c33d94db01be13c447a86cf2032234200bc1c9038e228c00780e3014a536c47a400f849a038c112808d026202940e18021001e00740e480170312014c9d981031b8636b4177885a844b029411288b900220294010800f1132049c1bb42258312023407180a511b213ac33d418981c6070c0e486eb2246062411241b1a52a001a0bac19f088e05d4046853f014a239c0d88899063e44d20d8c0a5038e07240d888b91146575c85888f50172235423d953882eb05d4126c0a511dd08960e181c9043737cc70782ef1c7d05d60ba80a511ce038c052808d117206c6188851282eb071c0e4817726b9023680f808c82271abc0ac408d833e05d4112821b03620234089819f088e0af4126819f088e00a40e181c91dea48ec37592de849b029445c88ef0e420c441bc9090846f0b240034113833e111c01481c30042003c0e481130352044477a4113a0ae00a40e18021001e072408c81131b7908960cf82248437067c10d82259326029447a421b833e0d640ba41db923a2422046c19f011a00a405ac135001e007405a41b1833e02320bac0ab119502d60d880b4826b4fdc003411f8506001a089c59f0b1a41e437840e3833e111a05dc19f178202945454091977e0294544408b80221d3c00285510a02175a041c7bb0b05007e2a8942e803355a40034011812200440cf83e48023022c0088019003e047c04180bb033e038c1cf8481209e044c4b8939506c1044e05288d308da4cda048c01f08ba007c08f819f0122159c04581b70f650246048819f0ace022c0088019003e047c04180bb022611740db9403120d02460cf8091003e047c4cd80bb0ace022c0088019010604d4a014091803e0244071413588ba06da08fc0e3073e1df2089c4f306b6461c59788910ebe194c998839b08a602e426082e08177))))) (q (q (q (ReplayFast.packedGroup 6 0x18c0cf83b1268e0b940f1832d1a25061e8bd8281061605dc1b5856504d209d400795d7024e141c060841d06ce16449a3900b02cb14b4a638348804300a42aa819f06d609d403193df27da0014a65802121ce049c85884890212052c07392570c3e14e2010c17706d61594014913b13e6134c26c84e505ca0594010417f88e2061c0bf80bd014a00a4239845b03de2ab48bd8a54830f05fc052802908e211b4551417f833e00a40bf818f05020c2c238800f00522a5c0c380aa831f11c423981ee830f0d34a7040bfa8f602fa0c0c47b08ee2c2a0bfc1810ce605fc2298029030e07bc235834f015619cc014933d1f722a8a0c3c1810ce605fc2378188830305fc0c081870ca618c4014819f08e202ac5608a97157e16cc3908879212a0d643af4187803a06220c0c46f005202ac22c8aac82d711ec233816a82ff1a043388029020d05ae0148b13017a2ff20b3c03500c5037e5cc8062817b018c188835708be037c05e40ed821a009206fc73300c60c440918357014a003c01490250a1e0d3c0768abf0fb2037c36786db156a13ec28b84b1203503b61ab80630622048c1a7837b0fde433c3f387df204a143c2b78167001e018c33d84e906ae048c18884bb060e0b7c0768373014a00a424a8373005253cc02e416786ae048c031831106f61f9c3ef867b09760c1c16f84e90fde433c812850f0ade42641a780a506e6003c0148ab901be1b3c1bc846f092904de05289d6817b02f40528029158102f637c80bd00c5024615b83310575020e37c8a0680c7018c014809100c600a4544904b0155018e041819f02ce2f1409b802d093e018c6b38bbc82cf04dc016849f02d215040cf80830dfa05ac0b38bbc81db03b41bc416b826e00b424f81692a2249e405d802d093e1bf4041819f234e2f0c7b2883b205a41b447d94f11776118c596406380c61bf409b802d093e05a42a0819f0106059e1fd8bc324f202ec0b38181205a20eca8294f108c62eea0b3c19f07f6020c5e184fb017611bc259906d08de18e40b34063826e00b424f819f01062f140b5817f00c6448a0bfc083033e2ef45e2813709d600b4997849e82d7020c0cf8bc5026e00b40b5849e826f020c0cf8a80825719c41cd408989f63f22041c0a50052020c0958a8d011202ec0bf8137072905fe05280830dfa05fc542836f0ed6194c0c395d7017210ca0c3c373025602945468089017614fc10f913481130294041812b151a14fc0148089072a1c840c38a8309e20ea20c3c083014a061c8bd8a84830f02940958a8d0052020c0449223072904ae0418187001e15342a991230dd6201c024812b024e04341e5412b8106061c2a684fb06e600a4886812b2531020e0528083069e2a32041c375017602940418a8f093e0c841ad837d057a14fc390839d0e8618c40c78653250a5134a8284f108a653a4541418f814a020c547849f0e420c841ad837d27561d7c41c8891289a541481784bd01aa063a1bac0a501062a3c24f832106b60df41a78a8d0a7e1c841ce874321aa1a2c9d54083893e029437e8557061e451c546853f24f25384a7880bb0ca62a142319505086a20e441d881320da0e2c54384eb0c72020c894874306ea146c84d438ba4f202ec32986fd001e13ec1c587190bd21a6a2abc0a50aae2a348d3835507f642645434557814a1bf424f927929e202ec5428463292654122a6c49f005a00a42a684eb033e0d3c5408a8d280a4b8c1ca454d805a2a1a258c32f06f1127e0cf8aeb014a292a215c1b31bdd104e9298d210196352a10fc26f043e2722036c06d08261a5421543ad87ca0eb2248c60b0d6d0b6e16d8ac68627354469782f11ae9097627d8794843b0874521904b04b908763ac818883771bec37f835f06261d520c4c19f017f02fc54c80ab017e2a640c48c13093e00b410e4189817e2f0454c849f031200b4581816922960d743d5902d132e45846034189896202fe05f849f014a02eca6d8ac30a1620e4878801914ad02fe052849f03de02fc0c48ac3014a06ea0c4c49103d5001e0c4800684a3094400341838306001a2a2d2b7000d068e0d180068a7719dc003424b8496001a056c0ad000d12fe25f80068a7327ac003445d88ba001a297c763000d1476a2280068a331e2400345158af6001a1a0c341000d13de6ad800689e726a400344dfa0e2001a26ed0f7000d0ec61d88006898345bc003437786ee001a257d3d3000d129ea0a8006894b3e2c00343138626001a214c63f000d09ee13d800684e309c400341cf839e001a13ac275000d09b6136800684ff09fc003427984f2001a1a7c34f000d099e133800684e709cc003426b84d6001a134c269000d0996132800684c30984003425584aa001a185c63d000d0b5e16b8006859b0b34003428b8516001a142c285000d0ac6323800683a3074400342818c86001a129c281000d07761298006817f067c0f781dd072612c4260849f09220ac405f80ba85630294253825d098200a405d81150206374a0eec19f03de127c0ee82b1014a295cab58c8904b90ac60cf84b083bb067c260849f0562127c3cb80ba817f477c2298551014a00a405f8aa5074e150c39687510ea61b3c3188d85103a208c7dd880d2296146421440bfa3be114c2a8835b014a11f45578415017e001c25787e102460c4424e948f061650b416f87af03ba) (ReplayFast.packedGroup 6 0x503c90f402b84fe03a466b4021802600a40cf81b5005600bc0cf827504f605fc009808900423b0c0314021833e004c0bf826904f609fc0148c6f013a053c2158dfb1a6e211c01087cc813b05fc13f82752385022603180291caa3aec1738ec118de3802017c17f04f609d4031802f013a3952017c27b02fe018c6d4819f002609fc01480891a7e00bc6f7408982fe018c044817f1bb9027675d82ed1b6d00be06b81b702a63442015c17f04f600ba002c17f04f6018c04e800500560534386929a829b00141a7809d02fe09ec13f8275005e35b476d8f3d1cf6170410188710b564cf43de8f43106a1f5a017d29b00c500ae1a78052800b0d3c031800500560274009870d029900ae13d8275005200ac01784c7091902fe0a5821a805f055c00982750052067c0d9819f27c602fa015c15700560d3c04e8013005205342e086490c463752015c34f005609d40ab93ed04d251dc15a819f0052027413d80631c9200d2015c34f00c6067c015832d000900ae1a7827b00c600140a58df300c60d3c002814f0296067c0148157017e123413d827f04ea00ac1008186805700ac0178ca7195e1a3c658418780c60d3c002814f0296141c01481871eae16942d585b524864a447194187869e09a43da87c9030e192430982471bf9061e28380290b86490a0abc34f267a170404e8013029b09ec0318029033e3a0c0138c6f0436018a013c1db1cc6009c77e413d841e395a04ec01304d209d40318029033e0d3c19c832f06764f7c002809d0366052ca6382e5002a04f204ec34f04f609d404e413da7da1424195853903ce187c99e82b30b86170425a8db50ac64ff204ed3df1fd2018c002813d0e1a027209ec06301cf3c446f9409d865e170499e82c927c6062203ec02900c610ac6fd8e011a6e367442382f90f9a38ac010c7b90e1a21c471440138052067c1a78013004201f49ef836b21ce0bca03ec09d0d561a940108013069e003c014819f06d64b5c87390e92ce214bc4f9812d018248c42429521277a24b403e409d802605fc7164021801e067c0bf8013013a039c14080c704d209d40148341004214142428e2c8043003c031836b02ee439c1a480210e6a0ccc49b832c81cf031c01492dc813b004c96b40218e361aac305818b1e19004e1a7826904ea067c009802127da02740bb800f00c600141b583492bae47ec1598333065a170436f409d8042004c1a7817f04f6018c014819f018e122402981b9029639ec6ee808985da3be2029c00500c5008601081990042064c0cb80c700a6004c2b2817f04d209ec13a800f00c600a40cf81b90692148c2968735030e04f4242814d1b510086029834f004200b40bf826904ea067c1b5829d23f5014e1b58281002609a413a819f0aca003c0148177069214b439a8333268e17942f1843080270bf41a7856502fe09a413a8029033e0dac00993df1fd20b9400d89f32162054c24483210aaa0c1c07380890c3e02fa009c27504d20d3c17e833b02ee0daca638565001e00a41a680130a6e15540298245024e575c0ab80c505e9004e1b5834d0616003c20e80130016006c04e8ff507960acc36f824a869b19cca0e42fda98e0d3c010802d0aca05fc1348275001e018c014819f06d605dc19d800506160a7494c91fb21620314060841d0a6e155427e805305eb0bf409e429d80c600140938197043e0ae43528f0c83df39ec7a282f91bb9009e17c8dc280430d3c0138127004207bca19856504f609fc0078029033e0dac2aa8177112e439c85880c1053a0c841e5804d00f60bd2190c1770aca12648d98fcf06764a7214ec0290aaa09a413d8275001e018c0a5814d000a0c2c140841d06ce1644a658fe9053a04f217ac0210052009c0cf827504f605fc0f7836b2162121444b80c50172439c031806b021203ec956808505ea36a4a908e4685eb2d745b283ab16c5009e0f7802105ea09a41b58177004e532c2e094f90e6a0d2217ac029033e24a20f7c493004215941348275001e018c1b5817705ea575c09390b1088e13f406282fd027a00140f78307a7da13f4006848720121c1c25a42fd8b221cd41e7900106910bd60bb836b004215940bf826904ea003c014819f227627cc26981ef050209149738ff506921b141998ebf268e0ae40f180c7032e0cb424282fc848b00a41b58177033e27cc134852306923fd444b8027833e00a41b589f3227605fc134827b04fe003c03180c7032e105c24280271c5637ec69b8def0b6a023c12282f50f9a38443dc832d03d23d5a0f7d3df0f2a0b94a3440218aca05fc13482750052067c1b58177004213e402981ef27be1e54291834901120bce4f982e4811300a4031800506d6439caeb90b10912042406280e70c3e0ad4ac293131e85014e27c849302ee0dac2b2826904ea003c02995d7024e111c0c38523069204f41718088827b0a043b283b08113003c1e58ff50279014e140830b09f2124c0cf817706d61594134827f04ea003c014913b13e6138c27283210112148c1a48ff500a604f4179812c80a713e40888053095200ec355840c811313e40bb836b0aca003c1b385f90cda179c15c81e3082e0cb47e9808928a900860cf817706d6159400780290aaa00841858281030e27cc08a832106ce1644a658306864345ec1b5819f083a027444b4307850209a413d8275001e)) (q (ReplayFast.packedGroup 6 0x18c59c8a8f03b71ccc27b41d7814a018caeb836b2162322405c8a851512541c54795b905523e020cbc1f70945062e0078384829b16540a64181861612fa0a3c0290a3102b615880ac816b50cc92a926d0515021e22d83a70302035c06881471f2101f60db80a500fa273c44c89cb0316075c4ea407d836e0dcc03e80b500d2021c1668cfa816b0dcc1688e0906b206bc1b58ed080fb076c01482bd016a0afc0db80a506e62984182807d032e00741f341db86b21e720dbc8b1090646040528029284e2ac422d8f1c831713b41d3850108da00a42af855122aa500483c819709021b3c37186e91b0a062c411858f0dfe3a1c40281b728fa0f8c4e683bd02a63134ac141b780e606dc4e6824114c506de411880d103a204c1d385432856032c2b541978a0200a4071874f22361ca41d0418b8742061e1af875283030eac06680b282b702e40ad41758a463bba0adc4810ce60462034c069014a0e320a6c5910b0a0b4449b407d954e02945fb4069870e1e8202accb51c0235e40688cd2809b0134688807d00d232da026c0550099046e1ea8f188233113c22684cf251d02060168a5e80ef0d941a340578996015a034d25300ed009603480a516ae2b348cf8b588043020401280210656062c07fcff51d1e5702010c6cf001e067c01081870dd6053404f40218d9e018c014819f023600841c48a1f0f1a30143758c0f2aee0d54afe80aa804303fc012821d004202040028e351c761a5411b8e0881ff046c0cf80810d9e018c07f811902b6368208dc19f149a009454c8029152e272401080810d9e001400780631c6a38ec83486950d0e19bc7048e3d0dca1bac376829f00720d8c36c8d7a8233018c45280ff21b651fc1c840398052272454b8a9d00722a6a04fc029014a02f41c489c107a600e452c402585ae001401086b5013e17240cf802501021b3c007806307ce49e475f86e5022a368481980a5017a060409e409f85ae008404080050d6a027c00d81ad023208fc157930682334b0414240f1866609441a4409f80420014012800f013e045437286ed06ed027e0318ff5010200d2012c08100c60cac0128125213a03cc0be802506560204092909d021a03c4b028fa30036142416582d70042001413c85c9042e027c0648119251a0d44361848718ae31840668c5a8233003c3a589fb07ba1ad204fc005001e027c20f86670d69027e2b08261024a12642848005251a1b0c27386730d6e110415b40258102142419582cb0042003c08c811b02ea073c0128365013d05d6284832b05960b5c002800f02e9046e16b832b04f2090c03d92c12b3e027a08cc32b01020b5c010811904f2090c03d8ff5023505d6121828500f60774012411981020b5c0108005005206b429d84a7039e49ac007832b036e046437284851d7e124208dc5090596003c0128365013e0b5c0028063005209e408d84c7090a046424886e5058d027e0cb81dd00521584339841b018612949d1809f066a138c26a809902ea42720cbc00f06c236ec935418b80420204002819704da17240e7818b0a120b2cb1381db116e51ec0c441db8a12003c1a7836526920d0c25583dc8317076c031818b1b41076e0078115293e1bac255814d03120c0c45b8c6d06a506de7d1807f024a3f8c9d74197810205f403140218c16183c040802082fb05f470b40218052067c010848d1c59062e22a8e16830f018c01480a5017a29540c0c9c120d209220bfc17f0d221a5c7a7417f9e82055e3458f42829b1bf430c413d80c600a455f94db158104a603194db13ad03d6a6d8a6c81d31c54201871281bb07a40f9884d029e0cb206ac1ff19f1034e74e8062819f2a7454d8a9707ae2a4a03ec0d5019e329a02ac0d30825013669080dd00a9009e0138062807739fc6ef82f91e9900ae72c8db905f23ba2010c029295202f40c083888027395c09e82091ca1001e64f868f193500160bf827b001e018c0028281004200ac75f86a50d8e07bc002802b0d4a001c009817f033e38b40148c6e8057001c0108005002605fc13a8029033e03a42c8804d065e14bc29c8c6f044200ac01d8e00805709d4010800701d21644026832f0a7200142978221033e00a40098c6f0055013601080e9000a09a413a807d0d560cbc04b82b504f6008407486c7000a01f435586c90e261414a19827f000e067c284832d044201340f0801d04d209d415c86cb001e00a41718555099a009203ec02101d21644003801302fe09a413d827f04ea00a40cf832f0a720cac0d9807c81d3001c01080050502004c1348275001e067c1d8832f268e0ae40f281e3298e0cb41728509003603d480585610191001e010800502fe09ec03180e90d56001c1418f0c800f0a0400e800f29f21b1c27d800681d300840028281003a003c1a0871b0e2a13eca7c409d93c636e2010c02100260206014802f833e06d2010c02104f6059a010c005004209ec13a8063005e00ec040814f050d020600982750052067c8c2403b8d5609a413d827f04ea3b8472c8d4f1d4e33ec16e88a0805f001401086ab0d4a004c13482750052067c0da802b26e600bc15b803b044209a413d827f00c600a40cf809c807700ec04081e7029e26b2017c005033e0084352826904ea00a400981b500564dcc355827b04fe018c017814f013b04a4170408986660d22017c03b20ca) (q (ReplayFast.packedGroup 6 0x4874a9e804f06120034a9082e50b22165c37d8717017a18240868565024e076c1458fd50d7102f60c480bd024e037a05ec029036a02f49c582c31c110316075832f2bfa09b402987c30a1200a4074961909ca1bfc8318015001a12d40f381d90b0e031406f81b51c120f6410340dfa3f612bc0638682818b014c3e1850901d603a483184b509ca0d3c19795fd04da213c00280630d7a114c08681bd23f6031405c9301027a091c12f851101bd043601481b526ad03ae1368053109e00140758e890e2a03a40a5814f0dfe04343f640eb84c2014c3e1884f000a018c10b8313027e05fc73b84270f9a37640758ef682ff0874031413f800a3d442138f36821b51dc02840bd817a0d641e940f1953a0d7452640798a4a49fa029c50900c60cac02980790e2a349c0b082311bc901e6029832b00f203c4086807f000a0084a028189027e034c3638337065e454c6df8284827f00a490e848d06d23d0479e86951db504360299257024e0082078c19f00a600a4078925b00a601e4195807f1b82018c014832681e30cacacb962680f3067c02989fb0df60c6c305926b04d20cac0078029036a0b5c1cf80050d6a01e41f285c9047a0abcaeb4079805206042424053846e0d3c02986fb1fd201e40a480f121ce0082078c32b00c61c541188e8280f3014c37d8fe904d20cac031802909a201e438a8607033e3a0c13c81b5001e05dc078807b8332013a03cc32b00a61bec2728269001e1c141218047251a17240868021066610f2029c2690656142401489fb23161c5c9a48607069e481402982cb00f201ec09f80210aca43042738189009e3f54145817f06d23b6a03dc0790656142438b924d004101e6165832b13f60d3c02985090e2e003c0a4807b00f2083c1b28285066246a401042cb80820cac9a48607001e09a419985090e2e0b2c14488570dca4ae41b2802104ce369a165c32b2692181c0078269069e0ccc2848717240a245c25580210aca02647aa42c994d600b45b642c7a37e1f1a044c36501110afe62f8c6918ba088c62b417382e63a540f88e6c81ef06b41b595d702ee03dc1a484170a46145212fca6b14ca14f453640c5953a0b3409381770aca2a6c2848029152e14fc002800f00c60dacaeb90b1035a03140b280b91526119447e856f0ca620e441d84af0d6e204c836941104be529c33786cf088e15ac7e2925707f22a4214ecd0119e63372124d033014a02f44e081030491043e4e4802d143d03b608780ec82fb06cc0be429b8b7a3f82145c065080211041e74283a0c649ba13fc02914ce020484c8a64817702a405d4087814a0afc5358a6114ca298c2a4808684f7303c26b8a9b181e00b4af8839084ef3acc68a8f4b1d3e1f2c73f40ef833e009206ec2152b7501467048e3b1c6a37dc0288cd6804b1c34383870f0d9e407c07780dd046e0cb40a781410296439c0129491087631ac8b940dd81de001406e851c81df00a42e493ff008e0084195836b13e6044206ed01f0e1a1c1c38786cf1b0e09e4077832b029e05040a590e7004a0374624917281df00a47f6832d01de4a64010427596a6029453342698a120cac1a541738d0e05ca018c0310101094624194b884970a3c14881a483fb07f46f34247814a2ac4a6d8ab2842333241088df0848b06d4040c08116a5090673f8e4f03fa3392113cb59075e2d5a10ecefb05e2378210bcea91b660bc475b41fb844e07ea107d21d1c15065e315861f023d051e355814680a301440cb4207840e0afc1618c06840f2d441628b668403518433741fb84561c6a0f9c1331415076e38893990659075e10883e0820f114c0838faf06d105ce0b98e6b03e23a4a0b9c1fb040e392c3438e4c8227041c63240fd8226094a05ac1331501026e04d8bbc8153067c05440b38d621aac14540a982662a040548bbf005a06d40318e1a815304cc54080a901661204339904f2c1a2ef45dc80fd08da256a059c13315022eec05a80b302ee09da05ac13308b62a0403190cd0906153c5de963715d6562408a83df1b9d02ce0998bbb1502018c5dc80b302e62bac7a981a91dfe06742a7829b177a02d407e8e1882e70efc091890c816704cc5dc8bbb150202a4505807101660f045de414d829a0cca099d01f00fb01f40b98133017602945478a4b250a0d6c7ac4173814a2a3c0b98a8d0266321405d4173814a04cc05d8a8f00fa292c0b984c5150905ce0528a890e5a04cc052807d14961544547800f03d650bc0718a8715061b3c7378d848267029454781331512289c05281b7150611b403e8a4b06b6018c54683c5150a120478e4133814a2a3c03e80a514960d6c0078063026620e47b28a8703ae05cc05c81db16ee2a320edd44d173a12f48ee41d79eca2a1c3298673150a075c1eb8a8c83af003c0318b7682e7029403e813310723d945438a4b001e15a4546944d09e22a0c8989503150904ce052807d21e2292a03ec0a503ae2a3c09980bb059a018c0bb836b09ee00640d6871f151a0d34208923721022a1400681731122433ca9b8a89036e06a49fd807c83af04cc93c80ba826702940998a8903ae271c0ed8b91151d076e03181da83cb1be44af413388e602940f28a8503ae0b1405289c703e611f4541896b2c9a04cc54741f386e6029410f89c71db63c34196823504664f1468880711505079605281d7138e) (ReplayFast.packedGroup 6 0x16010819f004a0dc40024021833e407c0104027845a028a00ac0151e963d243458ee0804b57f40024015aa8a3b9434386951dcd001600a8029037200ac010800f004a10b40028029004e029424d801504de04f470b82db065a4a641b5812d0a7e04a40f48237023a073c7ad851d1be600dc9848e26805700840148928804f005401481b900420094007842d005606b4b388026805706f40104027800a018c01488cd153a2a6c0678a93007238ec6fe865d061900960108015005206f4013802b00a20c3c02e8065004a2aea032c1bd005213bc03283011581019627780291eca20f487c8785027101764e889cf0e4a275a028c015022a009c01081bd043e3732015c021037a00540318029021e19bc9458a96804f018c00a9033004206f4014802713a2273c4eb821f0e49009e0de80630052040ca41802597222ad2010c01500c600a40d98021022a09246d0402180ba008401480150366018c03280271be600946d082f9013e00e2013c0050f86213c9ab4021805200540d98063004e00ac6d08005004209b40e78e3f1f8a0bdc8cc80511c2d009e01480150366018c013802101cd009e0148015036613ec03180271c4e00140108e3b0436109c7f78d3c80bb13ec24d8029002a06cc031805d01f201ec0f480ab005637cc0138e27000a00dc71d8469084e447a015c029002a06cc4d780f31c1e00843cd80631c7e00ac1758e170082014610a822d00a101ee02e8015004a3a24add803a804b00a400a81b300ca018c03d8e8f004a05f203dc029002a06cc031832d04c5019627d801500c61bac2a9880725d21f0c10d405d805200540d980632556005489180a501b1014e2b3901f015501060238de280770cb438a4031805215440c3402b8456584a013c4ad09524ba410d4015804e00ac0188029002a1c3401780fe802b067c013802b065e57f47fa8125001a531c747803100a6142401481b501fe057438380fb1ab200540c48c6d02d601747164015800a009c0158ff5002a014c01d82cd041900ee3428005004e014c0158ff5001a4f5c00d8337007609cc032403b805200c40da802700a600ac7fa800d27ae0afc013802b006200a40da80ff0e0e3fd409294c70a12014c747815d01f60014250810c8063009c01580530a121594093803b069e3a3c7fa94c7066e0cbc1918f3b280a005400d800d0392504400280410e1a054c01882cd00cb02bc142403180520624032817b048a0b1401840658312001401482bd04e600c41f7829f1272084c13b4041869e009c0158f3b065e0014093850900a61594a638ff5002a5044747800d280a0c8c01d8029242e11841f98065122e01ec02080de80f7006c960853a80cb049c02980270aca00aca638ff5001a00a42848e8f1e760cbc90b83f3069e001400a941100360c8c19b803b0d8e003c37692c1050a0ddc020c029280a0af4018800500c60624020829f059e05cc787403ba7ae00347fa402b804e00ec029800504c2115cadd81d50f86213c01583290a120d3c0328089021a049c03d815c81130d240bb810c80cb148c3628cea808350140de403b869e00ac01d815302960194013870d0652014c01481b5280a0014014851d2bae0af414b803100c60904674804105da07c46ef403b8076059a032c02700560d3c077816700560ca401481b5029609cc01386cf00a6018c1a7940500ca062404e87dd05860b1423d822680cb00ac1948029036a50141a7935302a605141338273000a009c3868707061e014c284800f00c61ad403284e71fba213413a81bd01ee097a032c177092605941aa82ad109a06f413f405da24e0732020cce905da36c41048cbe80770d3c01380ef0057067c1a7803b059a009c02980290a1200ac90b95bb00ba3a1c0078063000a06b414280411276079c0328185024a058c0da836b011217fc4268275037a097a032c005004e014cadd81ad059a0a1400786e50dda03b475f80930121017601d800f025500ee0cf802b004e014c28480630052485cadd803b0dfa4304169403b869e009c02980290a1200ac90b95bb00c60b4c926803b057a575c14b81c7006100ee0318029031240e414382c5048900ae0cf802700a6115c031802901a6052487382d2804f067c013802b017a018c05f8e82804f00ac05e8026805702f41a780530a120cbcafe802b01d2586437f801503ce01948318063005203ec14181b5037a00ec12280f5059100ee031805d00750196029802b01d21bfc2849619002a079c38a906309ca4c9c1a7832f2bfa0cdc05e800500c600a401d80c5201e47ec084840d26120a1415e803100bb090468c82f90412331a015c32f2bfa531c00280530a12003c015818900ba3fa42c485910b2e1bec3088717029605046ac8769116631b4200405d865e57f401581890052531c05e850900c637943848065018a159409384011ab201740f74065817a0cbc0318de50e12531c0298509018a159409391fb03b6176403280c7079d00ae1668609066e02f40028285269e0cdc3048509065e531c0158fc521a23fa428f86fb04fa05540a084e7056a3f5415940c580c600a40da80e680570d3c19b80bd000a0a140b686090a12446c1978053005624ec0f3402b800a0a140318029005639740bd82b50d4e19cc0f78087169d02f6075832f2bfa531c13680530f86213c0028509018a)))) (q (q (ReplayFast.packedGroup 6 0x10e4878869f10723d940348a648103067c167407ba03e067c5ac8a5f003e0204566816904ea11149c5919f0d3e427c5ab8b5100d315a423782d8803f007c034875905f501a60cf801f014a407c5ac401f833e01a452f8445203e29b403d82d903d629940438a61003e298c2628019148d021e1e883a702b204aa03dc19f00d211148c0856914c2056453283a7025501a60cf807b14d6407c536872114be423c091888f112220648178069036e29847c991ef02b6298a034d01f00d101ee0cf901f14da29ac52f908f111a223c87c881900d2067c5238a6d14be159c0db8a6100f6270c793819d1f3202e42b58a6280f704849ee4069833e29ac5368a5f190a0b62018c19f017d00266df8221056d000e00185ff001e17dc16680090062147409e8625051202cc30480a901be00a40878423025633bc0c186e500c701a407f40318006021c00482cd0062018c044810f03fe01ea031c19f014a18249a780a101522d340318501012e24c45a84097a09e153c67186ab0f0e05fa031c19f0a96029413a808108d213c412684388063067c00185f70c12021c00482cd24f2003c031809714c229b404e8275266a20e40189095211e29aa04ed27914da182453085f70bfe02a4007845d14d611b40538029028e299204bc0630012000c16680a9063a01ee015807b013e03140aa80d880c7067c00186091522021c52f80730006021c3048e5d012100c6166801d036209540b94003833e00c40438009059a1a1404b8089004a043c101827500c6024c001809d0ce61a940148b4f014a041204bc2cd252600c400e8631010e002493c8685021e02240128053040629b45358a6300c6116c2d98549082a46740b54031801200c2043c60b03d2002416680a9001e1a140878089004a00c41a0830b050227ec0318093000602743368ebf012e04540b180ff10ae01a617c80d2800716ac3eb885110a61f243db9363000646d2031c5ab04d6037c43882230f7a036441a82a50fae0272018c025021e16ac16680890d0a042435a82a50552036421280ce80130b3400780090062018c35a866900d207441f289fb00a101a6166800900c61ad4342808702fe1c540b6804303b21af42d28068811b08640f3406982da00ac04f808900ba024c0128617011a036408582af00d102362e781f7058d021e97882a90112037c06680ce80c70024166860b035a0602018c009001e1404018854f219a367c30581d1012e0dda018c50100120b340078031243a1ad435e866d0cd2120c0b9808703a2397401b403180120b340188dbb008e02bc01bc1ad02d900c6280855f00120b3400780310c16073c0e886b50d7a4a4c1bb866d0cd2125c37d89fb0e26215c3628037011a013c983959f0ae6516a01bc19f03aa400a018c009059a00c401b81810d6a05b4031808900d3024406880ce80b701cc04840378012003c12a92f107ca17fc06e4031a4aa09442808009059a02a4007803704aa077497880dd0bfe17dc0188289092e013c02d82a7145a01a206ec2cd0d6a0aa4027403782fe06043894009850200dc9ff8008806f00dc0f84009803a00dc0078341037a14040748713299616441409205059a4a4c1858265010e037492a82510abe4fc4004800b079e139c25c80fb0d4a0adc15a819b04b503ee0cf855f015246ecac18069035d03a601b9255222a1aac08d40dd8a023a1c38d871710ae1aac0ba91da810f48740138342806f067c0de850104ca0a040078341059a153c82b904f219a4bec6cf91bd0d4a3f2c4fd8637006e037415b81990569016e2af805b009e120412d4069833e1404166839700d203ec0748087206507c60de850104ca0a040078341003a182c4fd87131f36067c0a68175200506f60078341050206f49f8803d222a0b3404480df01ae02420dec19f001e27ec0a681bc83df04ac04883db005100ee0cf803a83b70a9408441d5835a05d20a6c36b035a05340dd4051833e01420e6c35f027107262c38ef2838f071c02e4107820e375401441c7804a1a1c04e40fd9ae2362c0658d16800b001407e41bd800a3caa08dc0050235065e0028196816700140594175800a05d203bc00500ed06ee00284f6836b00140dd41b1800a06c2045c005011504d60028134802300140084183800a060a0d9c0050a89068e00281a2835700141ff405b800a016a019c0050065061e00289668303001426f417f800a13720bec005275105ce002843682db00140d5416b800a13020b3c0052b710596002825682c7001477a4159800a500209fc005248104f60028252827300143a8412b800a3c62094c0050ea90496002874e823f00143a9411d800a3b32087c0051cf1043600281588213001408f4103800a3bc207fc0051ba503ee0028cc081f3001463140f7800a3b1a07ac0051ce503be0028dfe81db001466740eb800a3c02074c00519e90386002833e81bf00146ae40d9800a3a6a069c0051e49033e0028d82818b001478340bf97e600b454840bd800a05dc1b58344814700141db409f800a325a04ec0051e45024e0028eac812300146854089800a3b3a032c00500c901ee00289f51d9d01964428e7880c7001404980af00860aa408f405d800a3c82028c00517a100e600280e0806f58bc08a402b800a324a014c0051e3900960028f1e8043001470d4001800a0002009c0130539) (q (ReplayFast.packedGroup 6 0x2ae07b805c80cf006401a402d805a02ac0ba806680b7016c00f40aba28e02ac016c021005a00ba033c0ab00ce01749ef873306da06b40c34175a4f202aa0b3c14b010d0596022816482c3005435a803c82b703cc0a79282811b16242c2808c80db01b435b803c82b30c7c2644137820e007401841338d0a016206fc0df09cd026604c80ae825708dc2104129859a00f2091c0c30895031603580c4823715a40f5411787a2122a089c3d10765043e1e883b88063103c0184107880e00c207fc3f7006103a61fc803081bf0fc401840d787da00c206ac3eb006103461f480308197183401840c98c1200c205ec5fb006102ee3028030815b101401840a987ea00c2052c4f90061026e1e48030812f075406f409382b602944e64085826e0562001d01f00060622041c60f006101f6241803080f70a4c12c4079819601e406880d71a3d01e665580cd1971018e92a804b00f2378c03d81c303d63f1c00e806309b6158424495be80c7012c2e58e5b24aa1bacb1080791bc6070c0da80631f8e13e400e808307d201f479c407980f2012c8cc87c280f349547e384f90096172c72d81c300f1020e27c81c31fe24ba405640798dd606d438c4063a4aa448c92a804b0b96396c1c1919900c6052c314804b0b96396c0e181b50449018e92a804b0b96396c1c1832b24aa18a402585cb1cb60e0c7e3801d09a2480a00ec03f003a18a42e391230ff1007600e8e31024a10a41588dd721c213f40a78084803b00fc03583a500c6007404987f9076a390c2e383fd022a01e40d19559057a020c6f280bb016a06bc099809b0a8e11cc4134079801e068c960810d00f2021c07380a9016a063c8b8407980f215442bc824b02d5024e04991a520ee448a049c01d00c600fc11b81a2810708cc0d1401da0260fb41fc803f0562396c6eb86eb09f2435c007801d056210a404181c10759018e71885cb24aa3f1c27c80630852009c042c6eb0315020e2af85270a5214ac2b0938f022501f60e084b680c73f1c01f85cb1cb6495471886eb09f204a4395802703150186151804e80af06440c98195064900d601a80a5033e014c01a403788fa00c201ac021006a00bc01a81750246015c80f819d02360d640db8037006250f40bf4035806a06a455f901f033a046c0d3909521021c7c0dd4057a03e067408d8359006a066402b801f22d61f9c84a90f103ca05d4858817e80af00d402b81a902ea407c0ce819902360d6416290f10fce0dfc18880b480af00d4195901f0332067408d8359157e02d41888f0906d6025c0ba403593aa048408d8319006a05d41b581ad037606cc0b3871f05be067424e87e10e4d00d608d89d5063200d41b68083033900d64ea811b063206cc16f901f0fc60672004c2550011002e031810e8013042431080bd027a24ec2c7819700120ad415c81e7261207a4309812b0126043c97a925c801304f449d8df501aa04242cd85970b1e045c0cb800b1b7e0adc0f3800905ca00d40b581491d3a015a005c00b021204f406a80359bea166c2cb858f022e188417280570abe37d401a821b030a13ec25583ba80af02d405d8133133a03fa005c13d1276163c0b5800b01ba004c19581e6801704f4084862101aa05ac2818057271237d40c2800a80af157c2a783ba8017166c09e8597021224ec6fa862100ae002c172807680af166c09e85970212163c08b830b06da05ac49d80d50abe065c2c380c900ae01842b98fd1067a058c03e80b501fe02148cf80e880c303540b585030212065c09e830b127603240b092670c461024224806118320e3c68840c9ab0a0adc06494250656072206ac1090616188c0cb8107027a04241858dbf0001004e121801f0026075c72b80d519c1075605289c083a3528401841cf8092448a0e5c40d006106f634a80888373413c92a40cb99ee35240658d7c80471dd482a802282af56ec08ec51d0b8206c207bc0f70d2e1a2408e40f782ae03da0d8c51d27de04f2061c3c70061010e27f8030807b407c0c44037835a00dc01e82cd021100de021803d059a00da021c48115be148402191d7018602ba0cfc19f04f503c60cf80f0835f067c0f940b5833e02d20cec19f0629066e0cf83d28333067c1c94183833e072a0c0c19f05a905fe0cf83a282eb067c1c84173833e40ca0b6c19f065905ae0cf81ae82d3067c549415b833e286a0acc19f144905560cf8a96828f067c4e4411b833e2a6a08cc19f1539042e0cf88cc820b067c46440ff833e2f0a07dc19f149903a60cf8aea81bf067c4ef4085833e2f1201ecadf01be00f435184812c1a00c4827943303dd00f606f860b0902037c35181191b7e148422483cd2c1a1ab4042803d019d037e166929281bb213411f801e819f06b409e40c599fa08240fe4039807202fe205803080ff01fc01840b3a4e600c2053c16d027a027e2e28648813b08dc00f40698c720172018c0690062029480f8aa88117003c045409788de1a7a034c069033e00c40528003154a0d64162837d0fce43c400c822880d300c40528069154d00c60cf8031203e159c0558a908063000c0cf80971f7600c4548822922fa407c5fc4097833e20e45fa80972aba2a4204bc19f17e602945514087833e06e203dc00f0ad1007e03d80a5003e29ac80f8a6d00d3536c099401f833e01ec052901f14da007c13a84450032) (ReplayFast.packedGroup 6 0x400140e783a6000a03ac0750005013e027800281c32ce400140498092000a06ed57f000501160228002807f00fc001403d807a000a06cce05000500a60148002803b007400140d7a342000a068d3590005033e2b6800281970b0c00140c9858a000a062c2c10005030632b8002816f18e400140b19fce000a057c47b000502ae34e8002815317b400140a78d42000a051c13f0dc602f4008409f88e6000a04ec72100cd026608580f70d3e055204bc043020d00563428014812b1a14080405f8d0a017a048c685016d01f6342848880f71a140ab40798d0a0472036c6850361019634280a680c31a140c740598d0a027a02bc68504b90156342819080a71a140c540518d0a0602000c6850001013e3428fd080931a14ad940458d0a4fb201fc68527e500f634293de80531a149f0401d8d0a3eaa00dc1691f4e042a00ac5d900bd003603280d88017002c166803d08e60014014400b800a01340068005002a002c0f4804b00121fe40588493017a032400d81c507ca00f425c81970535006e718800b009605ea006c00b000a012c01f805302f5002e0028015008a41ec00d801f003a012c004804f0476003438680510092002a028c10f0105003600d801f009600240028015008a41ec00e804f04761c3400d801f009600240028015008a0ad483d82bb003a013c11d81dd001a002c024841700aa19440284055829605aa005c04b001602d2028c417005e02bc09d400d803e00740069198809f4cec11c85fd04fa0a2200ec01b008a0ad4002806d04d6012c06e8005002a1aec00e81b0809b1aec0cc4045809a006c00f804f00a20114025919901b9013e00280150096002401f80550926013c0588135027a029406b81dd07ca0bfa02ac03f000a00543fc4051800a012c28e80550279013600d801f0096014406e8005002a015c1538055009a011405880cb0155015e09e9309056d015613582a7009901460028015009600fc027813d054e02c403f816b2ab5013e01f8dbf26060ada00dc005002a012c00481c5009e014c02882a100c204f424980b1014a01549b980d7003e01fc0b580af00360f94097805880ab012c002805300a2013c15582a1000a012c030904f005e0152029c045007e04f4151804c80a301440d693050571014602580ce809f013c00f836b0096014c0288045007e015a028c1e10096014202bc13d054601e2028c1c5025a015c02840538182077415c4051838a069415180af0279013e02781e3003d013e1aa81c5000a005402580090512007c0f081ad01c20ccc1718165027900562e185bd00d9004e14c81da800b013c002801300fa00f407f80e9009601440e380150532028a00ac03d002a0424152884c80a3013c04e8052809f170c002801300fa03fc07480a90096013c11b81bf25fa002423f805080c705a4abf810a80b741e400c816a80a3170c2af81b1008a4e2405780950a9e1e52027c01f000a03fc074804b02f900ce0178df309e637f471e8df70f96335a009c1ad000a03fc074804b009e014424485610cfe004c11b92fd021204f403085c3006601142498e5b00b5004e009801e80a30b34028406182124e2409e40518d4a0422027c0510096004c00280d101d2042409e85c3008a013caca801f015e3e3c2449307029a00ba027c04b009d016e1af809880a3004c04e404fa61204f2019c5c31c49004e025800501fe03a4051800500660b3414b8299052a004c02795d7010d013e06881a10a66114424440138066012c00280a901d203fc166803d052a0a34009802f01c2013c030805119aa081402d4061805e0844664805b80de025c0bf85130231014610480ec809f05748d580e7016900ce025800501d203fc0194013800a03fc074804b0026059c10540138092001407f80d101d2012c02781c500b6014402980131892170c9c3849302a200241f2405b81d203fc024804f01a202a4146829501c203cc08882831d1e1c640a0953b00b303e4273404f99fa0314665400580c20014010802f00b6011402c85d3059a031c027405b800a016c02c406180420014043804b007e05240a98d5f00a601ec2e39379021a0a4401f804b000a0084043814902a601ec2e38d5f26f20434029800f005e0184031811680f7379405a4063851e01ea030c03f00b7357c16680538096018a002c04b000a018c02580050b8602c402280ce800b001402985c30162073c0894053800a014c09285c70161014e01f823700b500160258053007a024403182810d5602c4022803f000a018406e409180a604a2031c51d021201149814053806a1a1403180690096170c058804500a5018e00f85ed00e60244718850c8097172c02580b1033a0654031807d006e495480f803d006a067c162806904e210820cfc10b098605a20cec1b903290666217803c832b06540284025837a00920cbcc9918fe1a4464f41958f86172c02580b100fe020c19587150c52077a06ac71901aa139a0c9c00f002103c600f8087058601f401e402d805a03c205ac02d016902060168080832300b4100418b805a0ba20c4c02d03e906060168180830f00b42b84169805a05a20c2c02d155505fe01689d082ab00b40aa4175805a2aea0a3c02d0cdd04660168146821700b408c4105805a042a07dc02d020903de01680fa815702ac01e4053846e06c2016c0530059))) (q (ReplayFast.packedGroup 6 0x5ac40c809d111e000a000c5011e86477c01a8001016e0e6404a8f40800f00240988007001606ec0b5400b803600242b9802302d21d64028855f002e14b429a801d1b1a1c7c07988090122002c0418237006a0584158835e803700242b9802302d21d64028809f0abe04c400f801b0a5a1c7c29a801d01e61ffc3c0885f00ea03c403780ab000a03942138f34800f14040118169001204c4012801f00361c7c07987ff00ea001c033816a804b1bfc09885fd06961c4c18780010d9e1bac05a8121028e060c8e9401b801215cc01181690eb2014404f813102d60244065809d000e03cc01a885f0036047a011c0090262008c0b580c7004a009c2284025801204c40b580c7001204c40b584e32ba9008e329802323be0024098816b018e009409180278a6206ea012c0350e4213d403886f90eb6223487c91e90169008e329867f0cf2005c0048131006e10fc221816b09ea02740128147091e008c3ff9095246a1de2011c1470262008c1e1881d212a48d2012c11b000209f400282890dda338a011c147212605cc05a400980121d640168019006a4984017888a803341e400480138eb205540578098801b03cc0b4400b882a152406e80cd020d00263ac8009014205dc00c836b2ce206b401a81ab00c60af403240098df2006404e9671006a05a405b8549019d001e80f80370196018a000c03500d200d40038631001a002c2e2804b0012008c009802727fe0cac08a8ce30001004e0258fc5002500260068035004a002400580590c42012c13285c5038600f40038029008e4ffc19590771fd201da014cce3096a0404052400980161714068827100120132012c14700471b6c05a400b8046170c068800a804702d40038035001a0024012809f00421b6c0a380231f89009605a86db0042051c67184fb096a00ec0ad814f010e086a011c009001a00e407a815b05de040a009d01f0a9255c40ba400fa03e042a004c049001e00a406c8008801f0124311861f0c4a166c2dc80450c6200d4007805f08f2004c15e82710042018c05980c3015a00dcaa38297018e00ca009c04500921894007861f0b3616e423c801f0c26003401a800700da01040258fc50112031402a80fb020a042c36b86d1031a07b40fc80c11096023c4cc400f845e08d409e400d81a6001e0038035001a00a4034400d801a001c386800f122e008c07f80250069003e0068035001e001c38686ed00260344012c29f016e03f2009c00b220a004a006c025000e003c015823317161c1c386870f016a007c0b191ab049e00c4022936b001900c6119801f006a0af401081550a9202dc06b80f9193a037a012c007001e08cc5c5870d016a007c0b194f9011a0032007c007046e1c34003870f0e0e00c400786ed003e4cb40be4013807600e2007c70f0e1a1c1c0038031001e0344012801f00260032012c237000d003e386800f016203fa007c007001e1c34367858f08f208dc15e8035003e008404f80b70a92042c031872108321cf44408863014e02a40598037018600ecac08450800f00942e080b1000e44540044007804a1c342e080d1009a001401e94cb00f22e2c00391050001001e03c80250e1a17040688007007a532c90284ab00f6011c027832b293d001e0038c7e804b1c34012805c80770404087403183f656ea011c5c1016100860118031004100be83680e88047007c18b802f006a008480f802301920e043f387e91f7641b407480b70a9232243a1819b0a363d9a017c021003e008c8ef80b5000a0c7400ac00f20f21544281855f005e00ec03981091a06314c09f8145002900ee01d80a3017602f40e6403b8086072a017c00f20f21544281855f02a6050c0458c8d08c21ba437180108047008c02d8034804700bc01080c9004602a4095801e804700840178023203e021439c80b70192037404985e9006e030c04b805d0b8600fc06880b2806303240954023804600d401080c9016a0c7c07687e91f3e41b43cf8171006a407c2af805302ea017439f854f00ae1b3c0bc92ec80470084280901f005e17a4064855123be0014403803102ea018402181cb00d602d408a8189063e008c6dc8dcd0d9e08cc01d4061974202d2018c0c912d60084280802f0bd2003c01880e3024a1c4c39582b107c900c601091df000a201c05a802f0bd214042a88043039601ac01886cf004603840c24043a64e026c37486e3032500c60218037021900be0108031019202d418c8159005e05b202dc05b004100c6010805b013e032401a80b7014e2184836901f01d20212017c421099208d428640218042021c0178153000100be018802f010e42c403e403180c200c400f831701d500c603f823700c2032401780870aca049c195803102023b0418880b480ff08dc06480ee80630cac284808300fe495c0878031017e138426a862901a9043e03e800501860742086c0c3026d006e31880aa8007006c0014015802a000a084d4d10005025604a800280c7018c001406980d2000a012c0250005041e49f800280bf017c00141018266000a048c091000501f603e800280f701ec001407980f2000a036c06d00050196032800281ff071c001406180c2000a02cc0590005001e003800280af015c001405580aa000a029c053000503e623a800280a3014400140f382be000a076cd39000503a60b780028003) (q (ReplayFast.packedGroup 2 0xc00090e7000e03da000c0010231000e00081190006005c004872d0aa2477c08f80b5000a04e415886e3002209a400f80810029002600081190006061c01a800781b603a2001c00102320554285883900260274858800c800300240008131010d00063ac809f004601440008169001204c400380b901ce) (ReplayFast.packedGroup 0 0x10800f000200d400180188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35923 : (runProg 6 (evenMask 217) (s35923,get4 s35923 0) p35923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h38 h64 h78 h87 h90 h91 h93 h102 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,(R Z4960 u22 22),Z1001,Z1001⟩,⟨Z1880,Z5772,Z1880,Z1880⟩,⟨Z2666,(R Z7337 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R Z188 u72 72),Z3877,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1142,(R (R Z5117 u78 78) u90 90),Z1142,Z1142⟩,⟨Z2083,Z6494,Z2083,Z2083⟩,⟨(R u87 Z2833 87),(R (R Z7485 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z472,(R Z4204 u90 90),Z472,Z472⟩,⟨(R u27 Z1366 27),Z5272,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6843,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u107 Z3037 107),(R Z7735 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4571,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5441 u22 22) u90 90),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5017,Z1023,Z1023⟩,⟨(R u38 Z1955 38),Z5807,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u113 Z2712 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,(R Z4064 u22 22),Z247,Z247⟩,⟨(R u87 Z1185 87),(R Z5159 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2177,Z6713,Z2177,Z2177⟩,⟨(R Z2866 u64 64),(R (R Z7563 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4256 u22 22),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1427,Z5303,Z1427,Z1427⟩,⟨(R u109 Z2315 109),Z6895,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z774,Z4668,Z774,Z774⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5492 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1040,Z5052,Z1040,Z1040⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨Z2771,Z7399,Z2771,Z2771⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4130 u22 22) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1219,(R Z5186 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2221 43),(R Z6755 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2916,Z7646,Z2916,Z2916⟩⟩,⟨⟨Z594,(R Z4344 u22 22),Z594,Z594⟩,⟨(R u93 Z1514 93),(R Z5345 u90 90),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2333 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7839 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1792 43),(R Z5613 u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2553 113),Z7246,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1126,(R Z5079 u78 78),Z1126,Z1126⟩,⟨(R u8 Z2056 8),(R Z6248 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2810 u23 23),Z7442,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4171 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1279 u29 29),(R Z5216 u22 22),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2238 107),Z6788,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2970 u60 60),(R (R Z7681 u64 64) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z615,(R Z4452 u90 90),Z615,Z615⟩,⟨(R u93 Z1601 93),Z5397,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7015 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u87 Z968 87),Z4928,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1858,(R Z5642 u90 90),Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z4965 u22 22),Z1005,Z1005⟩,⟨Z1885,Z5777,Z1885,Z1885⟩,⟨(R u124 Z2671 124),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z193 u72 72),Z3881,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1146,(R (R Z5122 u78 78) u90 90),Z1146,Z1146⟩,⟨(R (R Z2099 u72 72) u102 102),Z6538,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2843,Z7507,Z2843,Z2843⟩⟩,⟨⟨Z481,Z4228,Z481,Z481⟩,⟨(R u27 Z1384 27),Z5279,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6851 u30 30),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3087 124),(R (R Z7747 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4576,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1663,(R Z5467 u22 22),Z1663,Z1663⟩,⟨(R u113 Z2508 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,Z5027,Z1027,Z1027⟩,⟨(R u38 Z1964 38),Z5839,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u113 Z2719 113),(R Z7383 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z4084,(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨(R u87 Z1190 87),(R Z5164 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2199,(R Z6722 u30 30),Z2199,Z2199⟩,⟨Z2876,(R (R Z7587 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z547 107),Z4280,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 Z1458 124),Z5309,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2320 109),Z6907,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3137 109),Z7803,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z810,Z4680,Z810,Z810⟩,⟨(R u38 Z1743 38),(R Z5497 u22 22),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u49 Z2525 49),Z7196,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5058 u22 22) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2043,Z5972,Z2043,Z2043⟩,⟨(R Z2781 u102 102),Z7406,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4149 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1228 87),(R Z5193 u22 22),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2225 43),(R Z6764 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z7655 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z602,(R Z4352 u22 22),Z602,Z602⟩,⟨(R u93 Z1518 93),(R Z5350 u90 90),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6974,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3202,(R (R Z7845 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),(R Z5620 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z7251,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1130,(R Z5084 u78 78),Z1130,Z1130⟩,⟨(R u38 Z2060 38),(R Z6276 u16 16),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R u87 Z2817 87),Z7448,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4175 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1310,(R Z5221 u22 22),Z1310,Z1310⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,⟨(R u124 Z2983 124),(R (R Z7687 u64 64) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4463 u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1608,Z5407,Z1608,Z1608⟩,⟨(R Z2456 u64 64),Z7024,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨Z989,Z4935,Z989,Z989⟩,⟨Z1864,(R Z5648 u90 90),Z1864,Z1864⟩,⟨Z2628,(R Z7295 u16 16),Z2628,Z2628⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,(R Z4986 u90 90),Z1009,Z1009⟩,⟨Z1889,Z5782,Z1889,Z1889⟩,⟨Z2677,(R Z7356 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1177 87),(R Z5148 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2850,Z7526,Z2850,Z2850⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4236,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u27 Z1414 27),Z5292,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2306 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3098 124),(R (R Z7768 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z751,Z4584,Z751,Z751⟩,⟨(R Z1673 u128 128),(R Z5472 u22 22),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2512 113),(R Z7174 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z5041,Z1031,Z1031⟩,⟨Z1996,Z5849,Z1996,Z1996⟩,⟨Z2734,(R Z7389 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4104,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u87 Z1194 87),(R Z5176 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2203,Z6728,Z2203,Z2203⟩,⟨Z2885,(R (R Z7622 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z565,Z4307,Z565,Z565⟩,⟨(R u93 Z1494 93),(R Z5318 u22 22),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R Z6917 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),(R (R Z7822 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4706,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1772,(R Z5502 u22 22),Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z7210,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1072 87),(R Z5066 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2048,(R (R Z6025 u64 64) u128 128),Z2048,Z2048⟩,⟨(R Z2786 u102 102),Z7424,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4154 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u87 Z1234 87),Z5202,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2229 107),(R Z6772 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2952,(R (R Z7666 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z607,(R Z4368 u22 22),Z607,Z607⟩,⟨Z1560,Z5376,Z1560,Z1560⟩,⟨(R u109 Z2358 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u128 128),(R (R Z7851 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z922,(R Z4916 u78 78),Z922,Z922⟩,⟨Z1837,(R Z5632 u90 90),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z7263 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3854,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1134,(R (R Z5092 u22 22) u78 78),Z1134,Z1134⟩,⟨(R u38 (R u8 Z2064 8) 38),Z6306,(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,⟨(R u87 Z2822 87),(R (R Z7452 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4183 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,(R Z5241 u90 90),Z1317,Z1317⟩,⟨(R u43 Z2247 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2997 u90 90),(R Z7699 u30 30),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u45 Z633 45),Z4556,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1618 87),Z5414,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7033 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3321⟩,⟨⟨Z993,Z4942,Z993,Z993⟩,⟨Z1870,Z5755,Z1870,Z1870⟩,⟨(R Z2650 u60 60),(R Z7302 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,Z5012,Z1019,Z1019⟩,⟨(R u109 Z1930 109),Z5798,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2693 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4050 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1181 87),(R Z5153 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6672 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,(R Z7534 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4248,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u27 Z1419 27),Z5298,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2310 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3102 124),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z758,Z4616,Z758,Z758⟩,⟨(R Z1677 u128 128),(R Z5479 u22 22),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2516 113),(R Z7180 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z5046,Z1035,Z1035⟩,⟨Z2020,Z5856,Z2020,Z2020⟩,⟨(R u38 Z2748 38),(R Z7393 u16 16),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z300,(R Z4122 u78 78),Z300,Z300⟩,⟨(R u87 Z1198 87),(R Z5181 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2212 43),Z6740,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2890 u128 128),(R Z7634 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4320 u22 22) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5323 u22 22),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R Z6928 u16 16),Z2329,Z2329⟩,⟨Z3158,Z7833,Z3158,Z3158⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4716,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1781,(R Z5608 u90 90),Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5071 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u38 Z2052 38),Z6078,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2795,(R (R Z7433 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z366 8),(R Z4166 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1242,(R (R Z5209 u22 22) u90 90),Z1242,Z1242⟩,⟨(R u107 Z2234 107),Z6779,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2964,Z7675,Z2964,Z2964⟩⟩,⟨⟨Z611,(R Z4442 u90 90),Z611,Z611⟩,⟨(R u27 Z1579 27),Z5381,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7004 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3211⟩,⟨⟨(R Z933 u90 90),Z4921,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1849,(R Z5637 u90 90),Z1849,Z1849⟩,⟨(R u113 Z2604 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3555⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,⟨Z1138,(R (R Z5097 u22 22) u78 78),Z1138,Z1138⟩,⟨(R u8 Z2068 8),(R (R Z6348 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2829 87),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z459,Z4192,Z459,Z459⟩,⟨Z1327,(R Z5246 u90 90),Z1327,Z1327⟩,⟨(R u107 Z2270 107),Z6824,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7722 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4566,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5436 u22 22) u90 90),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2483,(R Z7062 u16 16),Z2483,Z2483⟩,Z3327⟩,⟨⟨Z997,(R (R Z4953 u22 22) u90 90),Z997,Z997⟩,⟨Z1876,Z5760,Z1876,Z1876⟩,⟨Z2660,(R Z7322 u16 16),Z2660,Z2660⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1002,(R Z4961 u22 22),Z1002,Z1002⟩,⟨Z1881,Z5773,Z1881,Z1881⟩,⟨Z2667,(R Z7338 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R Z189 u72 72),Z3878,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1143,(R (R Z5118 u78 78) u90 90),Z1143,Z1143⟩,⟨Z2092,Z6526,Z2092,Z2092⟩,⟨Z2834,(R (R Z7488 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z475,Z4214,Z475,Z475⟩,⟨(R u27 Z1367 27),Z5273,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u107 Z2275 107),(R (R Z6847 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3042 107),(R Z7737 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4572,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1654,(R (R Z5442 u22 22) u90 90),Z1654,Z1654⟩,⟨(R u49 Z2505 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1024,Z5019,Z1024,Z1024⟩,⟨(R u38 Z1956 38),Z5810,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u113 Z2713 113),(R Z7379 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u38 (R u8 Z251 8) 38),(R Z4070 u90 90),(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨(R u87 Z1186 87),(R Z5160 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2178,Z6714,Z2178,Z2178⟩,⟨Z2867,(R (R Z7566 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4264 u90 90),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1430,Z5305,Z1430,Z1430⟩,⟨(R u109 Z2316 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3117 45),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z775,Z4672,Z775,Z775⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5493 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z7191,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,Z5053,Z1041,Z1041⟩,⟨Z2032,Z5868,Z2032,Z2032⟩,⟨Z2773,Z7401,Z2773,Z2773⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4132 u22 22) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u8 Z1220 8),(R Z5188 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2222 43),Z6757,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),Z7647,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z596,(R Z4346 u22 22),Z596,Z596⟩,⟨(R u93 Z1515 93),(R Z5346 u90 90),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z6950 u30 30),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7841 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4905 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1793 43),(R Z5615 u90 90),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2554 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,(R Z5081 u78 78),Z1127,Z1127⟩,⟨Z2057,(R (R Z6260 u16 16) u30 30),Z2057,Z2057⟩,⟨(R Z2813 u23 23),(R (R Z7443 u64 64) u128 128),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4172 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u93 Z1299 93),(R Z5217 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2239 107),Z6790,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2973 124),Z7682,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z616,(R Z4456 u90 90),Z616,Z616⟩,⟨(R u93 Z1602 93),Z5398,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7016,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3237⟩,⟨⟨(R u87 Z969 87),Z4931,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1859,(R Z5643 u90 90),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R Z4981 u90 90),Z1006,Z1006⟩,⟨Z1886,Z5778,Z1886,Z1886⟩,⟨(R u124 Z2672 124),(R Z7343 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1147,(R (R Z5123 u78 78) u90 90),Z1147,Z1147⟩,⟨(R Z2100 u72 72),Z6562,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2844,(R (R Z7511 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z485,Z4230,Z485,Z485⟩,⟨(R u27 Z1385 27),Z5281,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2299 45),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3092 124),(R (R Z7753 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4581,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1665,(R Z5468 u22 22),Z1665,Z1665⟩,⟨(R u113 Z2509 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,Z5028,Z1028,Z1028⟩,⟨(R u38 Z1965 38),Z5841,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u113 Z2720 113),(R Z7386 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u38 Z265 38),Z4088,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u87 Z1191 87),(R Z5172 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2200,Z6723,Z2200,Z2200⟩,⟨Z2878,(R (R Z7596 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z551 107),Z4292,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1459 124),Z5312,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2321 109),(R Z6908 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3139 109),(R (R Z7811 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z813,Z4692,Z813,Z813⟩,⟨(R u38 Z1748 38),(R Z5498 u22 22),(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R u49 Z2526 49),Z7200,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z5060 u78 78) u90 90),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2044,Z5984,Z2044,Z2044⟩,⟨(R Z2783 u102 102),Z7407,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4150 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u87 Z1229 87),(R Z5195 u90 90),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2226 107),(R Z6765 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),(R Z7656 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z603,(R Z4356 u22 22),Z603,Z603⟩,⟨(R u93 Z1547 93),(R Z5351 u90 90),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6976,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3203,(R (R Z7847 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z906 u22 22),(R Z4912 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1819 107),(R Z5621 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z7255,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3519⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨Z1131,(R Z5086 u78 78),Z1131,Z1131⟩,⟨(R u38 Z2061 38),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2818,Z7449,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z414 1),(R Z4176 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R Z5237 u90 90),Z1311,Z1311⟩,⟨(R u43 Z2243 43),(R Z6797 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2984 124),Z7691,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4464 u90 90),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5408,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R Z2457 u16 16),Z7025,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3262 u128 128)⟩,⟨⟨Z990,Z4936,Z990,Z990⟩,⟨Z1866,(R Z5649 u90 90),Z1866,Z1866⟩,⟨Z2635,(R Z7296 u16 16),Z2635,Z2635⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,(R Z4987 u90 90),Z1016,Z1016⟩,⟨Z1890,Z5784,Z1890,Z1890⟩,⟨Z2681,(R Z7357 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1178 87),(R Z5150 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,Z7527,Z2852,Z2852⟩⟩,⟨⟨(R Z507 u78 78),Z4238,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1415 27),Z5293,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2307 45),Z6875,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z752,Z4586,Z752,Z752⟩,⟨(R Z1674 u128 128),(R Z5475 u22 22),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2513 113),(R Z7176 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,Z5042,Z1032,Z1032⟩,⟨Z2006,Z5852,Z2006,Z2006⟩,⟨(R u38 Z2742 38),(R Z7390 u16 16),(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4108,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1195 87),(R Z5177 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2204,(R (R Z6730 u64 64) u128 128),Z2204,Z2204⟩,⟨(R Z2887 u128 128),(R (R Z7626 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z579,Z4308,Z579,Z579⟩,⟨(R u93 Z1495 93),(R Z5320 u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R Z6920 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7829 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z826 u78 78),Z4708,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1778 u102 102),(R Z5504 u22 22),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2530 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R Z5067 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2049,(R (R Z6026 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2787,(R Z7425 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z360 8),(R Z4156 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u87 Z1236 87),Z5203,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2230 107),(R Z6773 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2953,(R (R Z7672 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z608,(R Z4430 u90 90),Z608,Z608⟩,⟨(R (R Z1571 u78 78) u90 90),Z5377,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2361 109),(R Z6992 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3208 u128 128),(R (R Z7852 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4917 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1838,(R Z5633 u90 90),Z1838,Z1838⟩,⟨(R u49 Z2591 49),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3861,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1135,(R (R Z5093 u22 22) u78 78),Z1135,Z1135⟩,⟨(R u38 (R u8 Z2065 8) 38),Z6310,(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,⟨(R u87 Z2823 87),(R Z7455 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4184 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,(R Z5242 u90 90),Z1321,Z1321⟩,⟨(R u43 Z2249 43),Z6819,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2999,(R Z7703 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z657 109),Z4562,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,Z5417,Z1625,Z1625⟩,⟨Z2476,(R (R Z7035 u64 64) u128 128),Z2476,Z2476⟩,Z3322⟩,⟨⟨Z994,Z4946,Z994,Z994⟩,⟨Z1873,Z5756,Z1873,Z1873⟩,⟨Z2651,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2651,Z2651⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1020,Z5014,Z1020,Z1020⟩,⟨(R u109 Z1931 109),Z5801,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4052 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1182 87),(R Z5155 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2155,(R (R Z6688 u64 64) u128 128),Z2155,Z2155⟩,⟨(R Z2861 u64 64),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4250,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u27 Z1421 27),Z5299,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2311 45),(R Z6885 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7782 u30 30),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z767,Z4620,Z767,Z767⟩,⟨Z1678,(R Z5480 u22 22),Z1678,Z1678⟩,⟨(R u113 Z2517 113),(R Z7181 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1036,Z5047,Z1036,Z1036⟩,⟨Z2021,Z5858,Z2021,Z2021⟩,⟨Z2762,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u8 Z302 8),(R Z4124 u78 78),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u87 Z1199 87),(R Z5182 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2213 43),(R (R Z6747 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2891 u128 128),Z7637,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4330 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5325 u22 22),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R Z6929 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3163,Z7834,Z3163,Z3163⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4720,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1782 u102 102),(R Z5610 u90 90),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2550 113),Z7238,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1122,(R Z5072 u78 78),Z1122,Z1122⟩,⟨(R u38 (R u8 Z2053 8) 38),(R Z6108 u16 16),(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,⟨Z2801,Z7434,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z369 8),(R Z4168 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1245,(R Z5212 u22 22),Z1245,Z1245⟩,⟨(R u107 Z2235 107),Z6781,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,(R (R Z7677 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z612,(R Z4444 u90 90),Z612,Z612⟩,⟨Z1582,Z5384,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7005 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z934 u90 90),(R Z4922 u22 22),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1850,(R Z5638 u90 90),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z7278,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3557⟩⟩,⟨⟨⟨Z181,Z3874,Z181,Z181⟩,⟨Z1139,(R (R Z5098 u22 22) u78 78),Z1139,Z1139⟩,⟨(R u8 Z2069 8),(R (R Z6446 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2830,(R (R Z7478 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z460,(R Z4194 u22 22),Z460,Z460⟩,⟨(R Z1333 u30 30),Z5268,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6828 u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7729 u64 64) u128 128),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4568,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5437 u22 22) u90 90),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2484 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3328⟩,⟨⟨Z998,(R Z4956 u22 22),Z998,Z998⟩,⟨Z1877,Z5768,Z1877,Z1877⟩,⟨(R u124 Z2662 124),(R Z7326 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1003,(R Z4962 u22 22),Z1003,Z1003⟩,⟨Z1882,Z5774,Z1882,Z1882⟩,⟨(R u124 Z2668 124),(R Z7339 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z190 u72 72),Z3879,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1144,(R (R Z5120 u78 78) u90 90),Z1144,Z1144⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R Z6530 u64 64) u128 128),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2840,Z7502,Z2840,Z2840⟩⟩,⟨⟨Z477,Z4216,Z477,Z477⟩,⟨(R u27 Z1369 27),Z5275,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6849 u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3080 124),(R Z7739 u30 30),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4574,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1657,(R Z5464 u22 22),Z1657,Z1657⟩,⟨(R u113 Z2506 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,Z5020,Z1025,Z1025⟩,⟨(R u38 Z1959 38),Z5813,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u113 Z2714 113),(R Z7380 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4072 u90 90),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u87 Z1187 87),(R Z5161 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2180,(R Z6715 u16 16),Z2180,Z2180⟩,⟨Z2869,Z7573,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z542 107),Z4274,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1456,Z5306,Z1456,Z1456⟩,⟨(R u109 Z2317 109),(R Z6901 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3119 45),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z776,Z4674,Z776,Z776⟩,⟨Z1731,(R Z5494 u22 22),Z1731,Z1731⟩,⟨Z2522,Z7192,Z2522,Z2522⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5056,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2038,Z5871,Z2038,Z2038⟩,⟨Z2775,(R Z7402 u30 30),Z2775,Z2775⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4138 u78 78) u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u8 Z1221 8),(R Z5189 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2223 43),Z6759,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),(R (R Z7651 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z597,(R Z4348 u22 22),Z597,Z597⟩,⟨(R u93 Z1516 93),(R Z5347 u90 90),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2335 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3183 u30 30),(R (R Z7842 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4906 u22 22) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1807,(R Z5616 u90 90),Z1807,Z1807⟩,⟨(R u113 Z2555 113),(R Z7248 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,(R Z5082 u78 78),Z1128,Z1128⟩,⟨(R u8 Z2058 8),(R Z6270 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2815,(R Z7444 u30 30),Z2815,Z2815⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4173 u78 78),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5218 u22 22),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2240 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2975 124),(R (R Z7684 u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z617,(R Z4461 u90 90),Z617,Z617⟩,⟨(R u87 Z1606 87),Z5403,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7021 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u87 Z981 87),Z4932,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1862,(R Z5645 u90 90),Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1007,(R Z4984 u90 90),Z1007,Z1007⟩,⟨Z1887,Z5779,Z1887,Z1887⟩,⟨Z2673,(R Z7347 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1175 87),(R (R Z5125 u78 78) u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z6566 u64 64) u128 128),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2846,Z7517,Z2846,Z2846⟩⟩,⟨⟨Z489,Z4232,Z489,Z489⟩,⟨(R u27 Z1386 27),Z5283,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2300 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3093 124),(R (R Z7758 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4582,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1668,(R Z5469 u22 22),Z1668,Z1668⟩,⟨(R u113 Z2510 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z5036,Z1029,Z1029⟩,⟨(R u38 Z1967 38),Z5843,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u113 Z2726 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4096,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u87 Z1192 87),(R Z5173 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2201,Z6724,Z2201,Z2201⟩,⟨Z2879,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z556 107),Z4296,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1460 u90 90) u91 91),(R (R Z5314 u22 22) u90 90),(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u109 Z2323 109),Z6910,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7814 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z822,Z4696,Z822,Z822⟩,⟨Z1755,(R Z5499 u22 22),Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3463⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5063 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2046,Z6002,Z2046,Z2046⟩,⟨(R Z2784 u102 102),Z7408,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4151 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1231 87),Z5198,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2227 107),(R Z6767 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,(R Z7657 u30 30),Z2942,Z2942⟩⟩,⟨⟨Z604,(R Z4364 u22 22),Z604,Z604⟩,⟨(R u93 Z1549 93),Z5373,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2339 45),Z6978,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3205 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z908 u22 22),(R Z4914 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u107 Z1828 107),(R Z5623 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3842,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1132,(R Z5087 u78 78),Z1132,Z1132⟩,⟨(R u38 (R u8 Z2062 8) 38),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,⟨(R u87 Z2820 87),Z7450,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4181 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1315,(R Z5238 u90 90),Z1315,Z1315⟩,⟨(R u43 Z2244 43),Z6801,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2986 124),Z7695,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4466 u90 90),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5410,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3263⟩,⟨⟨Z991,(R Z4937 u22 22),Z991,Z991⟩,⟨Z1867,(R Z5652 u90 90),Z1867,Z1867⟩,⟨Z2647,(R Z7297 u16 16),Z2647,Z2647⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,(R Z4989 u90 90),Z1017,Z1017⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5785,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u49 Z2682 49),(R Z7359 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3902 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1179 87),(R Z5151 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,Z7528,Z2853,Z2853⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4240,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u27 Z1416 27),Z5296,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2308 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7776 u30 30),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z753,Z4588,Z753,Z753⟩,⟨(R Z1675 u128 128),(R Z5476 u22 22),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2514 113),(R Z7177 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1033,Z5043,Z1033,Z1033⟩,⟨Z2017,Z5853,Z2017,Z2017⟩,⟨Z2745,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4116,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1196 87),(R Z5178 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2205,(R Z6732 u16 16),Z2205,Z2205⟩,⟨(R Z2888 u128 128),(R (R Z7629 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4312,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5321 u22 22),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2327 109),(R Z6925 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7831 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4713,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1779 u102 102),(R Z5505 u22 22),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2531 49),(R Z7229 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R Z5068 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z2050 38),(R (R Z6028 u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2789,Z7428,Z2789,Z2789⟩⟩,⟨⟨(R u8 Z363 8),(R Z4162 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1238,Z5206,Z1238,Z1238⟩,⟨(R u107 Z2232 107),(R Z6774 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2956,Z7673,Z2956,Z2956⟩⟩,⟨⟨Z609,(R Z4432 u90 90),Z609,Z609⟩,⟨Z1572,Z5378,Z1572,Z1572⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7000 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3209⟩,⟨⟨(R Z931 u90 90),(R Z4919 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1840,(R Z5634 u90 90),Z1840,Z1840⟩,⟨(R u113 Z2602 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3547⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨Z1136,(R (R Z5095 u22 22) u78 78),Z1136,Z1136⟩,⟨Z2066,Z6332,Z2066,Z2066⟩,⟨Z2827,(R Z7456 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z446 65),(R Z4186 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,(R Z5243 u90 90),Z1322,Z1322⟩,⟨(R u43 Z2251 43),(R Z6820 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3011 43),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4563,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1630,(R (R Z5433 u22 22) u90 90),Z1630,Z1630⟩,⟨Z2479,(R (R Z7036 u64 64) u128 128),Z2479,Z2479⟩,Z3324⟩,⟨⟨Z995,Z4950,Z995,Z995⟩,⟨Z1874,Z5757,Z1874,Z1874⟩,⟨(R Z2652 u60 60),(R Z7315 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1021,Z5015,Z1021,Z1021⟩,⟨(R Z1939 u102 102),Z5805,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2700 49),(R Z7371 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1183 87),(R Z5156 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2175,(R (R Z6700 u64 64) u128 128),Z2175,Z2175⟩,⟨(R Z2864 u64 64),Z7558,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z512,Z4252,Z512,Z512⟩,⟨Z1424,Z5301,Z1424,Z1424⟩,⟨(R u45 Z2312 45),Z6889,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z772,Z4652,Z772,Z772⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5488 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7182 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1037,Z5049,Z1037,Z1037⟩,⟨Z2022,Z5859,Z2022,Z2022⟩,⟨Z2764,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z305 8),(R Z4126 u78 78),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1201,(R Z5183 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2214 43),(R Z6748 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2892 u128 128),(R (R Z7642 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4332 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1504 93),(R Z5326 u22 22),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R Z3179 u64 64),(R (R Z7836 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4730,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R Z5611 u90 90),Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z7239 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1124,(R (R Z5073 u22 22) u78 78),Z1124,Z1124⟩,⟨Z2054,(R Z6236 u16 16),Z2054,Z2054⟩,⟨Z2804,(R Z7435 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z372 8),(R Z4169 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1253 u72 72),(R Z5213 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2236 107),Z6783,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2966,Z7678,Z2966,Z2966⟩⟩,⟨⟨Z613,(R Z4448 u90 90),Z613,Z613⟩,⟨(R u27 Z1591 27),Z5385,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z936,(R Z4924 u90 90),Z936,Z936⟩,⟨Z1853,(R Z5639 u90 90),Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3566⟩⟩,⟨⟨⟨Z183,Z3875,Z183,Z183⟩,⟨Z1140,(R (R Z5100 u22 22) u78 78),Z1140,Z1140⟩,⟨Z2080,Z6476,Z2080,Z2080⟩,⟨(R u87 Z2831 87),Z7480,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z466,(R Z4196 u22 22),Z466,Z466⟩,⟨(R u27 Z1361 27),Z5270,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2272 107),Z6834,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7732 u64 64) u128 128),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4569,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5438 u22 22) u90 90),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2485 u128 128),Z7110,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3339⟩,⟨⟨Z999,(R Z4957 u22 22),Z999,Z999⟩,⟨Z1878,Z5769,Z1878,Z1878⟩,⟨(R u124 Z2663 124),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3660,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R Z4964 u22 22),Z1004,Z1004⟩,⟨Z1884,Z5775,Z1884,Z1884⟩,⟨(R u124 Z2669 124),(R Z7340 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z192 u72 72),Z3880,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1145,(R (R Z5121 u78 78) u90 90),Z1145,Z1145⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z6532 u64 64) u128 128),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2841,Z7506,Z2841,Z2841⟩⟩,⟨⟨Z478,Z4220,Z478,Z478⟩,⟨(R u27 Z1383 27),Z5276,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2277 107),(R Z6850 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3082 124),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z724,Z4575,Z724,Z724⟩,⟨Z1662,(R Z5466 u22 22),Z1662,Z1662⟩,⟨(R u113 Z2507 113),Z7159,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3395⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨Z1026,Z5023,Z1026,Z1026⟩,⟨(R u38 Z1962 38),Z5816,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u113 Z2718 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u38 (R u8 Z260 8) 38),Z4082,(R u38 (R u8 Z260 8) 38),(R u38 (R u8 Z260 8) 38)⟩,⟨(R u87 Z1188 87),(R Z5163 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2198,Z6719,Z2198,Z2198⟩,⟨Z2872,(R (R Z7577 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z545 107),Z4276,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 Z1457 124),Z5308,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2319 109),Z6903,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3134 109),(R (R Z7802 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z809,Z4676,Z809,Z809⟩,⟨(R u38 Z1742 38),(R Z5495 u22 22),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2523 49),(R Z7193 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5057 u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2041,Z5953,Z2041,Z2041⟩,⟨Z2778,Z7405,Z2778,Z2778⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4140 u78 78) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5192 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2224 43),(R (R Z6763 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R Z7654 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z599,(R Z4350 u22 22),Z599,Z599⟩,⟨(R u93 Z1517 93),(R Z5348 u90 90),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2336 45),(R Z6973 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7843,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4908 u78 78) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5618 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z7249,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,(R Z5083 u78 78),Z1129,Z1129⟩,⟨(R u8 Z2059 8),(R Z6272 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2816,Z7447,Z2816,Z2816⟩⟩,⟨⟨Z406,(R Z4174 u78 78),Z406,Z406⟩,⟨Z1309,(R Z5220 u22 22),Z1309,Z1309⟩,⟨(R u107 Z2241 107),Z6794,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2978,(R (R Z7686 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z618,(R Z4462 u90 90),Z618,Z618⟩,⟨(R u87 Z1607 87),Z5404,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2435,Z7023,Z2435,Z2435⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z986 u91 91),Z4933,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1863,(R Z5646 u90 90),Z1863,Z1863⟩,⟨Z2626,(R Z7293 u16 16),Z2626,Z2626⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,(R Z4985 u90 90),Z1008,Z1008⟩,⟨Z1888,Z5781,Z1888,Z1888⟩,⟨(R u124 Z2674 124),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1176 87),(R (R Z5126 u78 78) u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6568 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z7525,Z2847,Z2847⟩⟩,⟨⟨Z500,Z4234,Z500,Z500⟩,⟨Z1413,Z5284,Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z6863,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3094 124),(R (R Z7762 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4583,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1672,(R Z5471 u22 22),Z1672,Z1672⟩,⟨(R u113 Z2511 113),(R Z7173 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,Z5040,Z1030,Z1030⟩,⟨(R u38 Z1969 38),Z5846,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2731,(R Z7388 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4100,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1193 87),(R Z5174 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2202,Z6726,Z2202,Z2202⟩,⟨Z2882,(R (R Z7617 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z559 u91 91),Z4305,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1493 93),(R Z5317 u22 22),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),(R (R Z7816 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4704,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1771,(R Z5501 u22 22),Z1771,Z1771⟩,⟨(R u49 Z2528 49),Z7209,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1071 87),(R Z5064 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2047,Z6012,Z2047,Z2047⟩,⟨(R Z2785 u102 102),(R (R Z7410 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4152 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u87 Z1232 87),Z5199,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2228 107),(R (R Z6770 u16 16) u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z605,(R Z4366 u22 22),Z605,Z605⟩,⟨(R u93 Z1554 93),Z5375,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2356 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3206 u128 128),(R (R Z7850 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z921,(R Z4915 u78 78),Z921,Z921⟩,⟨Z1833,(R Z5624 u90 90),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R Z7259 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3847,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1133,(R (R (R Z5089 u22 22) u78 78) u90 90),Z1133,Z1133⟩,⟨(R u38 Z2063 38),Z6304,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2821,Z7451,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),(R Z4182 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,(R Z5240 u90 90),Z1316,Z1316⟩,⟨(R u43 Z2246 43),Z6803,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2989,(R (R Z7696 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u45 Z631 45),(R Z4468 u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1614 93),Z5411,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7030 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3317⟩,⟨⟨Z992,(R Z4939 u90 90),Z992,Z992⟩,⟨Z1869,Z5754,Z1869,Z1869⟩,⟨(R Z2649 u60 60),(R Z7301 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R Z4990 u90 90),Z1018,Z1018⟩,⟨(R u45 (R u38 Z1899 38) 45),Z5788,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u49 Z2688 49),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3966,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1180 87),(R Z5152 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,(R (R Z7530 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z509 u90 90),Z4246,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u27 Z1418 27),Z5297,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2309 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7777 u30 30),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z755,Z4600,Z755,Z755⟩,⟨(R Z1676 u128 128),(R Z5477 u22 22),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2515 113),(R Z7178 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1034,Z5045,Z1034,Z1034⟩,⟨Z2018,Z5855,Z2018,Z2018⟩,⟨(R u38 Z2746 38),(R Z7392 u16 16),(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4120,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1197 87),(R Z5179 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2206,Z6736,Z2206,Z2206⟩,⟨Z2889,(R (R Z7632 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4318 u22 22) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5322 u22 22),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z6926 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7832 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z828 u72 72),Z4715,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1780 u102 102),(R Z5508 u22 22),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2532 49),Z7232,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5069 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u38 Z2051 38),(R Z6040 u16 16),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2792,Z7429,Z2792,Z2792⟩⟩,⟨⟨(R u8 Z365 8),(R Z4164 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1240,Z5207,Z1240,Z1240⟩,⟨(R u107 Z2233 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2963,Z7674,Z2963,Z2963⟩⟩,⟨⟨Z610,(R Z4436 u90 90),Z610,Z610⟩,⟨(R u27 Z1578 27),Z5380,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7003 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3210 u128 128)⟩,⟨⟨Z932,(R Z4920 u78 78),Z932,Z932⟩,⟨Z1841,(R Z5636 u90 90),Z1841,Z1841⟩,⟨(R u113 Z2603 113),Z7276,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3553⟩⟩,⟨⟨⟨Z165,Z3868,Z165,Z165⟩,⟨Z1137,(R (R Z5096 u22 22) u78 78),Z1137,Z1137⟩,⟨(R u8 Z2067 8),Z6342,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2828 87),(R Z7459 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z455,(R Z4188 u78 78),Z455,Z455⟩,⟨Z1323,(R Z5245 u90 90),Z1323,Z1323⟩,⟨(R u107 Z2269 107),Z6821,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3016 43),(R (R Z7717 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4564,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5434 u22 22) u90 90),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2482 u128 128),(R Z7056 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3325⟩,⟨⟨Z996,Z4951,Z996,Z996⟩,⟨Z1875,Z5759,Z1875,Z1875⟩,⟨(R u124 Z2659 124),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1022,Z5016,Z1022,Z1022⟩,⟨(R u38 Z1950 38),Z5806,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2708 113),(R Z7372 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,(R Z4062 u22 22),Z244,Z244⟩,⟨(R u87 Z1184 87),(R Z5158 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2176,(R (R Z6708 u64 64) u128 128),Z2176,Z2176⟩,⟨(R Z2865 u64 64),(R (R Z7560 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4254 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1425,Z5302,Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6893,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z773,Z4656,Z773,Z773⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5490 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7185 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,Z5050,Z1038,Z1038⟩,⟨Z2025,Z5862,Z2025,Z2025⟩,⟨Z2769,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z309 8),(R Z4128 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u8 Z1218 8),(R Z5185 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2216 43),Z6750,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),(R Z7643 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z592,(R Z4333 u22 22),Z592,Z592⟩,⟨(R u93 Z1513 93),(R Z5342 u90 90),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2332 45),Z6940,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7837,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4732,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5612 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),Z7242,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1125,(R Z5078 u78 78),Z1125,Z1125⟩,⟨Z2055,(R Z6240 u16 16),Z2055,Z2055⟩,⟨(R Z2809 u23 23),Z7438,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4170 u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1254,(R Z5215 u22 22),Z1254,Z1254⟩,⟨(R u107 Z2237 107),(R Z6784 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2968 u60 60),Z7679,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z614,(R Z4450 u90 90),Z614,Z614⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5386,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7010,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z959 u23 23),Z4927,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1856,(R Z5641 u90 90),Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3572⟩⟩,⟨⟨⟨Z187,Z3876,Z187,Z187⟩,⟨Z1141,(R (R Z5101 u22 22) u78 78),Z1141,Z1141⟩,⟨Z2081,(R (R Z6492 u64 64) u128 128),Z2081,Z2081⟩,⟨(R u87 Z2832 87),(R (R Z7482 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z471,(R Z4202 u90 90),Z471,Z471⟩,⟨(R u27 Z1365 27),Z5271,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2273 107),(R Z6839 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7734 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4570,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5439 u22 22) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2486 u128 128),Z7112,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3357⟩,⟨⟨Z1000,(R Z4959 u22 22),Z1000,Z1000⟩,⟨Z1879,Z5770,Z1879,Z1879⟩,⟨(R u124 Z2665 124),(R (R Z7334 u16 16) u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35923 ok35923)
