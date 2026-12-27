import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s33585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 6936804525309719674918) (lf 57349)) (node (lf 8560118009301034123400) (lf 109959216431128) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691421881) (lf 9371864829330008408128) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397716005191888) (lf 1062930883167813644) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 2885787659) (lf 3408249) (lf 6936777509209513541680) (lf 2885787659)) (node (lf 61026049810447) (lf 7379562407478526738462) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455598217) (lf 140752454844436) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 1044938474622779404) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14295408773) (lf 918828887084204067) (lf 140753864376370) (lf 14295408773)) (node (lf 4094107685) (lf 8265060171711282511912) (lf 4094107685) (lf 4094107685)) (node (lf 5436465229) (lf 846751500762972168) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260282928) (lf 1153029266276384782) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1026915284316102818) (lf 819741997224149016) (lf 1153035866970128452) (lf 1026915284316102818)) (node (lf 4228358195) (lf 9371765740242601426990) (lf 4228358195) (lf 4228358195)) (node (lf 9076798002143725928598) (lf 8560081958509419560968) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445881521099734106334) (lf 8560054952304818077732) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3375433) (lf 1153049059096592422) (lf 1335443)) (node (lf 33538393350187) (lf 116556554731544) (lf 33538393350187) (lf 33538393350187)) (node (lf 565315) (lf 7822338331533634011208) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 140748494503948) (lf 1892547) (lf 1892547))) (node (node (lf 5301854223) (lf 3383707) (lf 8560136023695180660784) (lf 5301854223)) (node (lf 131403384971431) (lf 8265060166213724373022) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893214411) (lf 1004403883784994864) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 134154377887756) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269787) (lf 918841539252813888) (lf 1098992670636376120) (lf 1269787)) (node (lf 105015777091763) (lf 7527055302971760164908) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 8559928836122088685576) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443539668) (lf 1098968478964285460) (lf 16443539668) (lf 16443539668))) (node (node (lf 8486322024707362447522) (lf 927833887449874456) (lf 8781713156148537688168) (lf 8486322024707362447522)) (node (lf 8389107757) (lf 927837188803641390) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 8781478916191355863048) (lf 778333) (lf 778333)) (node (lf 3227907) (lf 6936777502612443775012) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 6936804527508742930474) (lf 13221666949)) (node (lf 59927477723173) (lf 8264898036627138740254) (lf 59927477723173) (lf 59927477723173)) (node (lf 125908377247941) (lf 112158508515404) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1071950177184858124) (lf 15906709733) (lf 15906709733))) (node (node (lf 122893) (lf 105557613084696) (lf 1153035865627951152) (lf 122893)) (node (lf 3288719401) (lf 1144001175227432990) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323595) (lf 846777890585935928) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307833036972) (lf 7674593210272011567118) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 4228112399) (lf 109964250021960) (lf 7674728343549600366652) (lf 4228112399)) (node (lf 9076653869361651925158) (lf 7379562415175108132908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544200349672429731860) (lf 6936714436824497684488) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1693419988264484920) (lf 6936804515414115024916) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 57727649128485) (lf 1144008871808172056) (lf 57727649128485) (lf 57727649128485)) (node (lf 4228309023) (lf 864791192066850870) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 8560172030501967134728) (lf 1728715) (lf 1728715)) (node (lf 3473689) (lf 8707709969688055742500) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3490145) (lf 8707718980185845383210) (lf 1122313)) (node (lf 1062946280693907620) (lf 7084333437505344225310) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 40136939708425) (lf 950352988990685192) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 936846584397053964) (lf 15638257831) (lf 15638257831))) (node (node (lf 663561) (lf 900827138461597726) (lf 7010609522600271380530) (lf 663561)) (node (lf 105564995944616) (lf 8264961092519480180776) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912858300615) (lf 1062977069569114216) (lf 114912858300615) (lf 114912858300615)) (node (lf 1076488969238724782) (lf 1098975075631497230) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6510092313) (lf 116561319755860) (lf 1153051259596275772) (lf 6510092313)) (node (lf 4362543145) (lf 8265096202707324796972) (lf 4362543145) (lf 4362543145)) (node (lf 974919) (lf 8707610875103090622472) (lf 974919) (lf 974919)) (node (lf 14020088513050138345532) (lf 6272640672762163413028) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 128105521160359) (lf 1008906378532012056) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551833759) (lf 1008906380411404342) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843421) (lf 747675606019325964) (lf 1843421) (lf 1843421)) (node (lf 3195179) (lf 8781695104366632828964) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 1153022670817132582) (lf 1106053)) (node (lf 25841543503883) (lf 954875276826345496) (lf 25841543503883) (lf 25841543503883)) (node (lf 141300197744825) (lf 9371873836529263165504) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564909264) (lf 765702099425329164) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10403045515) (lf 3506553) (lf 1153019372953288752) (lf 10403045515)) (node (lf 97318524510375) (lf 8265006123018195828766) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668971721) (lf 950362886474530852) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541313192) (lf 140750105313292) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3691192343) (lf 1144008874291871788) (lf 8560136028093227171896) (lf 3691192343)) (node (lf 1387141674337452068) (lf 8265069178910537269288) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 6510223439) (lf 1044909887320064008) (lf 6510223439) (lf 6510223439)) (node (lf 13651140118578511626290) (lf 1098992667817803790) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 88858040197222780681601030) (lf 927828389891653656) (lf 1153051260133146692) (lf 88858040197222780681601030)) (node (lf 4094058523) (lf 9371810776238875213870) (lf 4094058523) (lf 4094058523)) (node (lf 8120901717) (lf 1153018270757289992) (lf 8120901717) (lf 8120901717)) (node (lf 9408965512754617893054) (lf 1153014974101405732) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3490121) (lf 7231916403891613597738) (lf 872488965)) (node (lf 24741897609229) (lf 1144037459110920216) (lf 24741897609229) (lf 24741897609229)) (node (lf 1613893) (lf 8265069196502723313736) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 846767993437601804) (lf 1925283) (lf 1925283))) (node (node (lf 113810124955787) (lf 3506559) (lf 1153024870511509552) (lf 113810124955787)) (node (lf 105015105872015) (lf 8265069173412979130398) (lf 105015105872015) (lf 105015105872015)) (node (lf 8634004080183119200394) (lf 1004417077924724784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1071986461069115404) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269899) (lf 1008913531800387648) (lf 1153049060304551992) (lf 1269899)) (node (lf 105015777091751) (lf 783720901215895596) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329751244) (lf 1152999579059339272) (lf 123159329751244) (lf 123159329751244)) (node (lf 8121147495) (lf 6789167512429386874900) (lf 8121147495) (lf 8121147495))) (node (node (lf 1384489) (lf 92367298560024) (lf 1153052362060709992) (lf 1384489)) (node (lf 12953559213) (lf 954858786836348974) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 7231970428395444469768) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 1153019372147982372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 8707691958588081111082) (lf 4764803079)) (node (lf 97318390292645) (lf 6420241643651337650206) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 1008919574550937678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 828759092217905164) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288457225) (lf 113262784528408) (lf 8781713125362212110384) (lf 3288457225)) (node (lf 3288703017) (lf 774711502937882664) (lf 3288703017) (lf 3288703017)) (node (lf 130306960662733) (lf 134154580066360) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735119) (lf 6936741461720796839950) (lf 8523735119) (lf 8523735119))) (node (node (lf 999903581552459926) (lf 954875284275494988) (lf 1153029269363392572) (lf 999903581552459926)) (node (lf 9076653868811560468630) (lf 8265006130714777223212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 8560027915313891016712) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693419987324829752) (lf 7010609506107596963860) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 31339370061833) (lf 918829986595848216) (lf 31339370061833) (lf 31339370061833)) (node (lf 8523341855) (lf 900819989085880374) (lf 8523341855) (lf 8523341855)) (node (lf 1663131) (lf 8781587002582412951560) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 7674701308757696561188) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 8707746001783609655338) (lf 4899282953)) (node (lf 1433647) (lf 783713204634501150) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 116009482878988) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 846777889042399244) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 1008895937332641822) (lf 1153024870645727282) (lf 3422724115)) (node (lf 417811) (lf 7379562412976084877352) (lf 417811) (lf 417811)) (node (lf 131405666967695) (lf 134156257165395) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976937) (lf 8707691943194918322190) (lf 7449976937) (lf 7449976937))) (node (node (lf 352291) (lf 123158389522528) (lf 8560172060188781084734) (lf 352291)) (node (lf 8120639529) (lf 1008900882584829996) (lf 8120639529) (lf 8120639529)) (node (lf 1777875) (lf 6789167505832317108232) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902398014) (lf 7010510435711887654948) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104984289445) (lf 900825483422728216) (lf 128104984289445) (lf 128104984289445)) (node (lf 1144019871287656606) (lf 1144014369366966326) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 794719) (lf 846754799297871884) (lf 794719) (lf 794719)) (node (lf 3457325) (lf 1153051257985663012) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1153024869840420902) (lf 1597573)) (node (lf 129204361732267) (lf 1144026463994478616) (lf 129204361732267) (lf 129204361732267)) (node (lf 141300197728433) (lf 9371900858127027437632) (lf 141300197728433) (lf 141300197728433)) (node (lf 106994141370981130044981282) (lf 846766893925957644) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3375485) (lf 8560118009296671146032) (lf 13624500363)) (node (lf 105015240155303) (lf 7527172388865490616350) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443769540) (lf 140751649669156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 1071961172301299724) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546503) (lf 864791194952532022) (lf 8560145035292481929272) (lf 10671546503)) (node (lf 1499191) (lf 8265096200508301541416) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 6051171642093026263048) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 1099005861957533710) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811120685952352403462) (lf 86869740339224) (lf 8781695128555888640080) (lf 88859811120685952352403462)) (node (lf 11585104751533025017882) (lf 900815591039369262) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 6510288921) (lf 8560090965708674318344) (lf 6510288921) (lf 6510288921)) (node (lf 141304291655872) (lf 7010555471708161441828) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 1153018273038991402) (lf 2483134469)) (node (lf 59926403964941) (lf 6346436652957855711262) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681115941660810297348) (lf 1144024264971616328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 792726996127137804) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113811198697607) (lf 94560953065496) (lf 7674728336952530599984) (lf 113811198697607)) (node (lf 7010555477762724118670) (lf 954849990474891294) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 134154580000816) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 17181868044) (lf 8389500973) (lf 8389500973))) (node (node (lf 14832607381) (lf 107215269625920) (lf 1099009163311038520) (lf 14832607381)) (node (lf 135802102669479) (lf 7379517379178834346028) (lf 135802102669479) (lf 135802102669479)) (node (lf 942163) (lf 7674512142180183867400) (lf 942163) (lf 942163)) (node (lf 7986798647) (lf 6567833605142233874452) (lf 7986798647) (lf 7986798647))) (node (node (lf 57727112241189) (lf 864785690750451736) (lf 140753864867950) (lf 57727112241189)) (node (lf 4362592303) (lf 9371954891426951331886) (lf 4362592303) (lf 4362592303)) (node (lf 104576584825608356753915930) (lf 1098981672298709000) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326217) (lf 8560118002699601379364) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 7231970447087142141994) (lf 11208302727)) (node (lf 130303739125925) (lf 7527046288075924013086) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893181639) (lf 9371954912317672259668) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 936845484885409804) (lf 16443547813) (lf 16443547813))) (node (node (lf 5436219407) (lf 8053350424) (lf 1153052358302613552) (lf 5436219407)) (node (lf 532529) (lf 7084333443002902364200) (lf 532529) (lf 532529)) (node (lf 1062963875027697860) (lf 140751649865788) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773485263) (lf 1153014972625010702) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 253977) (lf 112163273277516) (lf 1098992670904811580) (lf 253977)) (node (lf 3825655833) (lf 900814491527741484) (lf 3825655833) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 6272640657369000624136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1040507) (lf 1098982772615659540) (lf 1040507) (lf 1040507))) (node (node (lf 97318121824421) (lf 95665565057048) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691372719) (lf 918834387595395126) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321749) (lf 8781695088973470040072) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 1153025969217847332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261111941) (lf 3408241) (lf 1153035865225297962) (lf 110512261111941)) (node (lf 34637904994343) (lf 7379517371482252951582) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135754527527676485861384) (lf 116010288283660) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258185) (lf 1044936275599491084) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013723795) (lf 107212987891742) (lf 1153025970157371442) (lf 12013723795)) (node (lf 1089971177395601554) (lf 9371810772940340330536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125297862) (lf 17181868255) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449944113) (lf 7674692289463813898254) (lf 7449944113) (lf 7449944113))) (node (node (lf 1400995) (lf 123158389555296) (lf 8781587032269226901566) (lf 1400995)) (node (lf 66524816023577) (lf 1144008871808827436) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777815) (lf 8560054936911655288840) (lf 1777815) (lf 1777815)) (node (lf 141304358985975) (lf 8781397866791225835556) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 101716705222793) (lf 1008911876090232856) (lf 101716705222793) (lf 101716705222793)) (node (lf 35738356260921) (lf 900825486644019264) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843423) (lf 1062927584632881164) (lf 1843423) (lf 1843423)) (node (lf 3375413) (lf 6789167522324991524902) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 8707800042780114944038) (lf 1597575)) (node (lf 1053936882281627786) (lf 113258019799064) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1153027620231151800) (lf 105561438748736) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 1044925280483049484) (lf 1876163) (lf 1876163))) (node (node (lf 5167751181) (lf 3473789) (lf 1153022671488221232) (lf 5167751181)) (node (lf 131404458762415) (lf 900806794946347038) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443769480) (lf 1004399485335765034) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 140750642249740) (lf 16040960235) (lf 16040960235))) (node (node (lf 3825410069) (lf 1008906383028650038) (lf 8707746009480191049784) (lf 3825410069)) (node (lf 34638307680295) (lf 1144006672785539112) (lf 34638307680295) (lf 34638307680295)) (node (lf 663625) (lf 6789041405042750504968) (lf 663625) (lf 663625)) (node (lf 16443654372) (lf 140753864081422) (lf 16443654372) (lf 16443654372))) (node (node (lf 100616656707719) (lf 819747494782369816) (lf 1099008065410007120) (lf 100616656707719)) (node (lf 532541) (lf 918829989817319470) (lf 532541) (lf 532541)) (node (lf 15101272277) (lf 7010591485112017682440) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 8707655926492527198244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 8560090984400371990570) (lf 10000343173)) (node (lf 33538393350157) (lf 7379454321087469649950) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713432342661) (lf 954875279510765644) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 855777391849848844) (lf 7047258149) (lf 7047258149))) (node (node (lf 927837190347636870) (lf 100066497314840) (lf 8560226095687728234544) (lf 927837190347636870)) (node (lf 8781505959783715618958) (lf 1008893186271871006) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 134154580017202) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 8560027918612425900046) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14765490330) (lf 927851487487967304) (lf 7674701321951836094524) (lf 14765490330)) (node (lf 135801968418983) (lf 8264961094718503436332) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728659) (lf 6272631650169745866760) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 1153018271562596372) (lf 17114783927) (lf 17114783927))) (node (node (lf 57728185999399) (lf 954857684640038936) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356146207) (lf 7379562420672666271798) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056413) (lf 8560145008904202862600) (lf 2056413) (lf 2056413)) (node (lf 3326221) (lf 7010609514903689986084) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 8781496949281563050026) (lf 13355835527)) (node (lf 130304812916909) (lf 774706005379743774) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893165191) (lf 123153624793184) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 134152230141964) (lf 6912794663) (lf 6912794663))) (node (node (lf 401421) (lf 13087244312) (lf 7674674294856513683506) (lf 401421)) (node (lf 106114751766697) (lf 783718702461075496) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929465414) (lf 134154580164676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407143362735) (lf 7674638246268285353998) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 794655) (lf 1008919579315667022) (lf 1099005865044541500) (lf 794655)) (node (lf 66524816023607) (lf 9371864818334892130348) (lf 66524816023607) (lf 66524816023607)) (node (lf 729159) (lf 6936723444023752441864) (lf 729159) (lf 729159)) (node (lf 1711436586065690716) (lf 1099008061383475220) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 101716705222823) (lf 900819985864507416) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200686117039) (lf 954863184614424630) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369941) (lf 1153051256106614792) (lf 8389369941) (lf 8389369941)) (node (lf 3227943) (lf 8781587017975575740452) (lf 3227943) (lf 3227943)))) (node (node (node (lf 109962438189190) (lf 3506545) (lf 1153051258388316202) (lf 109962438189190)) (node (lf 34637770743847) (lf 8264961087021922041886) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107132035271) (lf 17181597708) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 140749836845068) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5704425491) (lf 1144021518340046878) (lf 1153035865762168882) (lf 5704425491)) (node (lf 3825623061) (lf 900812292504485928) (lf 3825623061) (lf 3825623061)) (node (lf 8781650092016033906830) (lf 747672307484426248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315529777) (lf 7674701296663068655630) (lf 7315529777) (lf 7315529777))) (node (node (lf 88255274378863047984037892) (lf 139651063988344) (lf 1153051259730493502) (lf 88255274378863047984037892)) (node (lf 12886417590) (lf 7822239238048180518958) (lf 12886417590) (lf 12886417590)) (node (lf 1827015) (lf 6936768480020026228744) (lf 1827015) (lf 1827015)) (node (lf 141304358953151) (lf 6789167521225479897124) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6789194545579406164104) (lf 918844280247222296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4362575929) (lf 7822338327135587500096) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 765693303332175884) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 7674638259462424887334) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 7674674288259443916838) (lf 90117)) (node (lf 8560118009301034107016) (lf 109959484866584) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691421873) (lf 7822347334334842257472) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976714764496) (lf 134150350864396) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2885804043) (lf 3424633) (lf 7674647272159237783600) (lf 2885804043)) (node (lf 61027123585063) (lf 7527136360068471586846) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107668906181) (lf 1004396186398179364) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541542568) (lf 1062952873400696844) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 116558232961156) (lf 918828892922937388) (lf 7010609525898806263864) (lf 116558232961156)) (node (lf 4094107669) (lf 918826691014000680) (lf 4094107669) (lf 4094107669)) (node (lf 5436465225) (lf 855758700151930888) (lf 5436465225) (lf 5436465225)) (node (lf 1657385142991847472) (lf 8560226076996030562318) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 8412490009117514285188) (lf 864777994168942616) (lf 1099005865581412420) (lf 8412490009117514285188)) (node (lf 4228358187) (lf 7379562416274619760686) (lf 4228358187) (lf 4228358187)) (node (lf 1777753) (lf 8707655911099364409352) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 8707628904894762926116) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597587) (lf 3408201) (lf 6567833617236861780010) (lf 1597587)) (node (lf 26941055131661) (lf 1144030862041055256) (lf 26941055131661) (lf 26941055131661)) (node (lf 1614019) (lf 8265060189303468556360) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 765703198936973324) (lf 1892515) (lf 1892515))) (node (node (lf 5301985295) (lf 3408255) (lf 8707709976285125509168) (lf 5301985295)) (node (lf 105015105904783) (lf 918821193455861790) (lf 105015105904783) (lf 105015105904783)) (node (lf 15772262603) (lf 846773492539424816) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 140751447654412) (lf 16040943819) (lf 16040943819))) (node (node (lf 253979) (lf 927848738507571264) (lf 1153035866164822072) (lf 253979)) (node (lf 101717107957927) (lf 7600842279266732589100) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 8707502788712033533960) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 1153011674492731412) (lf 2023543) (lf 2023543))) (node (node (lf 8486285992611741450374) (lf 954855485616750616) (lf 1099008067020619880) (lf 8486285992611741450374)) (node (lf 8389140541) (lf 927837189072076846) (lf 8389140541) (lf 8389140541)) (node (lf 761939) (lf 1098979473275420680) (lf 761939) (lf 761939)) (node (lf 3252619) (lf 7674647265562168016932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 7231952432688632627242) (lf 13221798021)) (node (lf 59926403915789) (lf 756691606870229022) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 1144026463994839116) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 134151827439628) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288457229) (lf 107215269134360) (lf 8707908134668730171440) (lf 3288457229)) (node (lf 3288719401) (lf 6715389554328785485864) (lf 3288719401) (lf 3288719401)) (node (lf 130305886871749) (lf 1062950674377629752) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 8560036925811680657422) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86441664369572064459407374) (lf 1144024269602144328) (lf 8560172059089269456956) (lf 86441664369572064459407374)) (node (lf 9076653869361651925142) (lf 7527136367765052981292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544182333624451366932) (lf 7010501413119470108680) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1693419988264353848) (lf 8707691946493453205524) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 31338833158153) (lf 819750793317302296) (lf 31338833158153) (lf 31338833158153)) (node (lf 8523341879) (lf 864791192335286326) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 1153029265873731592) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 8781496945983028166692) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899020807) (lf 3514795) (lf 1098982774092054570) (lf 4899020807)) (node (lf 1062952877965025450) (lf 7379481342685233922078) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 57729259986953) (lf 950373879711924232) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1062947375842476044) (lf 16577847527) (lf 16577847527))) (node (node (lf 5436219401) (lf 918841536971112478) (lf 7674692309255023198258) (lf 5436219401)) (node (lf 450611) (lf 819747499211669544) (lf 450611) (lf 450611)) (node (lf 114912858300559) (lf 1071984268823871592) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696787118) (lf 1153018271159943182) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 794689) (lf 116561319788628) (lf 1153052359107919932) (lf 794689)) (node (lf 4362543129) (lf 954857687056285740) (lf 4362543129) (lf 4362543129)) (node (lf 581655) (lf 8781397851398063046664) (lf 581655) (lf 581655)) (node (lf 1711436585126035516) (lf 6494001601647080685604) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 128104447402121) (lf 100063611633688) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551768223) (lf 9371954895824997842998) (lf 140200551768223) (lf 140200551768223)) (node (lf 14832804045) (lf 765690004797243404) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 1153049058962374692) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 8560136018197622521894) (lf 1138821)) (node (lf 58827026571307) (lf 1008918473160097816) (lf 58827026571307) (lf 58827026571307)) (node (lf 141300197744817) (lf 8265096213702441074752) (lf 141300197744817) (lf 141300197744817)) (node (lf 876645) (lf 792723697592205324) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3539321) (lf 6936804530807277813808) (lf 11476787339)) (node (lf 105015240155307) (lf 864777997927317534) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311039013001) (lf 1062965521542905892) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108407095464) (lf 936853181466918924) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3691241495) (lf 864786796906020910) (lf 8707709980683172020280) (lf 3691241495)) (node (lf 1387141674337452052) (lf 927833890268758056) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 663631) (lf 1062924286097981448) (lf 663631) (lf 663631)) (node (lf 16577896691) (lf 1153035863346249742) (lf 16577896691) (lf 16577896691))) (node (node (lf 88859811120685952419553314) (lf 954849988058529816) (lf 1153052359644790852) (lf 88859811120685952419553314)) (node (lf 4228276267) (lf 7527172397661583638574) (lf 4228276267) (lf 4228276267)) (node (lf 5973385241) (lf 6789203534629336137736) (lf 5973385241) (lf 5973385241)) (node (lf 141304358772929) (lf 6567833613938326896676) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 7674638261661448142890) (lf 1409359877)) (node (lf 59926403964965) (lf 8322482200) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734412161093) (lf 9371900862525073948744) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 936839987327189004) (lf 1990851) (lf 1990851))) (node (node (lf 113811198697611) (lf 3539327) (lf 8707718983484380266544) (lf 113811198697611)) (node (lf 131404458746023) (lf 927828392710619166) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 1044951123838697520) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 134156257165324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671579283) (lf 105564055994432) (lf 8781713129760258621496) (lf 10671579283)) (node (lf 105015777091735) (lf 783720901484331052) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159329751240) (lf 6272559592575707807752) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147447) (lf 7231889370199221420052) (lf 8121147447) (lf 8121147447))) (node (node (lf 26940786663461) (lf 1144006672784883736) (lf 140753864818792) (lf 26940786663461)) (node (lf 12886450348) (lf 9371900848231422787630) (lf 12886450348) (lf 12886450348)) (node (lf 680011) (lf 7674692286165279014920) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 6936804524210208047140) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 1098979475557122090) (lf 2617368583)) (node (lf 103915728511147) (lf 6715389548831227346974) (lf 103915728511147) (lf 103915728511147)) (node (lf 8412670170696942895236) (lf 9371954909019137376334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 846773490995822604) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435940873) (lf 116561319460888) (lf 1099008063262523440) (lf 5435940873)) (node (lf 401453) (lf 774711503206318120) (lf 401453) (lf 401453)) (node (lf 130306960629957) (lf 140751649833016) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735087) (lf 7674611224670521081870) (lf 8523735087) (lf 8523735087))) (node (node (lf 999903581552459918) (lf 1008918477656555596) (lf 8560226102284798001212) (lf 999903581552459918)) (node (lf 1515577) (lf 864785694508711980) (lf 1515577) (lf 1515577)) (node (lf 134705007206549) (lf 8707601867903835865096) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 8707709960891962720276) (lf 2056315) (lf 2056315))) (node (node (lf 57728186064937) (lf 927837185984806936) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823216672815) (lf 900819989354315830) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056347) (lf 1098992667415150600) (lf 2056347) (lf 2056347)) (node (lf 3178789) (lf 8560145024297365651492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 1098986072626987050) (lf 40134926082057)) (node (lf 26941189349415) (lf 783713204902936606) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 122606552645644) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 855785088431357964) (lf 15503777959) (lf 15503777959))) (node (node (lf 82814444134824463330082835) (lf 1008893184392585246) (lf 7674701316454277955634) (lf 82814444134824463330082835)) (node (lf 133602945163411) (lf 8265006128515753967656) (lf 133602945163411) (lf 133602945163411)) (node (lf 113813078204559) (lf 134156258009196) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976913) (lf 8781478919489890746382) (lf 7449976913) (lf 7449976913))) (node (node (lf 417827) (lf 123153624596515) (lf 8707746012778725933118) (lf 417827)) (node (lf 8120639513) (lf 1008900882853265452) (lf 8120639513) (lf 8120639513)) (node (lf 1827033) (lf 6936741458422261956616) (lf 1827033) (lf 1827033)) (node (lf 14093884496544365527102) (lf 7674593222366639472676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101716168319113) (lf 918839882200645656) (lf 101716168319113) (lf 101716168319113)) (node (lf 1144019871287591070) (lf 7600959383852160712768) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 778319) (lf 855761998686830604) (lf 778319) (lf 778319)) (node (lf 3506477) (lf 1153052357497307172) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 8560145025396877279270) (lf 1138823)) (node (lf 783720904639398026) (lf 954876376337989656) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 141300197695665) (lf 1008911877701107776) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 855774093314916364) (lf 1892581) (lf 1892581))) (node (node (lf 909820593553129611) (lf 3391869) (lf 8707691961886615994416) (lf 909820593553129611)) (node (lf 97318524477583) (lf 7600959365160463040542) (lf 97318524477583) (lf 97318524477583)) (node (lf 7969930299079227113608) (lf 140752454975524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 140750239547404) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282224791) (lf 878307492667850806) (lf 8707718987882426777656) (lf 12282224791)) (node (lf 34638441930803) (lf 1008898683561574440) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510223437) (lf 6124958618387998687240) (lf 6510223437) (lf 6510223437)) (node (lf 16846315699) (lf 8781713106670514438158) (lf 16846315699) (lf 16846315699))) (node (node (lf 100617059377319) (lf 1144001175226662936) (lf 1099005866386718800) (lf 100617059377319)) (node (lf 11585104751533024952346) (lf 900815591307804718) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 8120901705) (lf 1098976174740488200) (lf 8120901705) (lf 8120901705)) (node (lf 141304291655872) (lf 7231916400593078714404) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 6936777505910978658346) (lf 4630618117)) (node (lf 33538393350181) (lf 6420223629252828135454) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115943859833552900) (lf 8265069198701746569292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 801734195516096524) (lf 1876069) (lf 1876069))) (node (node (lf 113811198828687) (lf 94568939094040) (lf 8560172052492199690288) (lf 113811198828687)) (node (lf 8781505959783715651750) (lf 954849990743326750) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 140751649767472) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 6493992582353198022670) (lf 7315497005) (lf 7315497005))) (node (node (lf 12617728148) (lf 1144019869408149568) (lf 1153052358839484472) (lf 12617728148)) (node (lf 105015642841255) (lf 7527091331768779194412) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 8707529810309797806088) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 6789194534027151147028) (lf 17114783987) (lf 17114783987))) (node (node (lf 26940786663433) (lf 900814488306286616) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592287) (lf 95665834098734) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 1153024867827154952) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 8707691955289546227748) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 7674692304856976687146) (lf 13355786375)) (node (lf 130304812884139) (lf 7600833264370896437278) (lf 130304812884139) (lf 130304812884139)) (node (lf 15503794375) (lf 116556555026516) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1044931877552914444) (lf 15369543845) (lf 15369543845))) (node (node (lf 106505) (lf 8053612568) (lf 140753864359984) (lf 106505)) (node (lf 97318524526761) (lf 7822203205952626606120) (lf 97318524526761) (lf 97318524526761)) (node (lf 1062970472298815690) (lf 140752455172156) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203773485231) (lf 6936768483318561112078) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4362330137) (lf 1144026468625399884) (lf 1153035866433257532) (lf 4362330137)) (node (lf 8120639543) (lf 9371846803936382615596) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406036) (lf 6494001586253917896712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816755) (lf 1153025968144105492) (lf 17114816755) (lf 17114816755))) (node (node (lf 101716168335525) (lf 95665833492504) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691372703) (lf 918834387863830582) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 1099005861554880520) (lf 6510321741) (lf 6510321741)) (node (lf 3326245) (lf 7674728330355460833316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92368171745412) (lf 3441009) (lf 8707908131370195288106) (lf 92368171745412)) (node (lf 26941189316623) (lf 7527091324072197799966) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 116010825220108) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032777) (lf 1062950674377408524) (lf 8121032777) (lf 8121032777))) (node (node (lf 12013756563) (lf 89620801880094) (lf 1098986073163857970) (lf 12013756563)) (node (lf 133052920774802) (lf 7527172394363048755240) (lf 133052920774802) (lf 133052920774802)) (node (lf 8191291231262545068174) (lf 639585914816921608) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449747505) (lf 8560136005003482988558) (lf 7449747505) (lf 7449747505))) (node (node (lf 1466531) (lf 1144037461594194016) (lf 1153035866567475262) (lf 1466531)) (node (lf 66524279021593) (lf 7084369475098456277038) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728711) (lf 8707628889501600137224) (lf 1728711) (lf 1728711)) (node (lf 141304358985967) (lf 1153012775078117412) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 128105521225897) (lf 105561169854488) (lf 128105521225897) (lf 128105521225897)) (node (lf 4362592317) (lf 900825486912454720) (lf 4362592317) (lf 4362592317)) (node (lf 1827023) (lf 1071934784021839884) (lf 1827023) (lf 1827023)) (node (lf 3391797) (lf 6936741474914936373286) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 8781587019075087368230) (lf 1204363)) (node (lf 1053937981793255562) (lf 1144027563506122776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1153027620231151792) (lf 1144019866925072448) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 1062939679260966924) (lf 1876131) (lf 1876131))) (node (node (lf 9887797121270128132100) (lf 3506557) (lf 7010609521500759752752) (lf 9887797121270128132100)) (node (lf 131403519221903) (lf 900806795214782494) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443753096) (lf 140752455024682) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 1044949469739221004) (lf 16846266603) (lf 16846266603))) (node (node (lf 31337759285257) (lf 1008913531129298998) (lf 1153029269094957112) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 1144006672785571880) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794705) (lf 6936615357632695353352) (lf 794705) (lf 794705)) (node (lf 16443654356) (lf 6272631656766815633428) (lf 16443654356) (lf 16443654356))) (node (node (lf 127005875314855) (lf 864783491727163416) (lf 1153051260938453072) (lf 127005875314855)) (node (lf 8389140541) (lf 9371864819434403758126) (lf 8389140541) (lf 8389140541)) (node (lf 14564368585) (lf 7674674271766769500168) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 8781442902787499622436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 8707664936990316838954) (lf 11074084997)) (node (lf 59927477755949) (lf 7527028273677414498334) (lf 59927477755949) (lf 59927477755949)) (node (lf 125908377215173) (lf 9371900864724097204300) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 936842186350477324) (lf 7315693637) (lf 7315693637))) (node (node (lf 927837191354310794) (lf 107214597963800) (lf 8707800048277673082928) (lf 927837191354310794)) (node (lf 8781505959233624260750) (lf 9371954882630858309662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 134152364744754) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833233612) (lf 8781388847497343172622) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 120958896783508) (lf 954873085252239432) (lf 8707718990081450033212) (lf 120958896783508)) (node (lf 105015642742935) (lf 819749698234925100) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 8707664924895688933396) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241161) (lf 1008900880973791256) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823350956079) (lf 7527136373262611120182) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810587) (lf 8707718961494147710984) (lf 1810587) (lf 1810587)) (node (lf 3391763) (lf 7231970443788607258660) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 1098981674580410410) (lf 11208417415)) (node (lf 130304812884133) (lf 774706005648179230) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486430125394151096454) (lf 1144037459111116896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 140749299908620) (lf 16040927463) (lf 16040927463))) (node (node (lf 663565) (lf 139651063988248) (lf 8707691962986127622194) (lf 663565)) (node (lf 97318457409704) (lf 9371729708147047514152) (lf 97318457409704) (lf 97318457409704)) (node (lf 100948774286038799349235726) (lf 140751649931332) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773255855) (lf 8560081961807954444302) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6510092319) (lf 113262784872526) (lf 1153049060572987452) (lf 6510092319)) (node (lf 31339772715033) (lf 927836089292013612) (lf 31339772715033) (lf 31339772715033)) (node (lf 974937) (lf 7010510420318724866056) (lf 974937) (lf 974937)) (node (lf 1711436586065690684) (lf 1153051256911921172) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 97318121824393) (lf 918834384642424856) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200686117023) (lf 954863184882860086) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369933) (lf 1153052355618258952) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 1098992669294198820) (lf 3309863) (lf 3309863)))) (node (node (node (lf 109962438189188) (lf 3359091) (lf 1099009162371514410) (lf 109962438189188)) (node (lf 25841409253391) (lf 819742001653530654) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 17181696012) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 855787287454646284) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5704458261) (lf 900827139132686376) (lf 1153049059901898802) (lf 5704458261)) (node (lf 4094058533) (lf 900812292772921384) (lf 4094058533) (lf 4094058533)) (node (lf 1712209) (lf 765686706262343688) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 8560145012202737745934) (lf 7047094321) (lf 7047094321))) (node (node (lf 95119098552453) (lf 756691601501437976) (lf 1099009163713691710) (lf 95119098552453)) (node (lf 12416630952) (lf 8264961095818015064110) (lf 12416630952) (lf 12416630952)) (node (lf 2023623) (lf 7010555456314998652936) (lf 2023623) (lf 2023623)) (node (lf 141304358887615) (lf 6936741473815424745508) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8560118009301034123428) (lf 927851479636181016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362575921) (lf 8265060184905422045248) (lf 4362575921) (lf 4362575921)) (node (lf 12986944728738600517712) (lf 792714901499052044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 8560081975002093977638) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 8560118003799113007142) (lf 90119)) (node (lf 1400875) (lf 1144024264971190296) (lf 1400875) (lf 1400875)) (node (lf 141300197744829) (lf 8265069192104676802624) (lf 141300197744829) (lf 141300197744829)) (node (lf 1153045214564942040) (lf 140747420631052) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 5033287691) (lf 3449251) (lf 8707664940288851722288) (lf 5033287691)) (node (lf 61026049777679) (lf 7600923336363444011038) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 950356289404665892) (lf 119310502109321) (lf 119310502109321)) (node (lf 1049465172316979368) (lf 1071960072789655564) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 918841537910636588) (lf 7231970454783723536440) (lf 1237015)) (node (lf 3825508373) (lf 918826691282436136) (lf 3825508373) (lf 3825508373)) (node (lf 5436465225) (lf 882780298318807048) (lf 5436465225) (lf 5436465225)) (node (lf 1657384043480219696) (lf 8707800029585975410702) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1026913085091496068) (lf 900806791724777496) (lf 1153049061109858372) (lf 1026913085091496068)) (node (lf 4228358171) (lf 7600923345159537033262) (lf 4228358171) (lf 4228358171)) (node (lf 6510288981) (lf 8781442887394336833544) (lf 6510288981) (lf 6510288981)) (node (lf 9445881521099197104318) (lf 8781415881189735350308) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 6789194546121779052586) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 123153356161048) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630403) (lf 918844283200045128) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 792724797103849484) (lf 1990891) (lf 1990891))) (node (node (lf 25840603750411) (lf 3441023) (lf 8781496952580097933360) (lf 25840603750411)) (node (lf 131404458746027) (lf 918821193724297246) (lf 131404458746027) (lf 131404458746027)) (node (lf 13758980235) (lf 950362887279837232) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1062977062656868364) (lf 16040943787) (lf 16040943787))) (node (node (lf 1302683) (lf 954870336271843392) (lf 8707908139066776682552) (lf 1302683)) (node (lf 101717107957911) (lf 7822203208151649861676) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322191048) (lf 8781289765007005958152) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147507) (lf 1098969578475929620) (lf 8121147507) (lf 8121147507))) (node (node (lf 8486322021408760414342) (lf 1008898681950502936) (lf 1153051262549065832) (lf 8486322021408760414342)) (node (lf 68723839311917) (lf 9371873826633658515502) (lf 68723839311917) (lf 68723839311917)) (node (lf 761931) (lf 1153022668803866632) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 8707664933691781955620) (lf 3293443) (lf 3293443)))) (node (node (node (lf 882795696851320965) (lf 3490133) (lf 7674674290458467172394) (lf 882795696851320965)) (node (lf 59927477723149) (lf 756691607138664478) (lf 59927477723149) (lf 59927477723149)) (node (lf 8412670172896167502018) (lf 1144026463994871884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 140748897206284) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435940877) (lf 109964249595928) (lf 8781695110963702595632) (lf 5435940877)) (node (lf 4362477615) (lf 7084324435803647606824) (lf 4362477615) (lf 4362477615)) (node (lf 121510062301381) (lf 1062965522885083192) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307430383788) (lf 8781397854696597929998) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 105014032031887) (lf 927853686511222860) (lf 8707746011679214305340) (lf 105014032031887)) (node (lf 9076626847213796245654) (lf 7600923344060025405484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 7231862342004387381256) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872496543862660726840) (lf 1098979474080727060) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57728185999397) (lf 864786790262095896) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228243487) (lf 9371810780636921724982) (lf 4228243487) (lf 4228243487)) (node (lf 1728667) (lf 8560226073697495678984) (lf 1728667) (lf 1728667)) (node (lf 3522841) (lf 1098981674177757220) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751668233) (lf 3162467) (lf 1153025969620500522) (lf 2751668233)) (node (lf 1062952877763674276) (lf 7527055295275178770462) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874309) (lf 140751649439752) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 134152364376076) (lf 16040911047) (lf 16040911047))) (node (node (lf 663601) (lf 927848736225869854) (lf 8707709977384637136946) (lf 663601)) (node (lf 3691405331) (lf 819747499480105000) (lf 3691405331) (lf 3691405331)) (node (lf 131405666967751) (lf 140753059340392) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712428351662) (lf 8781451897892126474254) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 303139) (lf 1144030866671910996) (lf 140753864458300) (lf 303139)) (node (lf 8120705081) (lf 954857687324721196) (lf 8120705081) (lf 8120705081)) (node (lf 974871) (lf 1153012773199069192) (lf 974871) (lf 974871)) (node (lf 2089087) (lf 6789149506826970382372) (lf 2089087) (lf 2089087))) (node (node (lf 101716705222821) (lf 100063880069144) (lf 101716705222821) (lf 101716705222821)) (node (lf 864796144030826654) (lf 100063880609846) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810645) (lf 792711602964119564) (lf 1810645) (lf 1810645)) (node (lf 3309867) (lf 8781713118765142343716) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 8707709970787567370278) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 112158239719448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115557171377) (lf 954868682172563520) (lf 106115557171377) (lf 106115557171377)) (node (lf 827459) (lf 801730896981164044) (lf 827459) (lf 827459))) (node (node (lf 13624270987) (lf 3187075) (lf 7010591507102250238000) (lf 13624270987)) (node (lf 97318524510351) (lf 864777998195752990) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035209) (lf 1062972118612672548) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 1044939574134423564) (lf 1925227) (lf 1925227))) (node (node (lf 10671546515) (lf 878307492130979886) (lf 1098981675519934520) (lf 10671546515)) (node (lf 1387139474911428628) (lf 927833890537193512) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 53331750395977) (lf 1071931485486940168) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 8707908115977032499214) (lf 16846332147) (lf 16846332147))) (node (node (lf 88859811084653856798556166) (lf 1008893184392282136) (lf 140753864523844) (lf 88859811084653856798556166)) (node (lf 11584834534455200006170) (lf 7600959373956556062766) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510288969) (lf 6936777487219280986120) (lf 6510288969) (lf 6510288969)) (node (lf 17249059040) (lf 6789194542823244169252) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 8707655929791062081578) (lf 2483101701)) (node (lf 33538124898317) (lf 139646433427480) (lf 33538124898317) (lf 33538124898317)) (node (lf 55531042054213) (lf 9371954905720602493000) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990819) (lf 1062940778772611084) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911367) (lf 89620801110040) (lf 1098982774494707760) (lf 96217938911367)) (node (lf 131403384938639) (lf 927828392979054622) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 1062965522348212272) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 140753326931980) (lf 1941613) (lf 1941613))) (node (node (lf 10671579275) (lf 107215269593152) (lf 1099008063799394360) (lf 10671579275)) (node (lf 135802505339063) (lf 9371729710346070769708) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159329734856) (lf 6789068426640514777096) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986896951) (lf 8707628896098669903892) (lf 7986896951) (lf 7986896951))) (node (node (lf 31338833174565) (lf 783720896249823256) (lf 1153052362329145452) (lf 31338833174565)) (node (lf 1564735) (lf 1008901982096457774) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 8560136001704948105224) (lf 1007691) (lf 1007691)) (node (lf 3547567) (lf 7010591500505180471332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 1153022671085568042) (lf 9597689991)) (node (lf 130304007577771) (lf 7084324430306089467934) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 1008922872817385556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 855780690384781324) (lf 15906676901) (lf 15906676901))) (node (node (lf 401423) (lf 123156241842200) (lf 1153051258790969392) (lf 401423)) (node (lf 4362477609) (lf 9371720700947792756776) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132676) (lf 140752455139384) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 8560054940210190172174) (lf 7449731119) (lf 7449731119))) (node (node (lf 999903581552427150) (lf 1008918479804039244) (lf 8707800054874742849596) (lf 999903581552427150)) (node (lf 4362543159) (lf 864785694777147436) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 8781388844198808289288) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523849851) (lf 1098981673104015380) (lf 8523849851) (lf 8523849851))) (node (node (lf 57727649128457) (lf 954858784151683096) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216672799) (lf 7822338321638029361206) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 1153035862943596552) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195173) (lf 8707718976887310499876) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869319544422404) (lf 3342697) (lf 8560226092389193351210) (lf 79791760605869319544422404)) (node (lf 34637904994347) (lf 9371729702649489375262) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485877828) (lf 116009885581324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 882806686598234124) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 1008913529518686238) (lf 8707718984583891894322) (lf 10134659219)) (node (lf 100067571941522) (lf 864783495485456424) (lf 100067571941522) (lf 100067571941522)) (node (lf 131405532717199) (lf 140753327775852) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449976881) (lf 1153022669206519822) (lf 7449976881) (lf 7449976881))) (node (node (lf 1351843) (lf 123156242071648) (lf 8560226103384309628990) (lf 1351843)) (node (lf 35737953443865) (lf 94566322470956) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777863) (lf 7231889363602151653384) (lf 1777863) (lf 1777863)) (node (lf 14093884494345342271550) (lf 8560036937906308562980) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 128105521160357) (lf 927847081589604376) (lf 128105521160357) (lf 128105521160357)) (node (lf 1144019320927797406) (lf 7822320312737077985344) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1040479) (lf 936826793187459084) (lf 1040479) (lf 1040479)) (node (lf 3457327) (lf 140753864261668) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1153029267886997542) (lf 1204359)) (node (lf 1053937981860438178) (lf 1008919572671741976) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 869299194305118384) (lf 1008911877969543232) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 882795691481792524) (lf 1925349) (lf 1925349))) (node (node (lf 3020005387) (lf 3416479) (lf 8781478938181588418608) (lf 3020005387)) (node (lf 131403519221927) (lf 7822320294045380313118) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 950373881725190182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255266859) (lf 936856480001851404) (lf 8255266859) (lf 8255266859))) (node (node (lf 12282159239) (lf 900827140072210486) (lf 1098982775031578680) (lf 12282159239)) (node (lf 31339772796967) (lf 9371954888128416448552) (lf 31339772796967) (lf 31339772796967)) (node (lf 663629) (lf 6272532570977943535624) (lf 663629) (lf 663629)) (node (lf 9224480056519836713138) (lf 1099008060980822030) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96218610196615) (lf 774711497837576216) (lf 1153049061915164752) (lf 96218610196615)) (node (lf 11585104750432842235930) (lf 9371846805035894243374) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 5973286937) (lf 1153019370268934152) (lf 5973286937) (lf 5973286937)) (node (lf 141304291655872) (lf 7674638258362913259556) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 7010564482205951082538) (lf 2483200005)) (node (lf 26941055082509) (lf 6715371534432717832222) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 8265096220299510841420) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 828755793682972684) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 94562496643096) (lf 8707746005082144538672) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 9371900839435329765406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 140752455073840) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 6936714440123032567822) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14765211796) (lf 1144021520621748288) (lf 140753864425528) (lf 14765211796)) (node (lf 105015642841239) (lf 7600878308063751618604) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 1098959682065825800) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 8707655917696434176020) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727649128487) (lf 918828887084204056) (lf 57727649128487) (lf 57727649128487)) (node (lf 8523358271) (lf 1144009971320422446) (lf 8523358271) (lf 8523358271)) (node (lf 1810643) (lf 7231979435594699227144) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 1098979475154468900) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 8560136020396645777450) (lf 10134610055)) (node (lf 103915728511141) (lf 7822194193255813709854) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512007) (lf 1144030862041350228) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 1062946276330831884) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288440841) (lf 13087211544) (lf 6936804531906789441586) (lf 3288440841)) (node (lf 106114751783085) (lf 8264925063722461151272) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097464516) (lf 950373883335802942) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773452495) (lf 7010555459613533536270) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6509813785) (lf 954876383787122766) (lf 8707908141265799938108) (lf 6509813785)) (node (lf 35737953558569) (lf 8265060173910305767468) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 6567788562548890320904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816747) (lf 1153035863748902932) (lf 17114816747) (lf 17114816747))) (node (node (lf 92919941079177) (lf 1144009971319816216) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200686117047) (lf 9371864823832450269238) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389402717) (lf 1153049057083326472) (lf 8389402717) (lf 8389402717)) (node (lf 3162407) (lf 8560226089090658467876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 109960357789828) (lf 3457393) (lf 1153049059365027882) (lf 109960357789828)) (node (lf 61026184060967) (lf 7600878300367170224158) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 116011093688332) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032745) (lf 1071957873766367244) (lf 8121032745) (lf 8121032745))) (node (node (lf 7748434236364146507923) (lf 107212987924510) (lf 8560226096787239862322) (lf 7748434236364146507923)) (node (lf 4094107699) (lf 7600959370658021179432) (lf 4094107699) (lf 4094107699)) (node (lf 8781650092566125297806) (lf 666607512983797768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726417) (lf 8707709957593427836942) (lf 7315726417) (lf 7315726417))) (node (node (lf 1351717) (lf 1144037463741677664) (lf 1153049060707205182) (lf 1351717)) (node (lf 106115288719529) (lf 7527091332868290822190) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023635) (lf 1153014972222357512) (lf 2023635) (lf 2023635)) (node (lf 141304358985919) (lf 6494019616045590200356) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 128104984289417) (lf 105561438289944) (lf 128104984289417) (lf 128104984289417)) (node (lf 4362592313) (lf 9371846814931498893376) (lf 4362592313) (lf 4362592313)) (node (lf 2089183) (lf 140747017928716) (lf 2089183) (lf 2089183)) (node (lf 3424565) (lf 8560054953404329705510) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 8707908129171172032550) (lf 1335435)) (node (lf 1417261) (lf 1008922871206674456) (lf 1417261) (lf 1417261)) (node (lf 1153027620231119024) (lf 1144019866925105216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925351) (lf 1071946878649925644) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3539325) (lf 7231970450385677025328) (lf 1171471)) (node (lf 105015105904807) (lf 9371846796239801221150) (lf 105015105904807) (lf 105015105904807)) (node (lf 1663051) (lf 1004400585250062384) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1062963868517138444) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825410057) (lf 1144014371850010678) (lf 8560226100085774745656) (lf 3825410057)) (node (lf 93696104730989123407855638) (lf 6715398563727063498796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858317001) (lf 7010402333927667777544) (lf 114912858317001) (lf 114912858317001)) (node (lf 134706416615636) (lf 6493992585651732906004) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 127005875364007) (lf 900812289282998296) (lf 1153052360450097232) (lf 127005875364007)) (node (lf 499757) (lf 7822347324439237607470) (lf 499757) (lf 499757)) (node (lf 15101272265) (lf 8560117987306438590472) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 1098975077107892260) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 1098976177022189610) (lf 13221568645)) (node (lf 59926672416781) (lf 7600815249972386922526) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111478853765) (lf 1008918475039309900) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 1044928579017981964) (lf 7315693605) (lf 7315693605))) (node (node (lf 927837191354310790) (lf 105557411520536) (lf 8781587024572645507120) (lf 927837191354310790)) (node (lf 1450033) (lf 86869741076510) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 140751649783858) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833233580) (lf 1153011674090078222) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14765490324) (lf 1008916280780783688) (lf 1098982775300014140) (lf 14765490324)) (node (lf 135802505322663) (lf 819749698503360556) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544200349672429731908) (lf 6567779555349635563528) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144050111280365750) (lf 1098976175545794580) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 31339370061861) (lf 94566053412888) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823350956063) (lf 7822284278442500816950) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 1153025967338799112) (lf 2056415) (lf 2056415)) (node (lf 3375385) (lf 7674692301558441803812) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 1153024870108856362) (lf 13356032135)) (node (lf 846773498580123812) (lf 9371720695450234617886) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1646665) (lf 1144037459111149664) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 828760191729549324) (lf 16577798375) (lf 16577798375))) (node (node (lf 5436219405) (lf 864780749256523806) (lf 1098979476093993010) (lf 5436219405)) (node (lf 105564995961004) (lf 7084369471799921393704) (lf 105564995961004) (lf 105564995961004)) (node (lf 100949364644900102929465358) (lf 140752455237700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 8707655914397899292686) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 532505) (lf 113262784905294) (lf 8781713131959281877052) (lf 532505)) (node (lf 66524279136297) (lf 927836089560449068) (lf 66524279136297) (lf 66524279136297)) (node (lf 729111) (lf 7674593206973476683784) (lf 729111) (lf 729111)) (node (lf 1711436586065559612) (lf 1153052356423565332) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 128104984289447) (lf 927841584031383576) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015642808479) (lf 9371900852629469298742) (lf 105015642808479) (lf 105015642808479)) (node (lf 15101305045) (lf 140753864032264) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 1153035864822644772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138699) (lf 3252619) (lf 140753864310826) (lf 1138699)) (node (lf 61026049810471) (lf 819742001921966110) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013061) (lf 140751649488910) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608430249) (lf 882808885621522444) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5704425477) (lf 927848736896958504) (lf 1099008063396741170) (lf 5704425477)) (node (lf 4094058517) (lf 9371846801737359360040) (lf 4094058517) (lf 4094058517)) (node (lf 53331750412365) (lf 792708304429219848) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260479568) (lf 1153025967741452302) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 125905692598437) (lf 774706000279355416) (lf 1153052359242137662) (lf 125905692598437)) (node (lf 105565532897448) (lf 819750797746552878) (lf 105565532897448) (lf 105565532897448)) (node (lf 1630359) (lf 7231916385199915925512) (lf 1630359) (lf 1630359)) (node (lf 140204578824383) (lf 7010528450110397169700) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8560081976655523119240) (lf 954873077803057176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4362543153) (lf 918839885153534016) (lf 4362543153) (lf 4362543153)) (node (lf 141302345474257) (lf 828743699054886924) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408183) (lf 1153018272770555942) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 8707691956389057855526) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 927853678659469336) (lf 3154485291) (lf 3154485291)) (node (lf 106115691389105) (lf 927847084408291392) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942032) (lf 747687700647411724) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5033517067) (lf 3473785) (lf 1098976177424842800) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 7822284265248361283614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 1004399484933111844) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 134153035546636) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080579607) (lf 107213927448620) (lf 7674692312553558081592) (lf 2080579607)) (node (lf 4093943829) (lf 9371864816135868874792) (lf 4093943829) (lf 4093943829)) (node (lf 6510223439) (lf 936823494652559368) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 8781587005880947834894) (lf 1990771) (lf 1990771))) (node (node (lf 1026915284114751620) (lf 918821190502694936) (lf 1099008064604700740) (lf 1026915284114751620)) (node (lf 4094058539) (lf 8265006131814288850990) (lf 4094058539) (lf 4094058539)) (node (lf 5973385289) (lf 1098975075228844040) (lf 5973385289) (lf 5973385289)) (node (lf 9445881518900173848766) (lf 1098971778572959780) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1089541) (lf 3457353) (lf 6936768498711723900970) (lf 1089541)) (node (lf 33538124898341) (lf 123153624596504) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663171) (lf 918844283468480584) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 828753594659684364) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911371) (lf 3473791) (lf 1098981674983063600) (lf 96217938911371)) (node (lf 131403384971407) (lf 9371864810638310735902) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893197963) (lf 846773493344731184) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 140753058463756) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269907) (lf 1008911880586788928) (lf 1099005864776106040) (lf 1269907)) (node (lf 135802102669491) (lf 8264925065921484406828) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912791199944) (lf 1098956383530893320) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523817079) (lf 6494019607249497178132) (lf 8523817079) (lf 8523817079))) (node (node (lf 8486322024707295297670) (lf 92367030124568) (lf 1099009166532264040) (lf 8486322024707295297670)) (node (lf 8389107757) (lf 954858786567913518) (lf 8389107757) (lf 8389107757)) (node (lf 1007709) (lf 7010609499510527197192) (lf 1007709) (lf 1007709)) (node (lf 3350935) (lf 1098976176619536420) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 8560118005998136262698) (lf 2617319431)) (node (lf 90673421238059478307602444) (lf 9371702681051725103134) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7822338331541218279556) (lf 8265096221399022469198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 801737494051029004) (lf 15638241445) (lf 15638241445))) (node (node (lf 122889) (lf 112163272884248) (lf 1153049059767681072) (lf 122889)) (node (lf 401455) (lf 8264916056523206393896) (lf 401455) (lf 401455)) (node (lf 130306155323589) (lf 1062972119954849848) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 6789167509130851991566) (lf 1957999) (lf 1957999))) (node (node (lf 999886538786652302) (lf 954875282128011340) (lf 1098986073834946620) (lf 999886538786652302)) (node (lf 9076653869361651826838) (lf 7822284272944942678060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 7674584199774221926408) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543862660726840) (lf 1153022669609173012) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57727112224777) (lf 900815587817930776) (lf 57727112224777) (lf 57727112224777)) (node (lf 8523341871) (lf 8265042165009354391606) (lf 8523341871) (lf 8523341871)) (node (lf 2056395) (lf 8707800026287440527368) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 1153024869706203172) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899151881) (lf 3195235) (lf 7674728333653995716650) (lf 4899151881)) (node (lf 1062952877965025444) (lf 8264925058224903012382) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535120437257) (lf 140752454746120) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 140749434142732) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 1008893184392323102) (lf 1098981675117281330) (lf 1204243)) (node (lf 7717969971) (lf 9371765736944066543656) (lf 7717969971) (lf 7717969971)) (node (lf 114912858267791) (lf 1071986467847127148) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372022478413690945710) (lf 7010591488410552565774) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 319523) (lf 123156242038880) (lf 7674728344649111994430) (lf 319523)) (node (lf 3825541145) (lf 9371900847131911159852) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038938879508502) (lf 6494019600652427411464) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14093884496544902529118) (lf 6936723459416915230756) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 97318121808009) (lf 1144014369366392856) (lf 97318121808009) (lf 97318121808009)) (node (lf 1144019871287656622) (lf 1144014369366933558) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1810637) (lf 828740400519954444) (lf 1810637) (lf 1810637)) (node (lf 3326251) (lf 1099008062457217060) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1098981674311974950) (lf 1335429)) (node (lf 96218878664843) (lf 112158508154904) (lf 96218878664843) (lf 96218878664843)) (node (lf 141300197728441) (lf 954868682440998976) (lf 141300197728441) (lf 141300197728441)) (node (lf 876647) (lf 828752495148040204) (lf 876647) (lf 876647))) (node (node (lf 11476885643) (lf 3219847) (lf 7674674293757002055728) (lf 11476885643)) (node (lf 131403519221931) (lf 9371810767442782191646) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668906121) (lf 134154579902500) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742795) (lf 1062953972912341004) (lf 7315742795) (lf 7315742795))) (node (node (lf 12282159251) (lf 1008901984982138926) (lf 1153024871048380472) (lf 12282159251)) (node (lf 1387141674337337364) (lf 9371873823335123632168) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 5436448841) (lf 140746615259144) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 8781695092272004923406) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120682653817520134) (lf 86869471903768) (lf 8707908152260916215888) (lf 88859811120682653817520134)) (node (lf 11585104751533025017898) (lf 7822320302841473335342) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8120967257) (lf 7674647250169005228040) (lf 8120967257) (lf 8120967257)) (node (lf 17249059008) (lf 6936768495413189017636) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 1098975077510545450) (lf 4630585349)) (node (lf 59927477723179) (lf 139646433460248) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681079912863791333380) (lf 109959485259848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 140748628738060) (lf 1597603) (lf 1597603))) (node (node (lf 113810124955783) (lf 107212987154456) (lf 1153025970023153712) (lf 113810124955783)) (node (lf 131404458745999) (lf 8265096195010743402526) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162629) (lf 1071972721602969648) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 140753461166092) (lf 8389501005) (lf 8389501005))) (node (node (lf 12684845205) (lf 105564056027200) (lf 1153051259327840312) (lf 12684845205)) (node (lf 101717107859607) (lf 7084369473998944649260) (lf 101717107859607) (lf 101717107859607)) (node (lf 696403) (lf 6936642379230459625480) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 1098971777499217940) (lf 8523800631) (lf 8523800631))) (node (node (lf 22542605918217) (lf 819749693805658136) (lf 140753864851564) (lf 22542605918217)) (node (lf 4362592311) (lf 1008901982364893230) (lf 4362592311) (lf 4362592311)) (node (lf 1007643) (lf 8707709954294892953608) (lf 1007643) (lf 1007643)) (node (lf 3293449) (lf 7674674287159932289060) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 7010609518202224869418) (lf 10134560903)) (node (lf 103915460059301) (lf 7379472335485979164702) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302198343) (lf 1008922873085821012) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 882802288551657484) (lf 16443547845) (lf 16443547845))) (node (node (lf 663567) (lf 123158389325848) (lf 1099009162774167600) (lf 663567)) (node (lf 401449) (lf 6715398561528040243240) (lf 401449) (lf 401449)) (node (lf 990906280989769924) (lf 950373883201585212) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438094895) (lf 8781415869095107444750) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 8191210140077751713934) (lf 112163273244748) (lf 8781587031169715273788) (lf 8191210140077751713934)) (node (lf 3825655849) (lf 9371810775139363586092) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 1153011673687425032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1024123) (lf 1153024868632461332) (lf 1024123) (lf 1024123))) (node (node (lf 57728185999369) (lf 1008901980485435416) (lf 57728185999369) (lf 57728185999369)) (node (lf 69823216607263) (lf 8265060179407863906358) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810525) (lf 8707908112678497615880) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 1098982773689401380) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261111943) (lf 3375473) (lf 8707800044979138199594) (lf 110512261111943)) (node (lf 61026184060971) (lf 7084369466302363254814) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877768) (lf 122606955347980) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 936849882931986444) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 89620801847326) (lf 1098982774628925490) (lf 12013707411)) (node (lf 133053122240674) (lf 864783495753891880) (lf 133053122240674) (lf 133053122240674)) (node (lf 131405532684431) (lf 17181868243) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449944145) (lf 7231970431693979353102) (lf 7449944145) (lf 7449944145))) (node (node (lf 1368227) (lf 123153624596547) (lf 8707800055974254477374) (lf 1368227)) (node (lf 66524816023593) (lf 1144008871808794668) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023641) (lf 7674611221371986198536) (lf 2023641) (lf 2023641)) (node (lf 115457101795695841518534718) (lf 8707610890496253411364) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104447385737) (lf 954868679756480536) (lf 128104447385737) (lf 128104447385737)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 1044913185854963724) (lf 778271) (lf 778271)) (node (lf 3522863) (lf 6494019617145101828134) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8560226090190170095654) (lf 1335431)) (node (lf 8633859947400709554314) (lf 113257751363608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9445602264933595545776) (lf 9371954901322555981888) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990885) (lf 936838887815544844) (lf 1990885) (lf 1990885))) (node (node (lf 5167489035) (lf 3441021) (lf 1098979475959775280) (lf 5167489035)) (node (lf 105015240155279) (lf 8265042151815214858270) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262138234951729288) (lf 140752454991910) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7181262891) (lf 1062957271447273484) (lf 7181262891) (lf 7181262891))) (node (node (lf 1677893641) (lf 927848737836482614) (lf 1153025970560024632) (lf 1677893641)) (node (lf 34638441930791) (lf 92367299215400) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223433) (lf 6493893499862860808200) (lf 6510223433) (lf 6510223433)) (node (lf 134706416615636) (lf 1099009160492466190) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 127005338443943) (lf 783718697226534936) (lf 8781713142954398154832) (lf 127005338443943)) (node (lf 1548349) (lf 7822338317239982850094) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 6936804508817045258248) (lf 8120901657) (lf 8120901657)) (node (lf 17248813248) (lf 8560081973902582349860) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 7674647268860702900266) (lf 4630814725)) (node (lf 59926672416805) (lf 7084306415907579953182) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907840344261) (lf 954875279242330188) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 846770192460890124) (lf 7047258181) (lf 7047258181))) (node (node (lf 927828394254614662) (lf 107213926793240) (lf 1153029268558086192) (lf 927828394254614662)) (node (lf 8781505959783715651726) (lf 1008893186003435550) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 1062972119552196658) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 7674584203072756809742) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 120958896783508) (lf 918844288233209928) (lf 7231979464182001549372) (lf 120958896783508)) (node (lf 100617327796375) (lf 7822239236948668891180) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990867) (lf 6125057697579801018376) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 1098975076034150420) (lf 17114783975) (lf 17114783975))) (node (node (lf 31338833174537) (lf 927836086473162776) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956087) (lf 1144009971320455214) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 7674701293364533772296) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 1153022670682914852) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 8707709972986590625834) (lf 11208351879)) (node (lf 130304007577765) (lf 8264916051025648255006) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503843527) (lf 1144030862041382996) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 1071953475719790604) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435924489) (lf 10939760664) (lf 7010591508201761865778) (lf 5435924489)) (node (lf 106114751783081) (lf 783718702192640040) (lf 106114751783081) (lf 106114751783081)) (node (lf 1062970472298815684) (lf 140752455188542) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140203773452463) (lf 7231916388498450808846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 532511) (lf 1008919577168183374) (lf 8781695117560772362300) (lf 532511)) (node (lf 35737953558553) (lf 918828890037256236) (lf 35737953558553) (lf 35737953558553)) (node (lf 778329) (lf 6789149491433807593480) (lf 778329) (lf 778329)) (node (lf 139654823035114) (lf 1153049057888632852) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 128104447402149) (lf 864791188308672536) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691307167) (lf 8265096208204882935862) (lf 106115691307167) (lf 106115691307167)) (node (lf 6241820749) (lf 1099008060578168840) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 8707800041680603316260) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900812293645844612) (lf 3482023) (lf 1099008062859870250) (lf 900812293645844612)) (node (lf 61027123601455) (lf 7822239229252087496734) (lf 61027123601455) (lf 61027123601455)) (node (lf 110514274869385) (lf 16376291340) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 134152767078412) (lf 7047028777) (lf 7047028777))) (node (node (lf 1220629) (lf 1144003926154002462) (lf 8707800049377184710706) (lf 1220629)) (node (lf 3825623077) (lf 7822320299542938452008) (lf 3825623077) (lf 3825623077)) (node (lf 8781650092566125265038) (lf 738665108095467528) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315726385) (lf 1153024868229808142) (lf 7315726385) (lf 7315726385))) (node (node (lf 3020234789) (lf 13087244408) (lf 1099008064202047550) (lf 3020234789)) (node (lf 105565532897448) (lf 7600878309163263246382) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728663) (lf 6789194527430081380360) (lf 1728663) (lf 1728663)) (node (lf 141304358953199) (lf 6567806592340562624548) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 128105521160329) (lf 1144019866924613656) (lf 128105521160329) (lf 128105521160329)) (node (lf 4362592305) (lf 7600977398250670227520) (lf 4362592305) (lf 4362592305)) (node (lf 1826975) (lf 738671705165299724) (lf 1826975) (lf 1826975)) (node (lf 3506485) (lf 8707628905994274553894) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 8781695105466144456742) (lf 1597579)) (node (lf 26941055131685) (lf 116556286296088) (lf 26941055131685) (lf 26941055131685)) (node (lf 1153027620096901296) (lf 7600977402648716738632) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990887) (lf 134151424737292) (lf 1990887) (lf 1990887))) (node (node (lf 3154370575) (lf 3359103) (lf 7674692308155511570480) (lf 3154370575)) (node (lf 96218744414351) (lf 7822338308443889827870) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231115) (lf 950360688256548912) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1071971067906097164) (lf 15906726059) (lf 15906726059))) (node (node (lf 84628054252196339615170568) (lf 900827140743299136) (lf 8707800052675719594040) (lf 84628054252196339615170568)) (node (lf 93696104703966975552176150) (lf 7379481350381815316524) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085573325) (lf 7674485120582419595272) (lf 123709085573325) (lf 123709085573325)) (node (lf 134706416615636) (lf 8707601874500905631764) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6715398561535624495238) (lf 918826688060915736) (lf 140753864622160) (lf 6715398561535624495238)) (node (lf 1024061) (lf 8265069182209072152622) (lf 1024061) (lf 1024061)) (node (lf 123159866671304) (lf 8707691939896383438856) (lf 123159866671304) (lf 123159866671304)) (node (lf 3219847) (lf 1153018272636338212) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 1153019372550635562) (lf 11074183301)) (node (lf 33538124849165) (lf 7822176178857304195102) (lf 33538124849165) (lf 33538124849165)) (node (lf 125907571875973) (lf 9371954907919625748556) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 1062942977795899404) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739465) (lf 105564055535640) (lf 1098992670099505200) (lf 1006739465)) (node (lf 3288719405) (lf 1144001175227400222) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 140752455090226) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 6936723447322287325198) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302559) (lf 109964249989192) (lf 1153025970828460092) (lf 1302559)) (node (lf 7010591510958326464662) (lf 9371765739143089799212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 6789140484234552836104) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1693419988264484952) (lf 1153019371074240532) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 26940786647049) (lf 94566321848344) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228309039) (lf 8265006136212335362102) (lf 4228309039) (lf 4228309039)) (node (lf 1826971) (lf 7674728314962298044424) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 8560136017098110894116) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7674701312056231444522) (lf 7305658333200028598407)) (node (lf 8707709976289488486564) (lf 6715398556030482104350) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 139646433460344) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 846774590507466764) (lf 15638257863) (lf 15638257863))) (node (node (lf 401417) (lf 878307491057238046) (lf 1153022671622438962) (lf 401417)) (node (lf 105564995961000) (lf 7600878305864728363048) (lf 105564995961000) (lf 105564995961000)) (node (lf 100949364644900102929432590) (lf 140752455336016) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983726) (lf 8781442890692871716878) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 794649) (lf 1144027568137027662) (lf 1099008064067829820) (lf 794649)) (node (lf 66524279136281) (lf 9371873825534146887724) (lf 66524279136281) (lf 66524279136281)) (node (lf 680007) (lf 8560036922513145774088) (lf 680007) (lf 680007)) (node (lf 14020088513050138345532) (lf 140753864130580) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101716168335497) (lf 954863182198259736) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200551833775) (lf 1008906380142968886) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305037) (lf 738668406630367244) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 8707908128071660404772) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006739467) (lf 3375481) (lf 6789203556619568693296) (lf 1006739467)) (node (lf 61027123585067) (lf 9371765731446508404766) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035269) (lf 134150351478804) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 936852081955274764) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14295408787) (lf 107213658980392) (lf 1153051258925187122) (lf 14295408787)) (node (lf 3422855189) (lf 7822338313941447966760) (lf 3422855189) (lf 3422855189)) (node (lf 5436465229) (lf 828737101985054728) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479536) (lf 7674728318260832927758) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 774711505958748292) (lf 783713199668314136) (lf 140753864474686) (lf 774711505958748292)) (node (lf 12886417576) (lf 819750798014988334) (lf 12886417576) (lf 12886417576)) (node (lf 2023575) (lf 7674638242969750470664) (lf 2023575) (lf 2023575)) (node (lf 140204310388927) (lf 7674611236765148987428) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8560118005452542083208) (lf 1008916274136809496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 11806208975238779568176) (lf 918839885421969472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345441489) (lf 846758097832804364) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424567) (lf 8560090982201348735014) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p33585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x341a3efcd5d1afe0abc3ef87d502e605f46a38165062249d40c4860f0cae00140258dc91a3e49dc1068d6f0d4a0a9c045821aa4ef05f46a382351a0d0abe0b982aea4eb05f46a3816506220c8c6ae81ab031549ce3219226a4e3166c2c0522f8c6648ba6dfcdbf24df153439051e78082479a936c16f02fa351c6d5920f05f6363c6e583230e1e3852935c6990d79498e450887ea4c31f8c3d19212a4af1a4c6e447998f32001a92ac29f00ae085c30e81a68f3f196c3cf52518f3a001a919c64d0d7948b635385cca36705b48d947c58996130c2e647ad8f5a1f120c2c16d0c8e0612911c64d243f05b40c2486b80b21602226c42308991f8602e85808f3f1dec36f479b80ae068a17ec08b0dc9061e328818182da06020bec16d02fa061c90f8185001a372c931923104a2096c6c78d6f070e36aa0c3d22d02fb05f40c38d9b2446363c9128dca830f05f40b68dcb0ca2061c006803f246234c46c782fd1b561e6c6b7838b1b6e10041d5479b82da19440c3800d2462363c01f8d311a0e010c005879b1afe086434f8dc7047a21aa157c2ef0e1e372a0becdcb055e363c0be9226855f372c928821d24660b8c6b783871b56341c040825b1b8e0e2c6db817d0f3635fc92a8d6f0d2206a46ae91f9041a1f843cf87d70e32062c0c4861f0c4a195c0258dc9055e347a919c79b1afe09441278dc71b5648cc6c7926124ad48ce3cd8d7f246603bc698830324ad48ce0b69232a4cf22343ea525182da059c0b4816b1aba35bc6c7926703a6366c928824f1b560c0c6988dcb24d303bc918525182d6363c0b492511add499e0b48d6f02da499c32682510301499e9318dcaa4cb05b402186530309498e3cd86511b8e35fc37b91b71b8a240632d868290d736fc6838dc709a212d448047a38f461f623d3c6110f4e21aa911c16d05f2488c698526182da0bd417c8dab1a62372c127803f0ca2061a92fc42500b213bc332845a855f0abc36f877b1b99497635d925b8d361a742e6525583ae495292cc1310b99495e6cd81ed24ab1bdc6e25253822a0d1a928c16d24a2185430b82f300360862928c16d030e002c00682f30c4a086291ac16d0ca21c3c0c3800d05e148be6e592278e1e1c62912c16d24491e6e0b6879b245e366c91a92271a61493e3eb888f0fc149361448214a49705b40058186a49305b40c35247a47a1eca90cc16d2431491621180430ca611223cac77b0f29490e21180430ca6112a920c16d0c8e060291ec88d0fbd48d63cd816d2445135e2b8834689a3135c2db84d08f3705b412b8255049236ac6b792350f3636fc329818503ca366c91e8d312486491491f9240a48b15346e5524188464904226524381de0bd46c75241804a179c25284d2a47f0054081523d9b360c0c6d5523ba3be04ea3dbc8570f6d48e62cd921d8bca154a432c7b5103721f440d479b84aa36ac1248d6f246a05b43cd921f03091e6e683803304ae371c25a8255049235bc040821d02da07440f48d5d1b8a1954432879b243921966e3863b08421a440b48dab10ca18441c387071b1e0bcc077923781e604ca91ac16d001a0e1c6c792339b9648c638782f2a45f0794916c16d243e0602914c0810462026a0bfc16d02fd240e43e87ce9203240c17c82ff1b36351c9148187030235fc0f681d312023712915c6a901220862914d2231a62489c6cd81e5030205fc30a800b0431489e17c8d8f1b964896328870f05e600340c35223807e061c90fc6511b95486e20683aa9203486c6ae81b50caa09a44808903001a009c6839217243e35bc15386f11b91488634f86c2a43f020490e879b0faa062c18882e305da363a90ec7b30135486e6ae8903057a2c848fc827304ea347c6e4808b0d4a085a90cc2ed05de003430b8186a42f341c0618d1e8d8b17742cc86028d831b0430a86c4a42b096435e521382d2012c13d818c8f8f22843e340bd8c8a1a0205dc0bb002602f2908c70f0e39483e6a38dab060e34c260fc5190a2a142c60f436f86de0d641b88998a41b05cc905c12705e5481690291aaa413143c339918ea40f011c32a818ca40b46bc37491b0a4071a040f4864104c9480609480910b9947fe045869f0435209e441888510251eae07d8b248d171a2c51c867515311ea644388890f521eac41387c308de158c08f51fd910e47ee43b8826a3f335746bf826b1add47de4c28673131d1a2e33b867314851a2634586130d1147d62f885330b3216028f9c1b5035635228f8c5f10a3e128427951ef824a051a8f6c5f323a147ae0b3816502d23d828f4c6a50dc1126e0968024892b126c2b68494a3cf108c2a6864f089947960b68653030d4786134809f23c11a8e35186a10b99478e3858718a3c325fc0518988a3bf049c0948024a3bb216c8edc895107d47660968092a3af225442d51d5894e13e241cc7ab1071474e2f984510942147427951d188a213da8e7c4510be2148427951cd8be2148c2ef86008dcb1a9410d46e38dca187437151cb8e720faa8e4c08f0431471e3218680a38b0d341d791c385c60c728e0c2e307320c2a8dfc59706be1d0a8dec6ef0dd645522abc52f0aae16842a051bb824a05228dcd1b906c60d445e051b993e60d344f151b79b92371c3768d7ea36b18a430a91b3807e061a70ac0ef05e135160b281789a0b3514018802d1a09351670a80291a89) (ReplayFast.packedGroup 6 0x221443947a5800e215c3d252f7839e353a3e0d1fb0f81358e3a386c925ee221a422c863108935366e88d4d0362358a419c8a110654bf62f687270d961c0c3b692fba53221ba2a7c5330a9d19ae299866aa5f319e42c98069089e141423752f78e0621d643b88748fdf205c3f747ed90ee1fb297ac74306830d0444952f3a5022042978cac50e854bbe339846ea5db15f42bd8342a5d712842e652398bb248e21a0c89511010cfe19f857f068148e63a687270a5e162491c52e78e9e0e7c3ae52cba5961cfa2a0c52f0a8128c627480ba932b28c44ca52398a8220fc422889510c62204451889b0e7e1d9c3748758958b476c4404a3194624b545624acd86ca1d0a565c72724ad2b262999238958f0c74561c3910ffa201644a880494632b0c4caca3102a226523ffc8850ffe470a3fdc8a10ff52b0e56285f715862b3495e857125ce2b1c2f0878b0c092b0e4ca8acb0e9a2b24561872b237e21fc450889f25914ba62028138a5cf057c4ca46d38da64b8a931c74324c61fea972d29910fd212645088490acd4b8e39987370c614b862fa92bd07b615fc3c1521d8a66487296fc6f10e8d205640b8814a5bb03dc09b4ac5958a05744ca52db914e20de43b8836a3871cac1a991c2a5b319cc3579154a5af164c3398746a5ab049495152d38b1a145c2fd52d18cc21a12967d1df02714b360538024a597158423752c98bda1cbc1e18768a50714cc94152c7863a4b1644287fea5871abc8d752c1913e0b44450880f07fd4afe2fa83db0f06172c0a452bd8bea0f6c8dd52bb8eaa1d4c31852b98a6e1d4c38a45538a66154a2a7c4350a9d4ade32086bca56b1abc3b152b38a66153a430c86310c101ee22a858080f301e4004807aa563196c957c6410d094ab636986d70c614aae3a792a987361d72953c2e321c14a961a8831ca54717dc1e9811302914a7e0928138a417482c41f52999142227a1e6c5ed0e5e0f343b4529188a21262940c89511252106420875d110a225a93bc2e3061549be41f8895104549b64428840a4af17b43a68d9b0ed2485e449920b912a228a8ebc83f112a1efa6e5c65b0f0137268eb88928f93218c3e44dbf90c2218c4444d9b8e9a1d72362c5f10d8905e601b81789abb166c2f285508cd7178c21a85508cd319ac33485809a631a9436f47d58e721e0a3e1c16f06ee0cc42c0866b25011e763128629241518ce444860d90c61f0a174c64f24dd062e33081898c821a0a000cd9b1afe00046db82831b1e0e2c6b78189053e485a0c4c0011b6e0a0c6c7838b1ade366c6bf826902fa351c0b28d5d063206ac0c48d1f054e372432b818b0faa22343e58d0702fa351c0d582831b1e059411a803102f20bfc319863f1a6236fc6e541899b3635fc0be8d471aba06ac1418d8f000236dc18c826902ca012c0c487d50fae223444787cb0f3a49dc1748d07006201fc0bc860d000d47e610e86bca36f192435e4dc78c861a0a6cdc0011b6e0a0c6c7838b1ade37341c08dab0822092c1d547d983e61f3e34182a98c3e1c62001c6250e3100060be8d47236e35bc000822b1b8e087c6bf8227253236aa000c00102fa351c0b2800310fa1f8c92b8d7f0356357415582a92521000e00081a904d205f46a381650fb2000c14882970532357468f8dc9035a012c32b8d9b0322101c1888376800700040d4817d1a8e35fc0de81ab1b363574194926d08020dda000c2831b1e05f46a3816500023574148829d05560aa46bf8d6f1b92347c10f82810fc621f43e782ff1a62372c8fc86330c7e36fa000c2690506363c0be8d4702ca46dc6b7929f1b8e18f4348822b05c6000443e87e3041a000c0028179241e0622000c1650f9e1f640bc800103114a7e950929f1b554a861418d8f02fa0bec6a3529fa53235fc06c8d06a533096494c51b785160a941418d8f02fa351c17d82f71b56366c20091b704a60eaa94ec6490d854a6e04785cca533100c1d552578532495c0be8d4702ca09a414b820d0106347a926c69f24994a5e31286bca52b10441d542838506366c0be8d47060a34c49348dca866705cc199866103ba0a440d0526982e649a2949c69904c94a466e48d1f05031a4c140808304194a3e149866103ba1e6a946c0b5251701542c0528981de0bb60b982eca50f196c36f5285810609ec10652838bba154a940c05d034549fe08192798bca04e290dc08b2435207642b881ca4370a3410b520fa4ce1f2a3efc1b11ab90bf6324871885070a0c6e292731b950abe321871885071f7c157840d02e605f414182ed01de483a141c17d1a8e18e43ef82af081a36ac2038db7243605cc0b283110646357432a81b123f21f2c44687d50506063c1c1804b1ade022c68f428382fa351c0b287d503160e0c13482831ade1b946e442afa43605cc0be8d4702ca0abc1888321064636dc6ae927924fe371431c8655036205e43e5888d0faa063c0c5804b04d209e41418d1f05fa35ba93fc7df24fb07cc1bf467b8caa19ea90dc7df043a49f490d8daaa4fb05f46a3823f1a0d49ee32e8630a4eb101c14b82dea45f020404d47df9afe05f46a387df035635740d4832306f547e60be8d4702ca49d23efc7df06460aba3efcd7f02e635743ef826904e647e413a8d1f05fb0bf46e447df9afe05f46a381650fbe22343e59277245e49d693a8178a4f305f46a392758062)) (q (ReplayFast.packedGroup 6 0x202e1c8880b11394e3625284d4a7171c3438c538986a61d0a9c3c45109e14e162d684baa7070a9c8f453818b92134a9bfc14f26fb029c0568024a477179c91d537789be032438153758e5e4cd29b9c82510a24b2a99ec65308992d3e2da8136969b20dc42f4b4b8e9e1d625a4c4510a512d1e02881fa968315ec27c4b2f87c20522526c36b0e8526c601c813491274bc42a04471a6ea26c4238858b0b2a2d1c5268b4088e326c40af8b490bc2224c5a38599260e29345a0806716961e3c3398b2f110e47ec23884290aa203dc1b587a8968704241a8811e949b26c40af8b490bc216649838151149a04945a692b91686176c3578b4b0f1e2cbc44092810ec64dcc1cb810101fe49fa449c9b102be2d245a685d926ee2d045a5867311264cf45a7537b8a7a4de698d8758a6ef26c40af8b490bc22d342ce930716961e3c99ecb2f1102476c9b54b2f936205445268125267a46fc0a483e1165d4d569aa88a6a6eb13ec28d851916924db45a053738b361794335813716860e5c95a53718bc204e29b7c57f02914db62f0859d0c051a3e3478610a6d7176407d8540a6d3044c39c83e106854d9e2e384d4a6cb1ce41f08788a6c71d349abc72726ad01ee02a807aa3bb164407d91dca6c313a43c4535f8d961daa9aec74d0ecd4d6e2b28742a6b31d349abc6c90ecd159e2b391fb08dd21ee2cc887aa6ab20dc26e53538e9a4d463938766a69f0f349a6d2e5237d4d2e01c807491571eb4455526f88e249bc29e47998f321f2a276c6a309da12a2984c35f26114d2622884f2a68f1294267533d82264cf29a2c44f09b54b2e33992ca90ef045443b5343885614fc25b9341905e210a99fc7fb23854cf68df8b2ea677049409a4839907221e2977c44f25dd4ce60868024a66f1c9c99ac74d0ed14c163578700a52b15c48f74721894213c238dc7210c2e1c6a942c5e10c05495631c8d44a3bb17442f491dd0a81494e09292518bca04d207ac10d01e91e9635186e08c231e94308524d8ea21da290ac7390f05481e3228448a407066492951f3a3e61cfa8f2c04323c947ce2b0846ca38319cc3a448a1893e136244ac04108910f2e36583cb0ed9223e0c9833e911b13042e648858d921362441c039007a154243ec0530b0121ee2ee860090ef043c012486da4061a223d4c5950f510b36166930490d30d348e041798c7e05e2433c16f2499218e0b8925490af059c942485584b24a5240bc69b242906ce0d991f28bf706ec903418d82ce06320c8c167032108360b4820c885f10842174431884210c2219c4210865150e297854289b717ac26d453d8a5e14f22f4c5e90bf51da62f68768828717bc0a1476b8bda1daa3b3c5ed0ecd1dbe2f6876e89bf17ac26f44d98bd6136226ec5eb09b9202e40b880a8ff3205c3fc45b190c616c23d0c8630f4120a64318828800f21f4003484f911e213a429c88f24a1206644788188f9b223c3e6482f90ee20ba3f4c8770fd11eee44287ba90a3221444147f5910a1fd2425c895109503ae44a80ea905b225441647f3912a1fca384c8a10e112136450884c90072284401480d901a21b240fc80d103d1ebe42b87ae8f3322343cc470990f61c22308c8690c21213e43386108b6321542d8484d90a216c2425c8530b61159e42685668f77212c2b347a1909e159a075c7bb01d5001e3d08006a66719540c7c167031d4b4e2f492d2a633085431282132463006c179454f8b36178c2a7476d8bda1db28dfc72b237d372e2fa8dca9abb14cc6ae428182d20a0290dc17124351e6e0b7879aa3df17dc8f751ff82e247fa8eac173246147262f991d48dcb05c4372444588461112225c42308951c5629b87149b1f05c48e440f58a7203d20c1c16d030506960b781a4834f05bc0d3421382e2084a303c5f10c0d180e2f886028c0317c430041a382de068a0d0c16f0341067e0b7819e8aab14cc2aa45518a661542254c4270951111e21184468893108c22444f38be613ca304c5f10c11116e212845a843705c410d421582e2085210cc1710431085e0b8821689eb17cc27a44f18be613c227bc5f309ed13e62f984f88f1317d43c447818bea1e023c2c5f50f09351e0be8d4685070a0c6c742f382e60bca178c17305e10bbe0b982ee9c2b05cc70a414d8bee05320a3c5f7028d05262fb81488f0717d43c147878bea1e1a95cc59d26311cce39992b8a51f05bc947522b82e248aa8e6c59d23994cc62f086058be21674302532f80f21a246c0532d809a01cc995c00b016d4ca6092811307ba053e2fb814ea37717dc8dd53278bce04d2992c4a109a5052e2fb814aa6474b943a1531d8bea4c72990c6430e2e4c7e30f8682a62717543a6872726254c7608983e12375372e39b8dcaa63317c498c483190c620c298dc845113520fe32386848f7f20fc2b288950f7e047a98cc5df0a46180a989c58f26252d161a0875c913f17c43c7860491271c9c3a685ed0a5e162439f887f1102228444a889f107e224c3b3853d0eb21b2421486ad0d5e2d145a184a1262f177c98ac51f09994c4e97a875ca623220439f4827904e0ffa412c88510494c3e3a3887f261b22842f6889f0ed14b263a892c8a61714e42c053098e561d1a3eac5f707c21f528e8c5f70166474229fc52f0a7d4c1e2f88604a60b19d4863518588564612981c44f08dd4c0638292ff9106) (ReplayFast.packedGroup 6 0x4940a592bd0afe0434081803f206a1c6ca29929f081e4b843aa82191ab94fae1718bd69abb103c1ed8375251244048bf838b20f932ee1ba8cbb1aba278c9f28bd8a79b054453d4d5d85c632ec38d8375251203dc6ae9447073e0d2c2ec93df21ce1fdc200884521de15041e0858b131d357644983db024a4af40a5857f021a040c01f8d5d206b0b641d4825d04ce04e48ff85b9054e1e226aeccbb01ee0d2c6ae89bd279a2d8a6aeccbb073e224c95e810d020600fc02080390022003c1ed945306ea4a2407b834b206a084c6ae8ba713a24f362c587fea1034f8c9ef503585ae40d472f9081046a3e8281ac12507b6052c05982d7257a15fc2b8840f02624c1c97087870b8e1b5c15692bb03fa190433f84d5183e14ac87c4cbb945632ec0af8c589abb0efc10390349977224c2f0878b260e15bc2b892bf27fd224e1ba93cd0e360dd494480f7069635749e788930e561c9c5f44893a7aa162444987430b4e21fc44087fb2532476c2a18429197604949f58be915820b8c08483c106394fae3b492c9079229f26aecd5d01ee0dd41a593eb0e4e4fc49f7859727da277a9f7c34b01ee4fac39393f10e9a17843a193ed10fe4a643b483ad079229dc092929f0292103c9ddc571260d35761ba80f706961ef409284631aba4f3c9f78c5d0ea24eea9f7c5d1283135761ba80f708c60d2c9f58d5d073e4c4a6aec7271aba4fbc5eb47ffa7be4f8c9b547bd8f7a1cac3de84630ffe50749e7940b157150769f5942d18a30f0ca1147bd88c650749f587bd284a17542ec8c50a83b4f3c5f0940b8ba250723ffc10b078250942d387ff114a1da49f5940a8f7b1c9c3de5465a8ca51b4a359027047e38c2a36c21f046a08cc71b546b844e08a47255465a8ca3e3c705822d1ee95196a328e0904723deaa34c21f046e08cc82b5467844e08ac8515465844608847085463843e08d4721523f801248faa30c03f28bf1944924545d87860f1c1e48a5ea8b719cc97e54599452054455d54538016006c081488ba36a08623dec3c90f79118e2c7945288bf14bc22f883d108e476c42487ad1102047c23187448f7b29e4a198a768aaf01042264461a5ca1d1a22fc52f0aae150c230811f0f7a1eb4424888b08bd11862308469109221fc3a25457a58a22949645455821604244c754538b12165c50e54518bae150223cc48908f21602a27c65f0cba1602455c8ab023d49de1ce9276a89b287c2c88c4ca89705444f354498ca21c72a23d3f3143d51160a88aa2a88729ec0a889e2a8831d0c8df8589143950fe28e84cea87b089c1199030a7f73fb49fd9164a8770b8c5ee530da61a17a2a1cc66f03f950de4f0815114f150d62fb85f507d950ce2e88892a86303bc0814f19a1a6033478c542f8bae224aa16c5d9285914fe215853ea6374c6c6cd5401a8022882a16d42b0e4e1cac53f542b8b12224aa14c1511445509e0a889dea84b5074a0f8c510b1e5092628ca1d18a2313c5eb8aaf0e9a4d3aa12d425144205545595425a84605549918a22a8472ad4991c74d26461da2a10c9df02aa29daa0fc7270e562f72a0ec589283a224c393872b2826055453f541d8b1250444495419a832506e3958892a83316245f487271125505e43085e8a82b1d0c6df85e8a8271c9c39589e6a8231c9c3958be2a81f503c4c781591449503e0af8151156d50363888e14a817315c2e88c5ca8130e9c2c485d90a82211c93687f9112e0c3c11b8760a80f49b4a02c8970ec1500e0a88abea803054455953ff94564ff60a88abca7f70bec88053f382a22ac29e8c5e702714f361a593f325124f349e893e58bb2162c9f253cd8e364f329fcd3d127ef17649f2d3e526d54fd62079306a7e74b1c51550f38ba217a265dc52f0b124eec5f48a2f0e5604248df82e3112621fc4448cbb21e617442eb88490c1a31746228b432572118461853bb8b121c9c44987430ba2175c43f888111124a648ed860d0ed2150c94c852f27aa4b241d685ed17c22f4c1e492b914fa2f2c0a481052776047a9f8c58927df176444953eda7be4b2494c87f0a7d74fac5118bdd237e4f7c3fc888aa7d716249f4c5d927cf15049f2d26d112e4b9a9f1c8450fed4f861e191c2a7bf0e7c93b53cda79a28aa9eed307080215c40a453dba37e4f6697292c8a7af172c09a53d593ca28ac517872b0b123572963cbe5258e317a9e6c39f27994f4e97a92e6a7a32f6462a92c7a5920f0c08482e30e5e4b1a9e7ca2117b6315c62981090e564b241e182e3258f4b1c45253cd945a278c1e182e3279743bc20090e6a793172c2dc81349abb4c8c964443d887a04046ae53b9a7721242986d30d10b14f1e33081a6a78b002c03a53438b0e4d0a9e1c4ad10994f0616386cb0e054efe045802490c7022c43153bd89d214aa9ddc461109148ce34f9232a77300f422653b7884e173222fc45f0e894ed621484cea7670f6436d8786a76315fc0a7535f878e4d7a9d7c2e320fd4eb6393874283f7064c0fd53ab832a07e29d4c6990c614e9e1ec8782a477002c91d53a5852a1b829d1c3730cea1d229d0c00903491f4e40f87d2a73f1b543688630a73b1cac1a98744a73704b40548146a733116c2c053978bc24c1a9cac8970eb14e4e4488758a68b02849a253418a7a4d0425e5391906222a2562c53d158a1cfa9c7c74f1099227632182a9238d))) (q (q (ReplayFast.packedGroup 6 0x3cdc11b8b3a810b0d2c4f18085073e31fc200840922c931fe09289e302920434176941b18fe1ffe16589bc8f7b01240af8a2a80930c2c1ba834b00922f7c5128c4d18b2162c07d87fe80930c2c052837508c601243de8bd70e560d2c6278125264e30d465dc5db27a52d0e2d881348f7b0c2c1ba804917ae2abc3cc8c4e8b9f1f4c217404983520dd4052830b0b9e2d0c38d80fb08c60d2c3de8cbb1e9a0e7c55c8be1009248dc1764cbb869610342008f371ea232ec1e092e1157132ee5f083a90e9e32ea5a1c5cf01f60c2c052837506962d0c38d8be1073e1d3c7a6840d07523cdc65dd40916712d0e2e780fb061602941ba82e30e363cf417782ed01e2187c3128015003604ac0a48401080e0f5c7a68f37034e086c1cf8f251e5e09ac5d740f5825603d23ccc123073e1d3c3cc45cf86160dd44f0872b08c602941a58b430b9e26344b787fb10fe51022e7c1250b9e052a5a1c71b06ea0c2c4f0809d1002263405284630e56173c8dd810d05da2d0c65d83bf139e0b5c63f9087059626ea2e7c1250696100409b85cf27a6289a65dd1bb21de043417648018782200263fc3a918a304940994801821625bc09188010f92050a5eec74306821d8a5b2c125026d2d0e17189e095870b8c4f248d189d214a2449c49f09b91fde2e387848f43044499c479985c60f04561896e8e5b16242c989fc8d1f1e2c2d893070ade15c495f45b18b7616e41ed936f07b61e0a2b3c5eb089e159a22fc0b302950c2e1ba80a50f3216c434785890e56224c2f0834b05c61cb407d81090e3631fc79e830b08be0bb43f887f7024e1fec422813723864dac20783c10c0a2a6a396c5890e56224c1a5871b11a21e842eb872d14ef10ac978853c949726444b7c10b28651e862f086070b1214bc3958893069625bc52593d30e56264450785ef0f41292e2c4852f0e5616842ec8991141e1e8608583c10a3e470c50c8801089e1e82468c78b11a217649ea496f8b12181450185d927a51cb6171872b0bc2175c468860514061cb41cf86b512de0ea44d948d18b121e2c404d3d327a91cb61718a03130a0e7c3a781230782202c3b0468f8b621e6405288930bc20dd41a5872d05c62024983856f11a22ad438d8ab3073e25bc200868e92df04dc87388d3824e0bb2468c0a511261cb44c5879927b616c241ed45727c120264c585970e561e2c9e78c5115691cb63cc80a50bc20dd41a5872d0812103c3c593cf026e049c176873185c60f041cf90e08e5b1784302872d02a227f2396c5e1260e160c3cc810b0b621cac1a582e307820c743fd887f0ce64e722d8c0a51126511c1ba80a50f32224c1a5871b010a162c2d8834b1126021407d8f5e8d1f4f5c3c145b18f1620f2185cf3d06160bb41cb831b824e04da042c52f28aa234c468898f14560b8c09183c10bde17643a7839f0722201c40488030fea4b143e485b111224f7c184831b063a050c3b080fd01f21cb43988085009618f4347479986ea1e640528893288520f69fc92c68f33029444983750f3229dc41e8409081e1e2c5ee871b17b60f241cf913c907b0dd405288930f32178409e85e1260e15bc4498a7708021c6c41e8bdd12d6172c3c1496b8bc204d2449c5e1024a04dc20793dc907b0f248bf47fd8bae10ac9a04799814a0dd438d85430f3205444f247998bb216243cc83750bc204f42f0834b081e18144ec92e7112e21448e04799873e03ec7a6840f1ebd150e1a58a7d13021d3c1cf80fb1e9a10341d48a4b1e6d02969f48b6519760dd423180a501d6150c53e93f71301150e1ba8cbb16ca0294075846301ee50dc2e8854124da225c2a1815513c9150e2e892e681d750845eb40a59976118c5b288930e360dd494480f706961caca1180a501d65094186c155144103ae62793eb073e4f2a052c34b035201241a592e0809314bc08585ef0e5620f44b58a2712de0b8c09183c1238643bc3fe880107b21fcc8ed80eb0c1a1f243d08baf24ee0c342a18b43028602940bc802f00921e6241ec5d10216150441e87fb28670f048e154238e56118ca119426a85b057c4c8542795662abca12c5d527a5508e39592e128662ae2a05c5b111354fa665d940b11261e2c2f0860516ca1c6c91f8375251203dc1a5934b27d2508c4c08a7114ee1d3c1cf80671b6210341d48d8714975024525542385c6506c06f8d92a7d31784449878b28161c6c1ba928927d2508c1cf82e327970f049e55423a84e4c1c2c193f6a7d3502c449878b0bc24c1c2c180f706ea508c9f489dea84748fc2f088930f1618149a5940b0e360dd49448ddd01be506e1cf82e321ce1034843540b91261e2c2f0860516ca1c6c91f837525124d2ca05815113ca0b8c1e090ef1b26101c06f9086a81729f454d899105c6019c6c952e18e564fc281ad2e10b724a7a6aec21304320a9c3aa878896cb224c1ed812502964af42bf810d020600fc81a857119761c6c1ba80f706963574a0592e10b724a7c9838397081a118ca11941b16ca17445b55423a8362cf45b282e327c715049f1830aa83b3964114902ea8373ac486982351fd9502e95e810d020600fc2bf812507b6052ca2980f70696103c209878b253e118c2dc85cf0f12502ca329419854e084aa05cb3d28362d926aec893257a043408180390e363574098839f1b62034c74353ef92061ed26aec89307b6) (ReplayFast.packedGroup 6 0x1d8e16594cc8eb71d6c2d38762a99b1ac43805419811650629ecc59727b24c22a65c15113e153263648a3c8bf7028c556416782ce17eaa63c05100e5326e0b882190c4e009263dcc9b045231eaa62cca1047a331aa61ccb518f6088c64d54c18c8e07bc01d8182a97f17d42f88792a97b0ac433386dca9770f4420a54b9950e10ac54054b787822a3aa5ac691041952cea5583c70bea17dc1e28a8ea96330540ac8a8ca95f015c0cf54ab876252aaa56c0a1170952ae2fa85f707660ed4536469780a2068a34ac6950d2e502c3b054a98bea17dc1f44af187922bc2a53c3b5148d52962fa85f714c20f245c4549b808e526aa51c66703455286023818ea93f1a4c106549d80960a14a4d4a3395b60f24519549b8cae0632a4cc6b70c61525e04586e4a2f7433c520815f12f5433e0ac8151134941ee333879aa0c70c0c1828fc484db09b4856902f04fe433a13bcfb5224e070484b426d84da45ec137906284db09b413b907aa92b07040e38d76a92736046e886ed1b9d52460168d44a91f017402b84f2a91b1a7c126921aa91700c46a25489890249124a4c6cf0ed5056e0aa815b13dd251e4a489470049521e2bf87810f06199c155833b034d4e9e30f91c6a58f189c96393a70db9521618282f91f15520ea41830505f23e92a41cfb305fe436aa40c6990d75476605491d8a8ff121c322803d08951ff62c387fca8fb1634a3dc5d50bd14d7e3a8935e969b044c1e9814c89b3141c36494790ece156c2b085e9169a1362a3cc8a7115220dc43084d90ab217a2a3bce4b1f1e090c851547584ce0852a39c03d0c8a121c22454718d3e193412886bea8df05644c0546d86d20d4c1b58998a8d751ac512835117bd51ae1a9836b13c1292e3938a4aa00b40147d88f6d036e3522802d005035a070c6af50059b3a06bc80253e988ba1a026a9cd53038206d40e68d369aa74fa40e381b11aa54fa69f48d3a9fff3e7c11f8e5a9aab3ffc0e381b11aa93ffe7ff81af1b213dde7bb946b206608fc719546b844e08a472f4f779eee3e841168e0ca8af515c7de82291cfd515e11682271c2d51568298e3b047e3dfaa10d455284238dc1158e10a84308c4a1054559d063f041149056a88f511c116823f1f05511e71f82271c355106a20944720c208b47475447845e091471c5441a276413c1188e7a927b25a4339893c91ff19bc00c8011084623fc03984970ce623eaa1dc01700324b8aa19c51f0c01509e744822920b9508e7de8e7f046a427aa10c2431ef5507e024837a9e73422484c82f905ee434c79c94611f3d506e70f8fe7047a3e72a09cf9f1c4208f47f45409851e4faa9fccd8f0b994fde83290af04463a4a9f5c6a504294fa60dd8f62a7c3079c0bf53dd85c629ea9ebd3d727ba08ac1148e62a7bb3e941188e0ca7af40ec7bb82431c654f561a9836b13853cf686e8fa7060a3cf29e7d3cf1c1a087c72353cf8452088c7c553cb9c66408c11a8f76a73b19340c053918bba1664983465d8cba1cf29c2c75f072e4a7a9b7c7850f0e1cdc95d524d8e4e49329a0c5d30bd14ce630d862d0e314c9e30c862b0e3114362e9850d0bd14bc605780a900494b8601f8554a59b00fc0218550a58f188431386e0a57f185437052798bca4aca931c5db24c549de2d684d8a4c71d343579363246f228c9408758a3bb127c36484bb27221d9a8e1c70f05f9470617787130e221e0a6b3c7bd24a646ec092814b020204449664c578e32193c2a84bcb8e9a292e3a192e50ecd19ae2cd866a92df1874340413d8bca040409e48478bca4a7a404cd67022e3c9a3d6d1df24f1126e3de814d0296044424d46d3a5c61e1a099c1330b7604f22a1c74f0eb90c363c186d30f090c2e3ac8099270903ae86080d51d4502962f38136810b15c42be849680930214075880901f6012418584630ba215048ed8881061a02941ba871b237e118c2e880fb0a82211c3d6834b02aa476c4b7811f00c222042a191bb0ae215f48ee87491ebe13ec337846b081e12647a6839f179525be08281092376150a404c04901d602141858463014a0dd41a58809081e104c2e8871b12de17443958743111221842f4887f0ff64f4c5258125026e14442f38a0e92df27941cf92e7214e226c44b886110a217a437d874890130dd402480850616118c075871b061a0294404872328264f243c148098ba20dd41a5874310fe1fec40489e51586292c88087bd05d920261a593d2861b102402480eb0ba202141858463014a0dd41a5830d12de504c404496f86ea02941858049010a118c075840108120c341ed896f18ad3c96312871c98af1c6c4f28c51873e45924b7c5d1069625bc39593d3132125be1a587f98e56498c4b7430d81f61c6c7af40eb8616021402483750ff2118c1a58c5107b6118c075872b284e3c941864c518696507c628942518ad3146a0f83ad06964c8c9e74b43821620f23fcc0490ff2021418580a506ea0d2c5a18c511e4b508439585d508c6509c0aa8c7f13bd2d0e02487f90baa0214185846306ea0d2c5a180eb18ff1cac9e94b43814a1c6c04287f90092103c1a5839726260dd409287bd05da44045a1943a8ff301240af8a20810b021450f815f00911ef6095810d0291021602485d10b0a02941ba87bd0e36021407d936b108e49b43fc889706960e7c3a793df1e9a0c3c3b0840d0752)) (q (ReplayFast.packedGroup 6 0x1fa609f86af09560e5c1d486c10fd23d6cab5912f080245e495a83c1112e50dc42883750e8219d486747e989560ea436083970d5e176c208840f02a24b9c4dd8899059602643f48f3521260c14123556d874226eaab5c2f9060a46bc87f92251fd1339e1b58ce6aad319cca99538f8bde4e3aa79c5db0bde048c3a794f3109a127c50d55678d3e0852ab2d4e30bd113f627e9340aac71934924556188c6150450e555f8bb653caaaec6b5074e1d6aaadc651243d55661e483c517614c8e3939322aa6f0d7c2cb872b19752b262f28ac92a6d555e3248716aaab417481882331f11554e22c84f8aaa317942e6542f86d650ba62bcc572439553e0588024a7131cac2c79388968f2d1c101554d875204ca9d6c8512759157e2af84daa9e753cc973545181f6514226bc56f09ad2d1e5a38074aa970f24926554982b2057c4c055478ea2144c9864b49892e2d2424a55458c96155aaa1c72b271155063288718aa7f13d427c84510a5953cea798890aa7b05dc7e0441785aa105aa9dc19b238d0c2e940882d0bb61ad4185553981ee04caa9bd2450aa91fe61a987f8aa6b0e8c95a953386821d02a98c3ff25e61d6aa97c6cd112620e4380552d8a2a1b3444988392609224e3668892a52316742909290a6034c043a345538e720f7c3c482b3057254b410780b12a52154c2a8864f271554b639c83df0f120acc15c8753041e02dc00a81152a570bcc1a4552981fe040401255278a2a026435984bd0e0a20c443c4ac58b26175c2158ac4aa4b1cfca91c3410eb154860a88a80aa3f3e64a26902c99cf442c824838721b53386169819310ee083c1584cad995a33843788ce6aa3b2a340a889f4aa3704a409c5519aa324184876838722755466a8c9057070240eaa8cc38b0706439285ac2190c2a4922834c4250a6a1602292c4590a4901160f6847f008940a6814823d044641a2814d0b5046240a2253c129094e024aa8bce011bee08dc6fd551582e605bc1a243fb8aea14dc179834487eb0fec1fc83f507fa426a1fdd515211a0fec881551587ee0fcc84554f9876653e2a89c16302ae2ae2a88c5890e85543e45188050721212e29785d71095543644988390e05358e3938d628e831d042ad8748aa171c9ca84c6c90eda4b6c449538f82464e3a9bcc58926f1541e47988f5004929de2c985d714ed54161da839b2a094eee0a5814d0b764eea792c6151e49541639385d724ad540e2ce85210c0550be2cb80fb285d54060ab8990a9ff15b430154fd82260f748dd453f8bae14faa7dc6750ce62672a7cc3af076a29faa59c15702c62632a52c42929d92f2e3938bcaa56b176c95a4d5d811635729d1c59727455256a5994a4a8cf0714a4a43cb8e5e0f2a086c10d028d513610f9466a613118ca2647098b2e4c22298c5310e1153362e894cc871f193c1c754b384d252caa7bc65b031150ce2ef9432a90f016ca4351d9894e47629f0c03b27c11cb62cb872ca68f179c9a34b2f82262cba9b5c58b26d505e60b2817890cf093443354f58e22189430f86e10e261e2291cc5ed247116be2cc85aea9e31d441da8768a9df1b2493b876a8ed31c9c3b454e5a5a6145c42f94df90ea1c12938c53324e113b62e6808d09d94bd639392f51b35116e029847708b5505e211862b0c321794a7253e78ea21362483c905120e1acc4a85317a25a3f9c180915ea62b188430c8682a3bb189c30c86bd1e11468ea0b889a908321042a051838ba216149f34f17872e04ca482c6af0d622412784c5e729bd254e340893d2345251627f91dc928718ac30c871912863db42f0894512a653bc3578605003e04fc00c80b71e2a050406691770816432a4a9c15111b125162f0801f027e00644a180b70c4e188478492b90c0a25143c580a112a61b743648f169e1317844a18f6d0846109c26a801f027e006405b8527183e25140508f0892873db43108619250a1a044a3918312a2250ca7851838c3218849428681084653b4a7789771282258c339842b2305251e2118427262d250e21194ed0022008c00f80190bc24c544a389370b1219cc8d591830f16250c393873f10fe53ce94c83c9266d4c562118427262953c62118427262e253aa77c42329da3db435794ef127e25842159186a50b16742909284a9df186431086810d5e3db48d1867302a22312a76c5990bba4acaa75c42329d318ac30c85990bba53928c2c6732309354ea2394209a9b354c6a681bb038e3dc2a73c5df260d539638c92b29fc31d5c2e64f6d8c32189c35e86bb0846109c31083a90bce04e426785cb1ff64ae428f8fe10f164c1c2b78f6c9fc305447f054e390b64a0497354e184360972a6fc423084e1352a6ed18f21721bb48c854579e7a3d1417b8f20a58f1b7c27c501f83ce060a7fdc15902a2233a7f0c6210c4e1b7400f813f003202dc30c868111b6357c46486c901423c3a7b6d2c70f01357e46a86731189354e6e8901f035e3f820d9cd531ff606cc7b681bf1abd5156a2b9454a9b705d4a108241288d5366a6b9049046e4092a6bc21f0456424aa6ace491ce6089471a4ffb9aa636047cb81af1ff5534e2f28550a9a3044c1a34965a4920b6490f494392a6250c2158964a99f520435d869b0f0153362c285e8a6f317649bc8540a60b145498245af8bba15421c7c54d08950e361c785af07191a8632d86a10c61) (q (ReplayFast.packedGroup 6 0x19d457b4cc38b9604e2588d4df1131222e3f4948909022d1a3f4c47f240d09b636083a91985078e3f481e304da1c6c44585e116221e2c302868923560544a7d4b118bb603dc357911f1621222e35780f70e36222c8d7878b0d5e176c88f86af1621222e25585db0d5e012438d888b0d820b6420f84150f16176c35783ad230e03dc2ed8b4925ce226c4228bd706d6288a5a4c39f2219222e07b839707521d6ca2986c1113646bc8968eab108a10448658bd7169208d41118fe7111641da5ebc5890a812d261b589b896231d3c9bc942884db078c3f486af01ee176c136874f26f21d6450e8b1109db225c42893a2896f1d3c9bc44ad8c8256640c4426d83c61fa435780f70bb612ac02484ad096e09b4360912d09da457c0a8956c89db0e5c3ad889b108a0dacab0426d8f1a01241d482d9082a0f543bd826d212e44c43788b48896f012490444ad83c61c6a136c26d0e9e4de45eb426d86be1d3c9bc8a1c83c71fa435785e50202078c2cc9391095a4fd4209840904da13b425b90cb22ee050478a94f301be375a25bc1010bca12da5a5c151135512deaad826724d2000c35784b6961f138c2e644ed895a0dd41369391081217942cc93f50f161abc2ed911f09da0e7c89d44ed8782512a25bc13902520864a8c426da722102420985e50b324fd43c585f10a661abc2ed84ab0d8233a4a76864b1aa6520435d869f0d3609b42e6879d04ba49941ba81d30566447c3988b80895b1b1427d93910f1617c42f285330d5e12b427684b7161e53b49329316961f12dc29985e5020217c49c8878b0d8a13ec25684ed0d5e2d2c205955b04ce2c3a5a5c4b70a66179408085f127221e2c36284fb095a13b420a955b00061abc587951b05aa086c1324b0f8bb6447c5a544b78a66179408085f127221e2c36284fb095a13b435785db09561b04674922329da10a432586bb08921a7ca81825d057a447c35785db25ce226c44c883110ea12dc382849f0cea2c3a276c6af09560e5c1d4812f082210143ad86c11136225c418885109da2b7c67344ed89561b0435785db09d9354e325869d0d7512b686793910f161664a0b86c501fe04042f286af027e12ac25694ed2b0a330e360864b05b2546c35d8449082a18a423f84812b1a0092256c78b0d5e176c25591e719d2000c9b083ad0816461c5a5951b095a098c10d83d106d60d4c4f344ad8d5e176c66184ad22312d2e934800328c204e409482191aa62d2a9b0d269000612ac67486af082a0b6416b82152a31433e9c8878b0d5e12ac1d48411080a1b048678ce7a25a3aac8bb83c919cd433e35783970eb6225c428889b106212ac360812f0d8a13ec2f885e50a66176c56f84ed8b9a127425d84ed223e339e1b58099138113b6ac7874109da19bc8954b4b99ce27020f1c6af0bb6078cac383750f3205444f04b498e8222049408b4a83c71abc25581e3219e56245a49209a35e1b041d4919985b2107a5a4c7e90a9212ac8f386af03c6433cac4946b0bb604fc904911f28b20f545a4841ca23f0f248c350cfa25e33a489a41e38fd21e3408085e50d5e12ac867946b07aa56240f1911f0b364acc21d9193082a0b644b286c1262d464e1d484110d823aac06c90caa23f12ac296911f0ce6143c8cc959b2325078e3f490cf2b121e34a3583d50d5e12ac8f385492412078c20a8b49969249a419f4b4983b607745a441e38a92505c00191e72b121e34a35873907aa04041cb83a908221d6c934946111224bb419f83430f8e05bc0c9810510ee08549b081e3092214a4253809d0246050c1e2939386d6273a9b0c2030926190c294938b26c2129a904c4ab19d214b488f889d2411447e1b589fea19f1fa435785db223e433c2cd878d0bca12ac9c9912d25661b04ab7843b07520b6435d910d082a1a7c1ea904b1c2a0e1c86e511f895614b488f8ce90a2a448288fc4ab0a5a054488f95a18a1e27faacfc25d2b3b1a7c35d47cf8c861f3aacdc6410d02566630e86baa72712ac6748cc30956479c88c85db095b39cc2569392a9770b54a5d55938e9e2102ac0c56f0ae20d0aa9dc1f92a76080a6a9c6b51aa555de3868756800718540014ce9aade0bf256fc70d0eae18549c547e995be1fa4ac08ce8a9e701340394ce999d204ca8c3c74d2aed33a635785e109560ea43608ce9081e46ba674c6af19d21e2c8d74ce98d5e44b41cb875b19d23d644489593060a3f9c8c3950329e5461e35784ab248a461caaf8a2308562812acbc78b2b2b0f5490a55939eb204648965591a24a3ecc0e38d9e9a67046408e8d32ab1f444c0a08ee8ab1b08040cc819507d9562e12b86c0ab130dac1b489a4a257424c89286f12255561e1a590ceab0b0e7c8af55838596432aac0cadf0e3555feab7955695bf17943f4859915be4d3e9fa813295bf04cc35783a90b32179494185af0c9e04d438c870b0e1e18b49c88411072e12ac29994172afa10a436284fb0f16176c3ad889b106212dc2d6849f2afe17c48ef84492492540c22a848108fe1604101811500b606cc5878adf269e2682abfc5e5259a3ceea418f431e3e0bdc79d557d8c9e55bc38c557b8e721e1a9c9c74f271e4e4aabcd09922661bc48945577a46e4cdaabac56b0b99433e867874f0cea54cc3ac55738e1e5502ab8c6490c961552ab7c6170c4a1aea3f4c7e9026555ae7a181171b3d) (ReplayFast.packedGroup 6 0x58a615f8207050d568ead184ce9b8b37147ea81af202d5876b0e88a2ac4f141c5f556258b9204d297ec68922510b0e16192fcac4719e41b48746ac431d44987561f832607e2b0ec8050725586e325844cac330dac1b4899aac2f0d641b889e0871f01041c756158332017ab09c1e3136958460f18b00a61f1c9c987560f807e05fa3fcc5890ff158360f189f8ac1700fcaad560983c62ffab03d5cd11024a0495a56058bf2078ab01c64b0c924aca41cc6cd10711f0608f87c126055806ad38641276957fe32586bcaa4b1d343939524abfb0f145c44b83879e2e0aafdc15513d54ed630e86bca5a71754973889b10c24b4a29ec861108a17a429e84fb2769576e1b495daabf31a7c6c7520ba66e482c5eb55f78bb22102afac5c9027157ce31486bcabe31ab4a6a8231047a4092af1c3a72bc557be1d0875eab631764ad8528b80b24a2aaf6c78d083157ae9c093d0abd32c443ad55e788b247c2af2c0a11745567e39c83df2b3d578e358875aabc34ab4adb55df83261ce41ef8346abbb03dc5ebc5d917ad576e33c8740abb348fc9a555d790fe47163fd91c4abab209c3a055d390a25732ae8c5d925552bce33a867315e553fe2ef851f29fe1c82ae7c51f0c0555ae22094ec887b10f4ab59528a82b163ca0a48398e0620e426f44e589ca1602ae2c87511311bf62ae86fc8e9319cc2c987488a1f143cae2538f8ce64e3aae6c36924dd572e1d1953095ef19cc57b55c988565722ae2c5d72b89570e24f95c2ab9316242eb853cab8f396c6c480bf1dc55716215867323e7164c8f952f3a5e60ffaaafc72b17b93f461d192b49ea743c47a982ff1fa1532e04f80a113954e3e39383c90ea21da4185c8a510a21cfa0f1c1e30616532a9adc19303f94a162ce85210c0147ce29e884323b647ec44091f28617055c185526f8cea1d02254c6a909511bf6428935a8abf10a4236455387461d6a185c15113ea14542ed830b13da127c05092e7112220cc2af938e86174a140a889f50d5e14542ed89e90b2619cc18589ef085649bc06987fc861705444fa89e90ce60c2c23886af0a2a176c45f88c3027e048c973889111321f1c43a86fd0e0a1b1c15e82cf058e557c4cd89c513ee154c4eb810b078203340a145538b3217840c9855286171abc28a82cb061621c438255c38a02136aae0d39113dd56fe3398708ab7b0c942c052838b324a0aaddc59d08a21484249552f8a2a0b1ca9755b98b3a4ee62f0889ea5231484228859d27724a423a4c8510e9156de39c83df0f1156d63398704ab671ce43c055b181f62102ad7c21f1f8d56b607d9378ab571e3c9c855a98e560d643a155a78c821a02ad2c19503f9568e2e4813aab3f1e5c3c155998ce6143c38155918dca4824ac7c1290b994bfe3a092ff0df956361d983c9182d561e328938aa997078ca655585878a2e1aabec015033204548ea8348aadb483409a42a98c260aa2a65d4cb027e054ca59556b90ee481aab0d10d060e3ed2405c74f10164b9aa9dc6132b31549e41e8b709fc318ac31384271fc1537e30c86210d01513ea278680a58f18842128627084e4b1aa44c61b0c461a0a160c35d0582425a8c2c0991d55447e12686c09903013405a4ac5868e0cfc39a82f284bf324c64082ff197d078e0f1825f223e05442f084ab1442175c562878b0c0a280c339842b291226fc1d4947523321a248c2519980924662a44c2cb2a4d2b160f1911f02a217845178ac52a06286428a80a10792542a562c1e304be054451787271442280c3398ac4a67b010c99e5475888e0104099546b8d3e086a9fac0691ba94e9e30a861d0d054d3e1638bb0a5db12343444f15807e558a673d113211a08f473547e981de0bca230c7270ed219d4230473d846a3a0a12fc1e304be447a21dc6731e2909b638587190c261cf202dc19f0342016c334425fa7221e2c2cc94170d8a17c42f28533027e12ac13693f508264d3c08087e906ea339ca8d92ed29da49949d3825f02e254a443b946b2a0610ec2398481240e0cc439d873500be18c410880baa8d7149c224807908b218542c09475066202c402f53a78c96567a976c10119d2556c1334ce789561b040bf94290d66339c8af92ed2195339e2f28ce6a69f17942cc934f04d94d8641e8a2ea5db08cc7f34ce7800604e46c7946484db1b1427d93910f1609b415e841108164bb416c82d502a228bc4d48ce713a54bb625586c102a226fc51786b307920e7489d488b882204ca136d3910f1609b43f4c15113ca2d0c517426d8956166436294170bca04fc9768101274e09b49b0951b28d653b43f4944b06d6235c1b49529135206644458200a8d710541e880030436098aa25d12d212e1bdc893542982a226fa136c0ff02024e443c58599282e1b142f28ce90d8253b4325826d0d76499434f825ca74f12ac1d484bd26c305444df86b30596026472a52ed826612ac2cc93910a6617942f89283282e16bcabe864f0752101438c81350c5a1c3c385812925da160443b92cd110610f4a9d93a702a226fc4d486b306d256421e5d2990795041e2cb8107023d4826048821aa40f115493851c7a45617328c3c69f043145de0b6817104b9447e0f1911e897b0ea436044b98972169425e4d339a6655aa898c6732329447e0a88a26a19f080c0fc8661238d3c5616392fc99cf19d41e492fc95ef))))) (q (q (q (ReplayFast.packedGroup 6 0x4fe6915869f27f15aae294854f0a55358e2858d62ad530bdc87e56a78b26564a99fc6910102026c923d247041947f644880f7109a048409a4f178bae162435793f117ba03dc78b4ac7a5023f4241cc5db25cd208e8fe92f89043028c41c48078dda1d6a26dc821104620cc94084db0b4a4b9a37ec74f07460d94171872b072216a495493d31122157499f43918e560e4456386fd100d5a963bd82b4ad47395472bc0d31b05361672b80d31b095a8604680b894bf0ecc1d783b114bd2196432809aad3f031c0608cfcad3b394c0698d80ad370bfc7da544d824a237c46e91de984b30342158bf095e72bcc1e58677184902260448125016d4ed61188f74a37b1ba472b4b7381823952594c61327692c9e68b80d31bc92c3e53083c116e529263939510935b051458747ab964e26b4594815d02a211c43d58a48a29f453c8de914b0dd245328a7d14f22ae1bd48ae4f8f9f1e51a4a2690269f1f3e3c7e082251ef51d0e3a18bacad1f0d6c032811ea727443c7e381ad20211d0e4e7874317620f6cb4747438e4e273c2cb9393075a1d0c43f9299266e2ebab4cc1c3036e3d9aab0d5611e895a5e2059134ad2b07a4920569386d244a2b48c593271d5a3e0a88a66a41f00b4a50920f1a89588612a93e08f8700e40f894f280b7016c19787c2ab9f18f4121948aa6ab1b3c05193550ecd543e364850b0e9a4c1443788a190664a6445085610ecd511e2f0929ea843177cae753b1a5721b029a0c35f25ad37266e49340a6b3196c36f86150d054986171950f2591423684692610806100484c5261a11a445c20690aea11b103c202841121192c663ea85cb165d017602e81a296271caca124b0b822646ea581d3b10f1122160898148905b0f1cb1047e7a4c2215a35fc21d0d7d11e623c86888f77004c00580728bdb5084a238245045e38220c6c7dd0fce00160c68005041916ae2e5814e89bb167430043cb934e5a3c589815d02a22bb4521868f25aa049458c8ae309ba2c2c22f8ad70b560f2c43745abad1e2c4c2f084dd1616540c57c8519134e057457681511486049426e8b0b08be2b5cb478b130d1e2c642f086cb058e1c0458b86b1132a14061d4929e88bf0f5c22f44dd934e0574576968f16260544521868f16325a442d58af925724d6458188a3093e140458b86c9105a176c35784dd018212ea2d5c9a702ba2bb4b478b1302a2290c3478b1925aa2b8c39781090bda165422785ab0f7622944d3815d15da054452192d515c65a3c589868f25922c622d5c505089e5a444d3815d15da5a3c589815114861a3c58c85ab11095a4641b88a726b3269c0ae8aed2d1e2c4c0a88a430d1e2c6496a8ae30e5e4d6458b4949a5b62522ac9c5d92b255a3e0af89a6ad035a0444d92e6ad1b02cc994550989fe5422b45c40106f13d1e19082ec9e7f3cfc18282ff21bd3cfe7a382f71e7d52cea59898302b227c2a85cdb308d245228d6c6f10dee46b2583c4ff2a152bfe5828b0315fe48e45835689948a1abc51d5687a4ca487c3238496ad0b022c10d56838e56299c535835328495a0643094ccacff00ec0c2565b8116084a596cb2d218e1bbc8604b2d8de61bc48ca4b258e1e0bba0a1c12302160f040a14b218c6e059c21788190fad1cf639e965a963b15742b1846e8f571a3c5968b1d164a1eac91c8b2a963f17845b24b1d965626b458e815114912c769c885970eca1d343c78b21163e19cc96a8b1d06be0f0c9874b218d8a4ae42908b20acaf1a9c10c4fa7acae3e9c873830121b9595eb2b8fc505ee4432b2bc2f505f63ed24b2c16d2cae25929dbc5f7024a4edab3ec78b272159ee0e0948aa8ef04940a5473dacf651dc119873ca8ef59ec72a823f28ed59ee1208243046e392ab2dd67b2cb6382c1229476acb708ecb2d567b9f32386c11c8fc0a73319a49cc567987de0d948dc56778d4e0852b3acf5f226a0c147f656738a6614dc38f56718e721e22b37c73904361a9c3c0566d89e615f40a3566b8c860aa4343566988421f5c40c8853012e10bab33c00d0016093c10c862505e55996234842eacc70944ab156618a3614645f7525782ba11c2420c8410ab6495a354c6a9042d50962c7942496471e2c20c4b219642498c591565f822a0d0ab2ed2bb2bc158a600b801d016952ae04f9628a92b1754af7541fa83e0de2449c4ff1125354e2618d528a7f161c29f412ba9565252086c12b021948263549208a6ef142c9bb46958d221a5247fc42511fd4dce2c393728f5b04f43d655ffabfe133a5a0cb410f0d45c625186aa9743028404f8ba0a2df45c48b786e922d9488e131922304b9596e11e8e10acb3008c0088102acaf004431856558c8e46cab26c54d2c991d7e3a6875eaca737b406a8ed8a9df1db42b094eeaca3474c14d962cac9f1284aa956278a2e589ab26d1b709a9592e00c801f084a02d4279564986d60d4c4eb5647817e36f2b22c5d525cd4ede29a93b6ac8708b481856419f123fa41188e20ac7f128427a563d8d8e1d8ab1dcdc90ebd57be3a786b12bdd58e62cd8490ac6f03fc080887715894bae2f992eaac6b110c2a84287858e027c1e786cb050d553e33592690a9d15ee055954e80bf15ec02f455f889e157a965c067259558ce35882cb0e0958c62f386b904ce194c26a562f80ce0002b16c4a10a3a4e1ab14c3c52c5158ae39c83d50f0d) (ReplayFast.packedGroup 6 0x1b345c44b7f84aa061a5bec5df0c012dde11a8e7696eb0a4c3cd4b6da4b64ada5aec4b51d111c260f5955a86170c2c1e983d70e122d725b5c5d52d011c261d683db07ae1c241858b6b0baa27545b6937496d7057c185c30b16d52c7e1858b1f16d52cc62ec92e6963f1c24583c5d51397163c28d95648e130c2c1eb8baf02be274a2b3c2572d290c2e1e983d707b60eb42b389cb176e2dfc92688a510a20c2c5d485892a850c2e1d6856707ae0c2c4e583db176e0f4c5bf870917321b149c885210812102c3718ba30d922c1c4e9835f019a42524e5c30b0e12159c1e983d707b60eb458f89cb13aa2e04a9b8b9a93971b1429089cb16622dd49318b769397272493189ca96634d3499b4b1f8e9e1c242b383d307ae0f6c58f8b8117562e6c2ec86af0eb2225c42891bf13a92c7e2b3874f06161c241eb83ad266e228c8ed928116622f5c2ec80f70eba0e5c58f4b31972e1784598950317390c2e384856706160f5c1ed83ad172a2e2c92688a3250220e45c9470986160f5c95c8b93075a0c2c1ed83d725722e542b3924d11464a042fc8b7d171e1764af7870896fb0eb418583db07ae4ae45ca8567249a229c43a85f90d8a13ec28f8b8d0d921d8c384c5010f55159e18583d7024a17845c892e90c090c2e1eb83db16fa2ed41eb83db16fa0c2c2b3850f1735159e1eb83db16fa27542ef83d307ae0f6c5be8b810e5619cc28c830b0b0e14bc084806706be159c5d2851f0c0e180c202856d0e1247c43d4814525b92df618583d307ae0eb45d38b7f16fa4cdc39392e516f12e9e96488a510a21cbc1e983d7174e2ecc9ea92d6974f4b2418585d916d92de62c3873f8ce61cfa5b2d37726050c2e18583d307ae0f6c5bc8bab139a1cbc96488a510a24d045d3430b87a60f5c1ed86c52722177427d840506162e045da867313aa019c1af87090f5203dc5b2430b87a60f5c1d6875106162dfc5d985930ce60d4c987430b875a0c2c1e983d716fa1cbc96488a5258a27441eb83d316fa0eb45a8430ba66e164c393867306153d062c391d70a7d3c5e6bc8d2f819a346a5d6ce491c1e087c71a4b71ad9e04d25b6d21725cd2dae1e983d707b62dec5d88bad27b6273a5aec15f13852d6e2c492c925ca550a5abc12527a12d4e5a98f41023a34ba5a9c119022e365a59ec1f9278e080a595c3c30e5e2d4a52dc673261d26fe22785030d9249dc9a8482d96ae2cf44df942914b620b45b5816125aa11c2416cb6d128a164c5ab8b3d2852296c4df92d529fa4c742388b2b16e20dc4339882c96af26fc5ab815114b52d5e5ab8b6b16da1cac4a289bf02122d6c23895d7137e56fc5b64b5b96ae2dac5b689bf02121a3ca934b5782be26fa5a9d2c9114a4b145a8c10905c64a9259fc16308e12cce94c88330d92142ca774a5385360b72450c8a1112120ae3a685db0d5e145424f86c92a1e228406c882b097526cea0592b4928b251452989b2958f2b1c4384945928a294c5994b3586b21624aaf4b33916622dc95c89b508e21784a8189b705a21b044df86af2a1e27044de8a4f263a26bc1ac872b1e2e26e41bc83a3212654c4b5c82dc94a7251492b4a4f82ae25f24a2ca4f14a61a3c95c92d5128a2d5c59989b527b62d624a2ca530d1e16742fc85e125aa540c30184fb128a2dc45b68b5d0e4e127cb668751160e4d5404e87ab07ae51da4a2c5db25aa1a3c3578b3516de2cec5ad874d2a1e1cbc4a283c30186542259ac5db25aa1a3c59a89c1167e165c395835f27a52cd62ed92d50bc21c9c59889b7166a165c9e94b318e9a1abc2ed936311464a049c24a538b3a4ae45988a5b14a217849cb85db2a062964357878b14a629749b1874d246d2cc695c81510bf226d40f189bc949f26cc5a88151149e1a3c96a8b5327b62cc2b6ec3e12af55b6e0a889bc966b2cd41af89b6a7334b34a2f47e18fc24e62b6cc28d2cb50d0e30f873b05e60d0ab6bc15902be25f242bc02f10ad420607d936b06a24202b6ac15114ad5b4eb4c8d58ada300e408156cf8082111ab66c3c31679359e1eb8d669b8310ac6e051d7a3ae047ab65c15114b94a9e1d792a6ad93178430356c782a626f2a51d3910091046e14a94a28057046c015806cad8b11a401786b31641063e02386550376063a970c5e325c14b460ee92d08f63207c3d8806cad8707c41bf501f8076407aab6c7e92ad95b0600186c2ad7f117403a55abab563112298c72b05ce14c2ad5c157154e058c61f896b01ee56aa4b5c12512d556aead58c3b17ae49b444b95d0ab570fbcb5f95ab187d5afe0b08a10a8f318fc21887d38fa605e29a5d34b02694b8602192e0a6cb2cbc2e59364a61b1e842c04505889e141426f476d8ea21daa284c5090d9e4d543b685a728f1338e2c787270b5a16949864b418dda1bdc67147f78fee2d02b5ec5dd2a055aee2ef851f099d5ae61d68d668a03179c28056b789d21b8ab5ac5e72bea1352b59c3c5078e291a56acad502be265ab32c3c715b62c540ac83bf148e4b54573521382e605bc19f48578c6e5992002c6570d2609f4002460fa4ce48f4909860f10ad462e8c58f6b037637128c5c175038e371277fceff1e05376e6ed91a908d2462a77fcd1f08d23bfa833d06708d235ba682c02f1a095ac68b1905d04fa4042b57c3e301661e242e385cb09f215f40a756ad8bb22b2aa15c36b2855)) (q (ReplayFast.packedGroup 6 0x175c9a14b8f803a48ea5b2d64b06292cd61b29618886700dc21947678ece4b6c282419d833a0d1a58fc5e70bca11322e7c63f0b9e05e208dc05102352c0e156907a936718f46a240f381e647524bccfb103763d924bac2ff1fd9257e2f1963492bb149ca73852a836b25744af8f95036a3f524afc1b1035642e24aed0171ff207047b549439f6608f4707493582e21ef447a8c9b04260064056849a91f717dc2e68577029123e628d8515141523d60b8800b003e022c24d48e3830205fc30a800b043109d61d4922b04ea238c045965711f223ecb2d817101660c546b38049051a23d420e491b9b4634d417c8d92922f144cad048ff8c7a524247dc5f7024a46ec2f085770b9923e61d488e30116086413a87bd2cb60a3447d840f11f123ee20e92d506f523e6312861505e606040018b9891eb46ec3c6857f1ab923c606f80d31ca1238e13a9476850b3a8c8cd82431fb909d61d4840306160f5c1e98401080a0854b2d821327d61854312800b00360bc479f9249050a3dcc13a8fea850b3d8c7cd82851d652386153949691ab044c562484b8c2e4c7a424c6db2d5d1dc61f186db01661fdcb578771160520a62f1964c8cf346548cd86e9233913f60f1894c89bf20d445289be89b31cac08488488713026474e41cb8396071469d43859d46030c8604315862a23844b4838502aa23521c2c31512ee1d3c47089690cf21754414894f093e13644bc86af0c32189c35d862b09be17ac01188f125aa0f6c95e82f111aa15c42c8941709fa258442d928110964ad41c2838921d920a618a84df127223c44148f0891c3137c18a88e3062a137c2f086270c561d5c9db88e091c71a3c470c94311e1237e363962a862b237c7fd831491bf0c544a184de91b719cc33a88fa906f057c4764509a0a640ac1198f7e862b137c29a83150be21784284868f106d142626f831529d619e4313862b0c42186438b850911c2537c33991ab0f161b7447c86c9234d142647a85e10c0a4ae43c588e3105623e218ac679062a23b4283858f11be23d218ac4df003e006496a8917062a0f6ca0b947711b6012447f8509082923fe31586190e2e008c178801107524924b2c8b9891b71864310868309be0c5441483db257a245c011862b25aa0bc42118011003201cc042852b11ca307c46d916d231e43d41c089070752452a46dc67511fd20a631386190d76140435e43158c420c5430c85f7122e189c36e862b024a14d47f094170e2e179c4144315922e505c26f92d5004618ac178878d00924b5433c8315003e0064a3b841d0a130b5c05c4315875a2c7c18a85070a12236a18ac91b062a25d246dc15f11b514263938ce30a11245e26f801f003215c48f78b8f2375233e2b892bd024a17dc29a85e51fc120a630c86210d06189c3c686bb2409137e414895d02ba233c26f92b91052057449a8157115e236446394eb122e0e6c2ed86af11962cd445d495d82c620a24aac15d119d24ee49d92aa927f166c93c493d873617642c4874f12b524ee1a09510926b23540ae8828922b24f48d544df9052137c3cb8915119e231496988d8922b537c99391ab02c224f247ec74f0bd6127c4d944df8be214d42f0891509be20de0928fe089bf24544148679126a24fc4bc88f1089e140c47e86c9114e20dc05084de926b24544148679126a238447c94f10d9222944538825106e21d44aa493582ae20a248ac829126a231449f859729d6250449d81532ba2238444b931d10a256a448a4935926a20a24accfe91d5a08a483c4935926a245c0ae88d911aa22ec1cd82d11abe0d641d795d4926b004400c807529be19e4315801f0c3202dca758717126a054c47880670ce6374a49ac62b0c321c5ca6f88af0142357c7884913a0ba42a4112916091bf1754ab248c38b5e5184a7648298cf224d42fa8959118624b4211842512621d3ca758925105219bc339891f0b3a124429189210d5e56b2414c92d126253ac49285d90e9e165c28589130eba237c44d88970b3a20a442892cb123d244e1cf893091bf165c4ad87230e5641a40a889130226237a4adc75d25024c4249ac93512b31b3c49449358cf224b449a86c90ea24d444528825114e20dc43a89552b72247a4aac50b0b2619cc2278b648dcf044c0a645ab87c21f5408985aa8d9f057c46143158cf2189c00f862100320c2c1eb80a30d9e1b9c05c81a7062924e67b68f08862b3b9477583151d89105e1ec84168bdb536c2f64923825e496247ec3b511f9245e089801f003253f405c91ee91fb1d44364876a91cb108c21385e70999232617183af21ad19e64ad88fd12be19e449188c911ca257498e89170dfb0ebc37e48fd91fa2572464c8c90cf2054c49148fd919219e449188fd12aa256444b88511272256a4acc67912460e6c47e89550bb2366a47ec42329d2232433c88fd124524e61b88a4891fb05844ac46799726255431586191736245c38c895b084653b44ac858f12ba0e7cb2285d51136225c43088510bd213ec33c88fd06d6232247ec95b226a1d0488684110df6425a33cc95b084610941a583750e8223f433786792c7224e25cdd32712b60d4c395842329da2564a12895c97333cf4a2b82f92d352e4e4ae839f0e9e256c2c495b111912e460f7967e971f0f5c05c4b8d8b8616f42c04b8b9c1e38d41158e7297130ec45d84b819812) (ReplayFast.packedGroup 6 0x435e17782ed0c4a006c10c5025a9ae40927d8c04f23e93eb615e80e30192594a7a8c2bd282608dc11a8eac9e930d0c20a4cc38ce6302258ac51f0c0d2c060338a3883430cfc33381a095ff1ce4089834726ca2c0c0a64ae7809a1eec05c4ad38ce62bea4cbd3310a4d1dbe5238a45247228fa1a1c2d90686102c3b782bd05aa2b4c8bd899712f64cc41e5868b0d1228e403c836b2475265e1d68151132e4cc404f83cb133a200428c945b1f620f545a54ad5a722040a096c5e30bee04b425293770b9a1adcabb479b815247223b7c3430ede100ca23476f86860c2c1ed83d305b20af4280876f162a057c4d5476f99861e6c1d686cb0ea21cbc3b788a710ea4c1459589a88e0321bc3804a3383c60f2a3cdcb0102be267a0d0c1a103461ce4b2f43438f36104456982d505b20d0c12b824924ca28cc09996b515b2582c07b926515ce2bfc56a8f4915c20efc17190ee95c305645704aff8bf21e2ca7683cb15fe078c7a4d6892a312b9e01f921f0c26582c932833f034645eca76923e95b300fc3f48617243d28ce3cd834308221ef40928133007e49fa1a1c2d905aa2b4c3cd8ad9079628cc1a18ae70f163d22573cae7278e2b3a7a4cad5077e330e4cc815f15c128ce519878b15aa0f145228b0714812b6e28d91a295b31e6c2088ad305aa0b641e58adb06862b5c1cf8ad895b72b4c20882d915ae0e7c522815115b52b5e8818fb915ae0c1489e92691e912b6e1cf89a895b32b941a982e31f5a440c86b830725122c947a84ad7a2063ee417b90e08f372b4c1d4841886871ef4089814d11aa0d0c3cd4ad388264edc9c89385081a0b5416c941f19861c6c56983c718a22c6a569c99715ae2b6c56c8ad301f648e2519d6b31465330eacb85b919854f1e1e18ada95cf0f1c1df8ae6a76f4e1420982d505b22b541bd917b254659942e587d4a70b0b649c293b725aa45ea9dbc413080e4e4438d917e96972d2c52353a9a5f64c129c2c2d906f53ec64cc815114693e5e2e3877d09f107267d881c303923e5a7d8d091037e3ec29bfc78f0c0d4dde2f1938ca6ab169c52553519c363e6481682291ca92d162ec874d06e21c9c5a29510a38f0ecc1d78a7a91930d34464506185ee3fb2587d4b3161e057c0a88a88961f0574a594a5f9b1e471a1deca5f161e0efc1e28a6e86df0dbc1de8f7d0462384a1dec243045638e21b7ce8f1f9a08a4830436d877a0dbc1b6534d971608c41218f7886db0db41aa89e2a687425c84382f71f394d0608983dd26fd2256a7688952505298e153804d09d2298a5cac63b006610ba531c08b01710ef61de899b06de269a1dec3bd15ba0d7c57643bd86ae0dbc57143b987720eec1de8a6287732e541dc8a9ca64f13a4293531f8c72071c6a24c89845208b46445311810206bc1148d3aa61317d42f986e2a607178c97552e98bce4c92972c5e326494b761958580a5b7191c0f48684a5a7191c0f48682a5973a8c0698dcca58f193412d91b2a57b160c62b8463a612118c2c2858b14494a96505960713491d564d78b1313791b4e3a98755255a1b4a949c3bf14cd49ee6cd87e91f4d469e89f91a721d149de0b781710565469e1c5905c9f533edc17c8fa89b9314446e492b49ab3469c6ac5263ac7617a292cc51b16d543b61a890eca49f0d449ef523b80ce3672919c3752bbd3d161b580fb1e89485e32286432565483e1a88be4a40b163c2c28c52a3af028c1638ed2a34f469c80551cb8b32315a8dfd5ff0d81469e0e38f66a337147c9924b118d5e2c447e850ed85c6435284ac2a32cb50aae2e085330b6a4cf4921847f09a5069e33382ab034d09be137949ea0f714dc2999448830b07b40c25069807a586a5a7c5c5169d31866309069204d31b622e80788e3b193c38e45358cb614d2630cc6101a631b2834c5330a725b42590c469164114d629b85350c824ea2831c6990dc1409e2e285b502693fe632196729fc317142da81389f3714dc29c82f29edb15a4aba4f6584423a0a6fcc21d044a46cc6fc4f639ec63d94718822f1c953d961228231204d3d8e72a902d045a428a7a6d5f129aa088c8244ee5abe2424a70dce1b046a08f41118f829c37382470d821f1c7d382611282371c11322e11a823d191530067728c009e7b1924b394f218c26185436f4f118a665542775c019003e02d2611c5150a36308a257c4af1d324604259918889d717cc2b984eb0b9912be257919b09623ab2257c4af096a3a8a772d5ab18853b161f295b307d5366eab08d9b20c63d326e9c6df1a624a4a6cdd56120c60c047904d938cae483a6afd1cb07c934ee349827d1a753576349827d010234eea4d924f0419046e0ed811a9a6b1cd493d4bad975a34d47c682231ef134d611a82292049341604f95e4921b0b44163890c99c711a42184b0f94be2c3a590c02f16412e761638b9c8b9f00dc2e74c1f849e238a478c0e111e1302601b947896270d4c5894bb7846a59ea1fdc53907f52e3e00f8b8e886718fc2194bb584a248ca5d9c699256d2eae12c86c097530c841774ba780c234125b2c42716c92e9696383148e1300ec38444a984a657e2048c09109511aa604886a8928f251c18a47c18b264b2a29ec5850a7916562ca87c097471a94ac84b9d814654b227fc4ff2a1901160fb80449737164cb114a4d8b2e29325ccc0a32a5d0fee2bb83fa9727))) (q (q (ReplayFast.packedGroup 6 0x2d5635886af16a956be506954b130d56b6a7684c70d894a5e30b9296ab431a9c3ab55918e4e1d344ad54b9a9722a0aabace691f5608a482055699cd23eac121910aaacb580c92d55618e9a53ba5cfc6c9173d48ee11a923a833b1cec0ce555f8d621acc50750e585ee391a82ccfc105ee43927e1cfc31d0a08a482c4be786d60d445f353ada75a225aaacd21f04cd0b0e1e782c2aaab177c12c919a95d3019c0328ae8aaa31b2c3648b8490470dac8dc4767878e10ea26fc8232bb511be33985930a321c9c3b384df089e21bc41280c908dd1cfe2c9873eaa7b1b7427482b0aa6f19cc850889d214d426e204840b21152526209909a91272524449520784864332292c533240e14942c0552f8a0621be339886ea90f521c0ff552d8b124c6aa95c5032b69209e1ac88272b5126fe285867310411336339851923e610a426686ad2bd124ee3958359127521be364870310de20cc94c89be9277176449d52618ea249821b0c3ef06c12bfe1f08afe86db0fbc1b64e09847a3822a93c4130f2d338e31b8ce2a63f1624991402d805a4c7a5cac4b517292ede31c8bb6971f004c5c7551f853628c2a86c0292cd1542690996368f8314643e0453d8ba214f24d6c5f3135949861e1926089b3165c26c4b89876a2e22a78c6492d81462e030918aa9df162cad8542b81f650aaa74d569256953860618d28a9b70274ae154d9a42e513a461d1e51185535e1f1830ca9ab2e8453480a31555534685780c31df92e5e95d87888da710942138b96861b1b4c18654c5876225faa59c6b30d5e20b2a4cc5192c5d202e17c880a8d471e7435154978e6621a2a42c5332c064972a3cc4f3062951a635b94e0a4b7496c35e545b86c6263a59ec03916791c0628586c916661c02a2bc51f0e41512605895e680bb1604334805ca88f147c371543d8bbe099426a84d30a46490aa14c0b32c7d22161ee8884a6374c6c2a054258d7252629f1c6b30d6231029ecc5df233501c603881fca777085c0058182a73f1ce41f094d089370f8c42487bd062a126a424c3e3109202cc2bf814ca6cb094cab352efa04a42a2956c7970f0d471630f92ee90d31b6c18a92ac8fe34e7c05d455b85c621a49f187f10aba156c8e252ef8c4a1b82931d39b015e009292fc0b323a530ee28c84df104a165c03392ee9043113c41047d587c2044c39c85f50a462cbc9b2814d0b8a172c92f87d50bfe1602161c675058530e672d8df501a23a8a61bc6b3105930d6a9f8528984305444dc47678d921d9a410c2c7104110ee28c843a97f317543a7839f24c52f362dc85c7099d2e5e27c8314953f01e46d24a098d6e084413146098792048c3a8942887a70f4c61a860902b22a7a304ca090c120f4c61a8c3718724b545898bcc8c130f4c61a816117f10f4e5cb83d3186e1e2c3044b97a87a2a7c61d8b9717f24b54a238a08972f0fbc3c783d387a650945fc460997f250f454f8c39263a1bf45e643d3941250f454f868f18760f4c3048607186e16742dd8c21254619cc9ec8bcc87a750f454f83d3172e0c2c9dd80b3132d0f4ea1e8a9f0d1e30ec504944907a64eeaa24d43d153e1a3c61d86cb04d25adc50483c722fa0f4e1e9944796562f32a1ec151141150a61cf9260a84b05745044ad395a62c5a91bd237284a3efc1228e18a84b09041218e80a46f3a947ef823f22a9355e0d88d56a1231ba484847e1865e1f8244ac5dd0b32227490b8894879b1d3491b83cca817186c99c8894a7d716646749603112913ae02c85730b9a13acb5047d38fa610ca9e7c1b120014f2e6d98fc7038e456a9a6c3a72a793ffe1188d9e86c32cd41b18361134d2e2e9a69049171608a47d94f8fa1a63fb40df8ddc8a1314247ff82271f1d3ffe7ff8fbca0c341847c582372d51418617b941a9f4b41848804f8b9c1a3e2c11e8fa4a0c3418489a53c7a79e4f2a9dacbad26860bdc66353998b6e16ec0495025a04a417411c8e44a04b088c1108e889fff14241108f949f1f414c10f909e9f0755547c195af21513e0ea1e82211f3d3dd6212842709e20c527b2cf8f1eca3dd4110823b1f053dd67cc822f1ee93d967c794690482547a7b1cf631ffe08cc11c8e209ec73a247e3823521513cc6aac8a67078e2aea794cf631e523cc41118f649e633ca482b82391c7d3ca611d823d044a38da38ac62d0e6a00941758714993b187c39d952a85933274164449ba6fa126a164d0251f1905de0bb82c91f1934ae6958117023235a2695cd2b023a3ca270dce1b1e614d462c785e8a0970f2452a503d84463cda817c23d20453cd68258f2f05f240f2721d02f1c8608f483b4e019c02088c1188f349c0337ec1128e00a36746cc30b87e8a4970854109861524953d368e4966724913b967a68ee4a50f4e64959507f843e08d47224fa99f3e40c41148e5a9e7f1a649434f31a6a23cc412193b49e63382c1158e30993b536464e4cc79c3e088c7c34c9d9ef208947d94c8d991a32746354cb79e7e3ea47914ca1846e398c17b8e72993b327411b8cb705ee331a64ecca105ee3272646d4c51e62323411e8c869e630bdc1218cb69e3b3c747988f3305fe41fa798c30505ee3cc278ecf8d290a3c729dbce211f3e088c7c44c9f847a327a9c2c9431f1948ee11e8fb2a393185430b92310431468e17190f0a1c3075c920417f807605fa075c0eb1b99) (ReplayFast.packedGroup 6 0x527c6d981f50dd64bb48a9486583ea4bb241fc21d1765207e74480d92151183e93291488967123441f407780ee01349684331865244fa0cfc3310b0103969cc819f229212cc32594b9090251cc8a9915b01ca183c43240e5833e4524259864b1d123f1c072821d0452488482e40e5833e4524a5c947322b64e642409153096641a42f2803d0846039440f88658df642a240fc6391d1200c44e7881f0f6a240c6a281b1202205bc02892ce903f144c04d44b3833e45249cc916129721204a39934f22a50cee10e91e4833f4e64a5c819f1d1242a4259848d22b603942fc833a896742a474480dd22a5067e0cf94b909664584334c64d0c1f095c80f44b3833e52e49cc845d1d1212cc3079153091a456c33487b9843a4f82334c63b01ca17e421786e900fe56ca307c60f043a08c480f905d0c2a486c0628ef68c1f18ec21786eb010201fc8b1905d1dee12c61249418833f52e4744939901ca17e40cf90a901ba454c246915b0677030c37895b2833f3a249cc94b90f7245847e3819f0452447c82e419f9d124e64a5c87b922c2273c7e3863f08ba03942fc842f0962454c246848b22b6447c82e860f22c62ec46688cd3009a0cec0d481c50362443c8088b750526067c197866886771a4c6688cd302f21f2c933923d000a0834808826904fe076c5ba94af227e0cec334460f91a2046c77b90110362183c3e58178885f00cc432842e8f733f1c019845d09662e54121881f0f72026c040807f20ba3bdca8580db22a5542e2468a6322b61ba48b154cf807e04caa5ccdb3293f034c744545b843a558a41fc65b03de20faa2cc5b72be94e6607285f90a5a146c8a95393843a1b024e7c08100fe273c82e534f8dea456a999c0d722a54b460608ef6896712cc25a9153258312048a452a99b663f1c9e581af0c824b4480851ff862e4cca81ac36528b52e0e5408b8317e930dea2c8984984b0d049544b5dac1e04ca4e7d48d1ded1dc6274938285c3087417046a7aa16456a0a5cb5d22910396072812526e2052a1b6c6a72d09052e0a58c24834f083c9cc414b81ca052c8a981a706da057447c436d8a2a2fea0a5c1a706da1dc44e780b32d1a04940a58c4b075a585c0ae89e114524b0496449cfad1a2efc4f88b2b182d1dc61b681a7024a1dc40898147139e23448b186cb182e0574514477187ce44fc5c494ad078e2e1a1b6c1a706da454c47c949f02ba2fea1b6c1250ee2069c58c8bb1186e23441b68bfa986f069c092877116322ec44688c3706db458c4e7836d05a242a46259617221e07cc0ec915b2d621ba48ff9160989705745124c37977e304c60a89f10e560d7c2cb95b10bb62f725d8cef7173f030474449cf970e05744e7445f88be1b2c5cf445f98961b345d841a7984a069c8a980db1d11069e81a812508be4b5461b81a7227e09ce1e394b8834f0c2c365916309d23bdc0a38111034e404413d827320ba42a4a048249080e4e4c1a14c37a69e52b4854913f080e30dc88754b987862deaa56cbe3077e2ec2612c52922a61454612549f8a2a454aa2cd60d14012c06580898500d225ea580c06516010df61be809f29590df654280a314c10db61b6837d221d4eceb0883caa5bf27ac0f189f2a45b27240f189d098b708a47444c3794520d445f14af382364042533ca2518b62cac5ef4a338d3e482494d821a8e871e742e64723857a48b220dc15717f5039607287431466106cada88971132214443a8ab9186e2bcc550898d0a2a454c294940f0b2e1c8c53382c7215248b63828dd38cea0d0a391c41705aa4ecc36d834b21521c8c96f916294671d0c072841b14652bce3608b5522c128ce51981e3281d28ce0a88a0a88374e4499893970ade106c8b086c12b36533c57991990c9a28ca579c6c12b3646645794c258a5230cc285915296bb2d748b04743961e4e443a1815726622be40ae898f1316143c4c24af982ba261a3a1cb0f27222be499894750e852be64549391266251d48a481e3184922a60a889ea8e8752e48a444798bb61d7a1ddca830d5e2a32072c0e5077642a42f093310c0e11e4acd915b0de2458c99380cd1ded11e699891610e86458485486f70dda456c8b1865b0d02191c13343bb81ca22a49c885e1266251d43039307229215bc2b8847922c21b04a9d958b223e566c10e83bb1d123f1c82e8081146606a4169817907d6374c3e5913f22c648f413f949e9467456c03c868b279628ca23cc5e1260e15c42b79391266251d48a486070e862d741ddcc0108f20b4c1f5913f07922a0c1dd8a6488f33344669847915e72bcc8ad48a981ca106c8b088a921521b049c89199266251d4acd807922b636cc3458af32a1607340f18af891531b049c891992b160d0c998959b00f24f2a20dc41b0e871d0c416955f0d661f260a88aa48e871abc35889b502a2294220dd39123324cc4a3a86892292456c5ae8af281cb2c3c07294590e8642a420d841f245a0f44a1b92c9114622a494087c92b6a03340a155b595724ad4550522d87da0dd4167917a8e8754ec36082d52b163cc46e9913f22c61b2c3a140e5961e45840728b549463482491640e5a8b2039485482d51e6244fc3a186cb22c63a2406d80c122a628c477b5393a21e3f1c9c981c3023636ca072c0e5019a1bb48a995b39dee23448b14c378d5e2a825aacb55186e30f2ad8c6af17f5)) (q (ReplayFast.packedGroup 6 0x13d627a856d0b6e180a9d2c06500d228029ccd3991d6d4bd62ec858925e94e6605f8e169d933b240708f069d93032c05f8e9e9b5336a471d80cb1bc536a605f80d71d950cbe6d49398833f0cbc0cf4eb59d9208a475a4d419a823402671c02f19c54ac69d280db25612e5636d831502e22e529e2c5f50efa2e8a9ddc64d0d7503c607882eca74b39fc0698daaa733452c6d58469228135066b582291a814e067148e811a022c8473e4fbfa0aa08a47df53678076487a9a7c2231cfd4cce2f395a2884b10942139478a61b004c9e24c8998c2322463a52d19f7e3a0411490549cf73ee482782291cf5183e01c860ea59f0f1c60b405f8afe017a78bc4350179039678b80e5018e3b4a960c45d0a5921f6027887c9ab335646f480c71a01474e35486e31a6250648e952b181c23402954c5b926cd4a362dd9380a4eb0b5416b8b5ca48f35ac917cdaf245308c468052218bce486ea8d86e4a3a719942795163903e4a328a1c519184541a683496d3200141a683481af2d323eaa834cd41035a365a7a7c5e72bd52ec65d88f4f221206b47df4da9a0d2450c2358da8a2b70204217506988ca119c6d64f4f9e9e2ec2808cb3506c20d9c4f9500b818e033c0004f4f837206c47d54d598182034c68d4bb39766356277bc7191f4d36ce788871e9a5f090c73d4cd3acee1e025d9cbb3036206ec6a04cd19a0a29aa5d9cfbf1b5a06bc8054bb1a0163d9c0e29000973f45347de82431cfd2e56152830c971f52cc1e94b03a7163c42579c51d0d01085610e8214932f265cb644ae7971e086a4e7d1e52d6921ae1528ba2903f17dc98647e78f4247ba0a7c7a1029d1f96788871a8f6f1c34ad0434590ee0d12343d4570ada50ca342c04309a919a60458331816e0cc4435460fa47e01ca2d8c3df2af5159e99e847f10f5149e06a8e828963049c0814449a66201e2198c055016d001691e800482374e2c3c040e581be34ba03bc45d0a4d00de22e8448805b11743434007903e001c0168669297100b6016881f000e03947e38037035201dc6d9811b202206c4a7b915a84f708a45d940779f8e1a6403081af27964aa4808865b251e474c9d240379f8e001c016881f01ca12ac01b8db300ee4174744803104522ecc3da89031a8a05e431c914922b607d424392b080ef001c0168077103d026e114807d97664fbc0bc4077849a0a3cab34037806e454c06b8e88806f01847e3800701ca12ac26391491d1218fc01b905d04522ecc9f79490806f001c744881f291a0cc477b4007a2c2001c8ad809b005a207c03e8db30236404401b803b0ace06a407291611d1212ac0d184b11dee417403f827b046252d43f287b7245200cc96080768acf00dc40f802d22c2001c8ad8e8900fa36cc08d90110caa026c08d901103ce068c77b84b120ba12ce34882310fcd12c6124828f05b5068e14d84e915cd01f68b0800722b601f404dc6f522a501f604d90111d1201f440f802d01ca4584003915b1d1200a401b84ab19a2334c14d951f2d6e12c482e92290f6a1e8c40d816710ae09e48a4913f097e13140a2877d0b99026e40f802d1d1200dc0e88b0300fb02fc77b4037800e456c016881f1f8e00dc9e581b115e500de072881f005a45847448031048612acae787d10f6e2ecc04d905d00fa0a3c3724007a2c200b440f80e50cb63a2401b800725b612cc40f802d0352191c4e7905d0cb64b6c22e80e5095600a491487b510362e543074007806e06a4072881f1d1245842558fc70486001c82e826501022ecc3d9923d296a09a416d40078346404401b8fc7035e36cc072881f005a3a240189161048606a432d84ab051e47a42b38ef723a6012c03f8685013619143da80072291159e14791e9094234c4026877101160b7c05a85b109a500de072881f005a3a2432d9161006e3f1c32381e925b6273c82e8567096736cc259848709a1159e07284ab0052159c3da9228939f092414786a52775159e22e881b172a035c8a4847f22a500de072881f005a3a2432d91610956090c01895cf0fa21edc5d9809b20ba01fc14791e91dee13a4972915309a2035ca3f8db2800f00dc00341a3805a196c40f829503ba068c00986830c8e1b9413282da805b207c07284ab176200b43348db30ace456c4e790111d1202fc77b948d2d622c848a484c72665273e40f8bb1005a19a46d9825703a23a2405f8ef705260b6a2b3c81f1762159c016cbb1103e3f1c0168b9f1dee5234a134867811e4f42198c0bf1b6500b67e380e509563d3c8ad863910ce4174016901103623a2413fcbb327de522a016cbb1005a36cc8b186932436207c07284ab03b626540e2910f1d12273c5d987b3247a0a041068ef704d209fc19894ae805b0394255802d20d21f42433cfc71e9e456c31c8bb122c6207ca468ef710ce40440d8949d0fae1f34a458e8890cf219c40f4f4f9f8e2ec48b1881f01ca12ac7a7905d0d264884b588e89139e491c5d95221903e458c07284ab251e3bdc14087e520d31edc8344f4f97623f1c90d869f256d001e40d8165084210cc003853b01ce03e4b688f4ea4372ec48b1881f01ca12ac10e824d1d1241744e7869317661ed43d98903247a083414096b104fe3bdc89f928f22b618e4a4581a9038a49d4887511f84863a225d8d16322c22ec4374915aa0d33a245d9c031245d2ec640f916322c2) (q (ReplayFast.packedGroup 6 0x50e43578bbb05c61d7e6c580d31cb9137e03d80bd04064c741bc83ab275a1664a0b8b0325e50226ac58c0c80f702f418e951d04060c7405e84df06f20dfc1d585e1072e16943f0807b05a605445458a83077629845378b992a062a1203dc7390bc217c4593875f0a661664454950300f602ec33483310112064c42a48a98d8a2c9c9f58895264e36123f0d2b9072e0c7405e82030b4a137c1bf83ab0fc25554169815115162a0454289bf14c11f8695c83790e7217842f88b270ebe14cc2cc94210fc20cc433480bb0252215604683df0b9a1dcc159475f82a2562c54345a58bc217e44f992df13064ae44f485190ce61d0443f888110664a04973875b0b4a1ab48cd934513d9137e05e831d0bf2137c60c89f50ebe4f6a26fc0bd063a137c4ca8855115250e226fc31d017a0eac26f875fa57202f418e83ab132a1d7c42a955501760b4c14d868915d2367c6ce86e91b41137e2fc89f325be4ae44ca875f13d2555405d89ed05a6137c4cd4e4daa6651e2380c6b10e012c9e726969f164d393606f80cd01b233ca6c2ce4d2d463614374969c9c9b037c06c94930dee342a6e3c3c9078e2982612cbfd184a2a0a3a8c75108dd35ee16596a292df18544b74b81aaa22e025bbc5e10be24a0cad6812f29092bc65bb80d901be340a51bcaf1146d2f165e28d03018234725e2c0d3018e37aa5bbce4d01a635ea45cd561150d0f362ed83cc8ebf22e43af4995aa16036406f8cfe926b1d44b0e48b981a6031c6f348a98d5e22a41dd489d946e05444cd480791522a0a3afccff018234620bbc177296e2f122adc6b10bb258ccae2875e859314ccab2427781b233fa101c0bd0f1d05de1e4855a817b1014208840f0f160ea42f094db29d6230c05e8177237604441019283020224d45d68945132a11743448276840751dc092933915be494ca94808d11f505de1d494db017a230c29985e10be2080c0bb880700062b7c8db8a5f05925b2a403cda3212e3ed40df8b4a82ef27040bb89aa84070ea4a6d88c3017a080c1cb8727113a165c5bb8a4d11722f2c44080030552371c3639281236e44ac403909096ef20b40bb8ac382a2291245cc5970e4e293484b8bcb22c6220244ec3a929b6230c05e82030a6617842f8945100062b7c8db8a5f059220b44a2897d0e9a2b0a101cb77117102f646186c50b3214cc2f085f1017a22741014b7782a229640bb8a429173133445c489da42e53b438c800315be227494b8a5f08ba3b944a24a49872e292444087f325ae03ec5bb830ea5af0f244c8504ba5ae412a893c9c1140a1ac4339912d2c02449a266c4cd131d53a60a88a2aa9b71c6ca28cda301be425a9d6c71b25e7368c0698e76a5af4eb4af15163a502201a5d5c5190ce6019c3d492d695870f242c98a5a94df2a04a748a82817b080c0fc847f0cc202f2464c9bf138922e684680df1b311c0e0338a988ab70f0c53744cd879228b225fc5d909990fbe95a83af25e50c7638181250bc20c741f783970f1e2cbcb3c8bab257204d407b84bf02ba22e446485d90ab5232637e8a1e9173278c4ef96a713b112fe381812507de1e3c59785e107562eac09a928915860c5495c83790be21b140808b0329da12fc788877502ba23244f188b913ba276424d89bf13852c0e36281250bc204d495c85f126720e3c8b186b909822c0a8b1c1250bc204d4080849b0b3214cc2f8937725521e843f384eb23761de48b14bab863a514438d83ef0e061e3c0928b2f2cf20eac1bc85e126764a240ae92dd063a1abc16894391756096c9a1545187de0c74381878f024a2cbcb3c83790bc217c42cc948502ba4b7435794399b3e034c73952dd941a1bf44ed48d7930e40d44c791f72a691c0e46b855f863a0fbc3c785e1072e4ae40ae82d102ae40d44c791f7130a1bf43a095d50b2614644c08881110e0eb439c928123f621d43ad87030d5a1b1c8cd87891312157c95448d7863a0fbc1cb815d05a20eac0ab93e115f240d435792b52c0e1bf4a98889912f6235c1d683b110ea25fc98282d303261b1c159824f0a2a50e45884ac38942147ca1094ff26fe1dcc7b647638d92142c3b144798d5e11e246bc15702ba2602420c5d910810c760ae831d1455204e19692dc8ac7165ca2843898a2a1acc1c4431d87de1e3c46b839702ba17e486e8105a63a27943958a0f06ca17841688ac3075e0ffc40a880f102620ec3fd8749063a280c08285632a0647bca6d8a18a1bb283c0f1899091af56d42ef90dd0b32524409292b90d8a508409a84fb0202057446b8a031432126c339882113a543761f795b506ca177ca488125263a04d41bc928902ba1c6c56190dcab6b0fbc3c755b38ea2296aad8cbf52b9249b4ad1c8970e9e51e29edd6091519208ea1983ad16164f6c411559b875a50ca612c1e31151208e41192f5177921063a68840959b1d343938c251599562e3a794eeaacf28142878a22aa1735dc0698e4899770d943938cbb25ea0f4a53bca03144229dc50754b982ba262aa5ac5db07a54c6e2c485d9263552ce06880dd19e552be06b8de4a8671c9ca199336a5bf4b7c4c14fff99fe3ffc6b4549faba2288aa48c15d2a01522e2f091bb0ae2180aa3cc5d90eb9515e545815113e54a562f092950c0550ce45288511499509e0ae815712f54f860ae8157131d13d627a84f6a797348468981b11a21) (ReplayFast.packedGroup 6 0x180c240942f181e534c07b84ba8abf01ec2ac8105068e2b8a2acc5e125721ca225dc1090b2e047c3199542820b04149f085f9020a157c0ae8a490bc20e5c1b2815715f2235c28a85db0d5e4ad4a818891113626244198831093e12ec06095c30ab215849e94a49a1ba28aa2afc1050abd0fbe2cc888307dd256e441866b07df1d7c03a41058fc2178403d872908ba167495c860309020d1c2f083ab043a4c74b3c837900f617c41cb82d102ba041496e895b07de278a4adc6af05a204947e89607112e2264a9887f510ea0eb498287bd02921b1c2bf87890e9604d407b803926f20c3c0818c09290a4462082c10514551efe07d936b0f7e50aa454c20f094d2286a5e82b690ab25f4ab08a54909b558455847e1868e1e3a3afc04f00a647d2394c1250e5200649a54729824a4d2c9868009002e01343f3455b8b2e1c9c9aa942a81fb03f4541434787521e2c2078411080a156c1a38c5f105a28bc1b582cb02a22b0496a91bb17d203c49d745ad9382562c5b34347875217843c5840f082201ec2f885ad0e52156c1d4878b081e1044202807b00c20e5c38d875f0d620d1c25e9582868f1c6c1a3836b0596425a1a3d2b90e360d1c893475f928a14644a28b6726e6568a394c55b075217843c5840f082201ec2f883970e9e28b4a778c550b5b166446187e1276216b2381c03928611a5638189bc8ab70ea43c5840f0822101403d85f9072e1a5441687290ab612f43f0871b0ebe4b54a45884d091a512c405c36b10a91d7e86e940106d6339c52490968ab717842f892b9109a156c45494008ab74ae4426853b0ab61c6caec8f448ab7162429d92b9068e156a394ca2b16562f9496a93fc8d2b0ea43c5840f0822101403d83970d2a1d7c405845d2572251425e86b10fc21ca2405c5e10be22134454872d0e36202c1658b9913160dac84b480b928a4e3c52a475f8a764bd438d880b0d820dac1a34695880a1044207878b075201ec1cb88a1097a1d7c3f08a1f0d2a2cac96a8bd88fc317842f885330b321b1446185ad08ba12044a294ed00062b7c52f8e1a8d2b2d8c55886b107921a523afc74d0f1614ec3f092d529de1d7a450c5e10f1617c495c884d0fc22284454c599118616b2450ce5d143d21362f081252376013c9a547e18a7655843f0480b8e9a16242ec94792b2222443399299128a4d4c35886f121951ca638d95828d2b0b2c85545ad910614cc03c8075168e013ca6c455b94064b5cad944db8bb21d342c494792b222244339929926ae552c549445ba572177c2cc895f250616bc8e5942100ea0aa422d870b1f61113e1b58bfc863b30443a6831c885b176c29f8b9324da16b4a02431d98220f4c2168c0281fb2a04545850f150d01ee2ad807b063a03f4227931d09bd03f607e831d0ab601ec2fc880b25bd11b69ed8c18889f156c3c7442d8d92228423c40fd8ab601ec18e839711521e3c26f931d06d6021e59a92b9069627d44f488bd1182260c28c86730b26048c2f7806313de1664a1089ed137e113c05089c509b60f7caef888f08da043c8ea94a480c71d3c2c986730a3214bc2ec8b312bee47cc4ad8891112e03f417c80f9085a1ca43928803109a4dcc1ca80630d2a021c3084ae382a22a32454c55b00f60c743c784df13e64c74405c15101791c0ea778b628ab70ea43c58411080a01ec5bb84bd0ab61c0a3ffc99303c628422adc36b0bf2156c3ff8855161643723ffc45d1b4225122adc55b0bf22c2c3ff955f1af51ffeb09897c8ab717841cb88a90ab51c0e5bb84bd07521044381845d128a4f8c6bd470380f61014208878b07522ddc25e87ff0e062f9c58594028e0701ec20284110f160ea45bb84bd0ffe2b8c58593fd02a22a8c3578a590e060b2c6c147ff8bc21ffc5e49503101536863588d7a8fff2c2c5068a2b0ffe133435790aa97931784454875e96ef0ea43c58411080a01ec6d0836b080a2f24585807b08221e2c1d48da127fa01ec20284110f160ea46d0839706962f2458583671f6a230c2cc92b902a229643818b7714853ed63a78e5d29de315272ed56127e52f2603d840508221e2c1d48da106d601ec20284110f160ea46d092b917ce2b8e907834b072e39741a883670b32230c5e48b3b15c6019c5bbc2cb0d62433c5bb8d829cbb0d44ab08bd89b434ae41cb83470b3250845818b0b0e0236843a8ca2f14061d4450c4da18e02230c2cc834b06d236144e089ab05961ac48678b77219536163a68b99130a11bc4c44b998e4e552c45188a525022144af1873f12891c0651689bd1456285c26687ff0e012c0e405885506a6279c4ec89dd15d31d34237480b945a26f451589e3142e1ffc1e18700868f4ae42f0834b0ab62c2c3f0872d055a0d1c5178a03271e26421a3c72d1016262c511938f13f90ab62f8942129fe15a42b6856f0ae256048f883470d46199c15686de901717643968a6f2b22202c8fb4a6f9382286c5028b3105961ac4ae2952a9017176491c83c90246202a3f0c71b099a1ffc856455b8ebe1f8442a855b06a614644ec485586a627923f0c35313bd156e1a989e7135e2764339855a8ebf1c6c51689e30ffe0f0c85644dfac9246e2101d2c913ad02f61b58a8a80f701ec101931d017a0c7426f8bc306f20b8c4b592890ebd137e03d8203263a049405e85e1063a17c41bc93ad0b32137ca42896b2512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178499883a901f6181c617882d0a7e13ec2158099108620bc9f184b8820b050c09f807b0bf2041451185e12662078c615871b156a019c3948ddc820b050c09f808900f60e5c1a383a9020a16b21a3ca2f266250bc1b580fb186215940338f4082871c9c09f808900f617e41cb8347272e078c2b8814308f2224444b929910a24cdc1d691bb149a262a0a1c07b272e15c41d4882d028650021a3c13f0bf2078c09f85d70e4e022403d8397068e1d3497a952d0eba224444d9299108a4cdcae483ad26624e5c2b88119237626121a3c07b272e0ea42b8882d028650bc4c84143a5aa46ec40583ad06160afc846410580c601ec04c8104827f018c0a1813f02a2284209fc14300c60e5c09f83470e9a18cc3ae889102a24a64ad7434782a2283a0a1c06307a602240a18aa7188a284496a908117a9050e03183d3011201ec1cb81430bc24e5c30385690ae20d1c4c3956115490d1e96a91bb23de0eb44d6874b0e4e1da445188a525024b14a3c8a0f16a22f4a0a1c06300f6265a082c6b51d623ab4792929c811301ec9c8808900c604145fe8c0d00f64cc45f8842b13e6019c2f08151151604943948b711b850416044807b020a4cc44f495c100c6143c4f5410580f64e44044810500f60e5c9988143183a56c46084143811205441cb8143181e208c54341438e4e0224a17810580c601ec2fc8c010e4e30949cb81250ae216640a483d3075a49344528851089e5442044c08902ba018c03d93e1141a17849cb81250b3216745b8871b143e2804215918c811305742f0806300f64e4430280892ace56aa044c07b0bc24e44302872d00c60e5c65d85e100f64e44302806306ca28bc3938a7680c7177c03d80890c0e147c27d93970ae215bc9c883a9239a0e5c1a3868f020a12ec0318a1f1402285c4c789bd0bb202843a786b10ec222443e388330286141446f89e280c71a3c03d93910e360e5c25f85ef09b626e44a288b1116a19cc3a7812300c5136e16595e321a6226420188752c7a1e1a25fd1f712fa58ccae295e289771a3c5018991143228ac41680a110022794b1586c70a0a20d441d88250fde4be4a5589a92466274a082c68f00f64e4438d939707520e5c082815109762ac452c874f0bb24dac358940689770dac89a94a300f22c046ee41058d1e160c03d939127fa05445568ab315360dac07d806702090d1e2ef807b0112181c28f93970ae24e441d491cd068e12ec38087511b0a29bc51144bb87524b54092814916060eb418582c721190d1e2ef807b0112181c28f93970b064e441d491cd02a20d1c1cb84bb157e213455e44bb872e12ec25f958b156912fe1cb84db10aa0dac82582cb211912ee5568ac118762a6a1a3c07b01124e5c2b892d5024a15640a4968b08060c2c1638d89023a4262044c08909760d1c4c1807b239a27a42f789f30ce622f4460839713ea048c3a7831d13de018e0318e4c868f0d1c03d91cd011212ec4f489f32d924e5c092851f0ae205244f683e311910d1e25d808913e627dc03d91cd13d227d43a6846f068e27b225dc089097612fc9f0807b239a022425d84bf0a8619cca808157097e156c18e898a8ab71d3c1cb90351c9912fe03d91cd2d924e5c09287d50a3e15c42c18599029247bc25f83ad07c6027416883970ab627744138a168ab70b441cb855b13a21b34282883b102a59e41ff455b8ce626fc4e989cd13861cac49e44bf940628044ec893b13f912ee168808900f647341cb84bb0ab6150c0ab85df131e26444c4851f094221ec25f898a8ab70b4403d91cd0a16150c0ab899310de263a2a1c157130912ee04485df00f60e5cb649397024a147c2b8859902920eb425d8a171432286cb568a1289770e5c1d6812505a212ec1ff813506ca03dc5158a2d1082287a25dc3ad101e20445999281293e28ba236c3df061902260ae808908da019c28c831d02a22a2c54380bd0ce603ec3d48740891b507c26f913488db01ec8e69520811301ec9cb85990ab20224033871b1bb9022603d93970b325b2428f815d239a0e5c5f88beb17da02245fa87d517720d7c3958bf308b71764a8883410a850d1e2ef807b1629030e06180dd1e1505dea7c8176863b01ec9c841058ce616543d485650e8902261b586c90ab5021e28c8dcc80f7021c04481050bc20d1c03d85f90fc227d496f88bf13d60494394950313da2e744e289b10935021e0448347020a1f8403d831d0ab227d44f983970f32275c04385a4863b15644c1408982a2116c2368105068e01ec0308397011216643f0831d017a2a2c54183bb256a165c2ed889b112e2f7430687490aca2a0408f80f70d8a1204a69431d8bc2166403d88830a76116c2368105068e01842f88125263a1ca4362948509be0de41d5845d2a0625ac240848d043a03dca76933900060aa424d86e1063a1abc88c912b2c420b7c7d981a918110c7626f8bfd09762eea044c45b08da04141a3807b00c20e5c18e8089017a2a2c2af8a86811318cc030931d09be02242cb855f18fe2ef218ec46d08b604142f0834700f60e5c2b0872926fe540c27d958b063918ce2ec94b48ac322e4547445b82a201ec2ac846d020a0d1c0308a8b017a157c54392b91502146433987410f5203dc22d455f8b2e17643df446d820a0d1c2af8bff0bc201ec03085f918321e3c236931d0e522f0c2ce835f0e56) (ReplayFast.packedGroup 6 0x47ca07431ba7ca0e7c6268dc907a5063655c81e31879047e085818d06360d041ba8ac3031a047c9c884132cfa042c18d83410b2e0dd41a5806502a22b0433a82cf1ac62ab4b5e932e823f042c0c6831b06820dd4561810b031a0c6c1a08597069601940a88ab301f65734440888923b618342b1811f154a159495c8bab15350d061ba89a9059e19d42fc90dd2572280c03c868900d222f218dc31b0b2e0634085837507520d2c1bd967d27221b14209834102a2291c3938bcb27a61b242ed8a3d0a3e28ea1bdc31b02160dd41bd815127ca28fa1bdc10b0e360ea41ba839f0682104c8b2431b831a042c1ba83a906960c6c4bd874f073e0d0433a84131c9a4e444c5431b831a17e408583750752078c18d967d272210242098341133e0dec4d543418cea0b3c1a0437ba5720f2403c8af086830e7c3e7431b831a042c38d874f0bf2078c1ba834b0636268c4cf839f257253ec726431b87520b3c1cf9165061f104c853418d861e063418d430f84da06360c6810b061e0d2c1d483750682165c2f2815114820e7c33a80652746581c440888711122a8494091fb0c1a4f44099875b0b9203dc35684d3023e5ad427d8b1d086a2a5a1a0d64509da45ea187c18d0bca042c1ba831107520d2c1a0884d131a0e7c93792a510fe220494c87f3250204cc09c954b0eb603dc2e58a290d5a0c3caca96b5251a05d4209882486830d2c08583752c8a0d048bd418d831a0c7e136831b82be2052136c80b144d06360858375031a057c0a8855f148106361ba818d0e9e0c441a5884d143a19d43fc418d8baa4b9c44b95d322f5042e08594430216507c0c6826d27fa59f418d8b2b157d0c6e9c884090bca0ea418d873084db59f4515898f0c1228b20c6d40f0217507c1a5810b031a59f4136859702a229f453f872727a62f2c2ed86c70d9229cca7f8a7484db17e44c089e703c6552c4ed88a525721d244ec418d82160634aa48a78831b1fbc085d41f0bca0ea40c6967d021604240a8831b04da20f4560426d821259f42cc872b0696293444087f325020b8c1cf883d27be4b9c87380f7022e176c1368d8d12b62a9a085d41f2cfa0d2c08589910aba264a085d41f2cfa042c3cc9360831b1cac1a5821d119204242cb88d711be2ae447388eb0e9e0dec0d493d305c60e7caa185a10b52168c1c8887f110213641df87fb100614c43f99281063e0e54184875b0cb21a440c6863d0f4d237e0a888c891af057c464c863118305645898990917b37542098d809173178495c93312a062a8c3c58aab2a1e2afa45ac15114f922c60ac942c86374a2418d82ec8ff30e7c726445b88b62ae43fc8c4e88b71cac1cf879908b62aba441c88302b22af2441c15924b22ac2419c86f1066146c5728bdb0ba22002419c83315c228d2437cb130e560564559851b0ba25052431ca27131a27843cc8a2490ab215453c83c516f521561e09292909b26941ba89e0908303dc927483ba1e20e1c8324835aade0bba2aec3c3107a157499147cfa14e1f3c8504833ac8a0d061a0926e906317242dd84ce905f1c9c9f847ff8ffe28b2413d0af1b7a03547494825898e099a2a0c58b0a81157e55b8ab9155e01942af4823944a26340f18a0a90432f7c0f18bce902b054455c4811a7662902405c1591321201e0ac89929003163c33a85e91b7e1d023fec7270e9a548ca8847ef82b250da1e6ca2b141a1abc1e647e19dd62e920cec19d2cb91f5633a835d22511b9e373910e8f930b3c1638ad08f8f45cc1c190708f7f1ba485e47a9a41217323b0c53326051d46283851713f51d2e0cb82a1172d157e1b5855e8e8b0a949e24715835240422d6c23d0b59137eb3c84de8acf159c9224701822a5852373c40521351ad603d87968d4701ec59146958b6259ba303c07b0265181615e90608bdf17749f5412d8a6604b2031c063287916b66fc8e088b4b3e6c35145958a3220822bcc62b0e2913ae2bc84ea8ac3518c663455b87324a9a2acc1af1b25150e059831526f914fea3291870e791416519825c89b7054c55044bfad1a301225dcf512826481c72d44b99f5241fc9db448d876a371a23cce4504863e22236c6b129c90c2e236830b0629113e2f392eb0f490d1e1f086e6863b01ec58742758baa2b6ca4a41058bb623f207ec6992ce10226431827480f70224031807b072e03f41d4967d0e361b04082882d235e1abc1e9958b1369041607e83a900c61b04044967d020a026418e86b50e363aaa18ec105013201ec07e808900c64cc4b6484fb2cfa1a3c18e81512abe280c3fe8a20863b2acc54d86b30ff90416031807b01fa022434793970ade5b2408284fb2cfa1c6c26d430b8db616c207ec31d061603f4a2b830b27c203f618580630bf20d1c227880703c603f2227c0632922055c0ae88d6868f01ec998430b8bc201ec0448b1926621ca41bc830b23724eb2185c08900f62c641bc871b091a1c6c03d836522690afea708d0e8287370c68784b51bb104fe0d88d64820b1f24507408980f64e4409f81050112018c1cb83a90e9e050c34a80990616287c15f93f28617026435a807b0bc2181c27d9331089e0afc0a887fd15310afe03d93970ae24cc42f092d50e5246eca0f840306160afc1a3444f8ffa28021a3d50b023a33f20a1ca0d07a642045e892d5288904fe082808900c6310403d8a2b18a6)) (q (ReplayFast.packedGroup 6 0x17496a826c80bb01941d4810b00ba041e3c6841f057e0b6433a86892d25017603283a927a2172c2df85c50bce018408594bb0e720f5420a835b0f120b6433a8ba30d120b541d4813301ee042c03083d5082a0af49e885cb0e721e24363835b0cea0b64a5d81a115b217142f385bf1746099435686ff10e2476c5eb887910c249a4032868924261724a8d810702024834315857929ea542443b948f00ba13ec2c1947b2b120e7c884410780c24b540bd406580c20ea408594bb25aa0194083878d083e0afc16c826d06e6057c2ae410780ca0ea409993d10b9616fc2e285e700c2042ca5d873907aa10541ad8789057a0b6433a86c703422e8c56c926904ca153c35694f708c61bfc43c8861020e0b561b9911122120e0c8234107944e288428d90f280cb0ea49e885bf0bce546c030810b29764b54032878d0fc2107c15f82d90cea0b54083837322524c8489a42d58266153c21a93392d6a10f439a82fc820f01841d4813300ca4b5407b8107247205ea083c807145101961d4813301ee4f442e585bf0b8a179c030810b29764b5439c83d5082a0d6c3c482bd05b219d436381a117462b6493482650a9e1ab437f887110f2476c3068bd702f6057c1b98065020e2aba0bdc98b02b22872030c3a902f6178494f831b00c24f3418d8061116a05ec030831b02160d4c1d4837b0e9a0d7416a959b08290dee0a88a7e86bb165c1df83ed06e60d6a1a9c10b075259f43c59331057e46641b9867525f90c6e03089e500c2278c0bd80610bf20c6c4c081e313b50c6e0bd806106360ea42f0951b257204cc07b835324720d741bd810113bd0dee1d482d522ee1d349e8812725721784a8d88bb13b20094237944913b90d7608583ed099a0d6c16c86750d12517474680d3018236e46408efa86a705ec03089e706370ea4b3e878b13c64cc415f91990892276433a868927e901860bd85e107524a7c030430f93fa10ec4e64063942227545ce8a1a80c3018c030817b06361e2c0a8830e80c70184515806113222d0c030817b0bf22924030817b00c628ba1a7c0651b3a04260a8868a80c305ec1a9831b0f1604241a983a900c204cc1d480f70b2e0d7c3958a4d264622241d6860d07220d6a030c3530e5605ec18d878b00c229340a88881154e4a0441c431b8752042c998834e80c30ea495c835d0f160184084cb2b280501861d492b906ba1e2c09980f70212042c1af859706f60c6c16a8415132a0eb403088ab26e90dee1d4813301ee0d7c39592b906ba1e2c0a88bab15390d76085834f869e0afa1a9c17b06ba0dec2fc87ff06a60f344c7435386ba05ec2fc837b0ffe553407b835327d90dee08583a92cfa1e2c99882bf23321124a3a86890faa4e941ca435d82f6018c1d4837b07b50c6e08584cd07da517416c834300f20d7418d43db945a1e644c9406387524f442e585c90b8a1784085967d082e1e2c35184cd2d924e5c28f856f0f021d14031825720c60aa42b143bf82161334a2e846106850e46084968e86f74f44090839f24c10d6e0858f48869f06a41ad8065153d0afe0858343083d0326ae382bf019203546fa42c1a01235940e18f7282f70ea40bd85e5253e503c0bd85e507524a7c1604341821657b2160c2c1286e0b04431834115720d7c1d4810b073e443459290ec86830b040a888628583057ca37815f118105ee1d4810b02f60d3c16a82d90f1a10641d683ed0a020d04160871b28da44d21a7c17b0752042c3c6841e8683196453342c1877e0b041cf83412ac22cac5ec4341943e0dec50642c198860dec62a417b8752042c0bd82d506860d0420c83db069e0ea4085834108320f6c160434182f60ea4099871b0216102c1a087bd020600fc2b1434182f6102c16c83a90266183c1a182d502160b0442a85a3063739ac0698d98858305ec1a182d90682503a0bdc3a9021610541ec83db05820c6c9e88133024e48fc081817b16790c6e231839110461cbc22d831b18b10e461c8888285830ea40858415083e1dd41ec85f51fc20b042f385d1026600fc28282668e5f208453c46598e3619645f08c4f16b6317232cd4110c660e7c973910d11220d4c94c933517c50efe1df920518be2f94620872f2a8d116e1a9845a87230e441df89ca87230e440ac8a7c87230d4c437434f8b46215438d969722290d061b4883285831c6c20a83db058220442d182cf212d0b061608341077e0d3c572851b06d220021a7c41507b60564522835d10650b061608341882a0f6c44142c1882a0f6c38d82c10722425c0ac834f14690b0620a83db0e3605641a082c12d0517462f393d12a36488c2e4821b0d3e58c4aac434f86d20d3c53d45a386d20d3c5ef45a195822a6c535843b15791596518821a8ac73e9c9448d9a882f042c3c584168abb2ebc62e878d0cea1b2c8949359226509ce13994ac8a6306b46a745139fc644a40e18dd489db1b2c9e092fb26b913662ef8602899b01ec20a841f0f160fb21dfc5d30ba20f4a1caca0d143e280433b8dc087230b3c1638ace86f7144c5b54341948629045898a34861f2cac560410b8752042c96a8847283d047e38d8c508217047c9ff811f02160dd41e58341023e042c1d4830f06f60e7c9c8841306ea054403282cf117201e46bc437ba7ca4fca187c2cf073e0c3cb3e9391099a10244a4430f873e1c6c1878c508683) (ReplayFast.packedGroup 6 0x3dc91c835f06e20ea441683db01ee2f5c8ed8881108647ec4a2811f0f8227021edc60706bd0dc61b88471023e2dbc4de96db14b204949518b2b16750dc61ed83712d8d0fb61d1910e87b70dc452c83cd06bd0efe3de854328ed0dc61b883bf06be0ea408f85e1105a01ec0a995d114ba226c09288452bba04da1b8c3bf06e20d7c41683a9168a0fcc98f43bf823e0d7c41689c1076a0e6c1df411f86be047c23883cd02ba293a1eac07b26e1047e1af967d0f1620b403d811e86bf0d7c92b89ba86bf26ec41683d516722da42cb90810f32550c1af8a571102494c3f9884087ab26ec96a96d4879f0f2449a924c877f20b4b5683a986be25141df967d077e0ea4416847124ae25f498e86fd135d0efe1d4882d0b3217e43398519077e25f44e0872709da1eac9dc88b71166359a1dfc0670ce611741d4882d0bba4e443c783bf0d8222541e78b5914ba1abc3948dce879f20b422e940b0b32505c28c8673075217e43a6872709da1eac6b38a5106d6176c357874927290efe2cc9421062a4e443c78673075217e430380f7077e30ec2ca890914ba359c3d543bf96be1c9c1b58baa8753166441685f902ae11c40f1967d128a0ea4a10815113822ba44db43a982a226d21afc35f077e0ea45b083cd8bc201ec94f435f87522d8441683cd16ce1d34238894516c6164c6108a5525aa26e459b83c306be296a1e6c3a916c20f34238868f184229521e6c82d02ae295498e8b630dfa2cda1dfc15714a90ea60af89b8868b0af41a2834e872b244c110823b20f10e46ac28a8886f737540d7902086cf18f42ac435d8dde1bac7ef901d035e373a1adcb2d21a246a437d919c86a70d4c85c90c30dd643121a9c3530dea1bbc86443538f7e42ea1a7d4dd0de61be48d043458de21bec8cb4343a31637143ef8d468683343c71081c71d4d0c6e63d8c92861f128c26942d9848a433216acd2b1a6608bc5a942c3846240c215fc5e30ec2169437040fd8bea0b24b0185cb01fa1af2156d1e5250d0a1e147828d0da509b67f691af04863ac2100c59128f5069e5138c5d16562f820d0c1a72a350636006802301de0d12085d46904cd041e6c582fb1a7d018eb148eeb0fe1018633b8c2e80bb018c085806100ba041c1d494bb0bc24b540c68abd158229ac39382c70d96068455282012a062a6c2d09599075a21cc1ad88511735080603092d5031a018c02e810b075252ec08381a1154a2b0453586cb058e2af455680bb0dc6028c27f8dd31dbd06865358ac125720f1c2d0418d831a017403080630bf24b540a88a48831b0ea402e92b902160184a5d810700c64b540c682d9068601e40d094e902a2280c4e992d7087506863448a2f18be0dcc1a7418d8752017495c810b00c252ec0838063082a0eb40c694e9034205444e941a1887606660a88a02831b054451740638216018402e92d500c606340cc82bd05b20d0c0d088b904d9068603092d500ba042c1d494bb020e018c0c68199068608042cb837303421c9c33a874710fe220494c928126a61b2c41c8a6483432a9c1cf9606833308040c680630216018402e8107075252ec96a8415075a066453481a1157d08060c680630216018402e8107075252ec96a92b904020b641a1826d8d1201e41b3834e84034ae420a83ad033229a455f8a99058e1b2c1cf8519214a511c84f4199a86629b4163839f06d6422a0c6c063031a042c02e8061075252ec96a8107033106860bd8aa28333264c4c3817b12fd0636085806100ba041c1d494bb25aa4ae44c78993130a1d9c4bf406382a2018a083c3d50d45018e03083a902160174a5d85f925aa041c16c8343031a018c3448c3700f219dc0348dd50f16102c3ff8db9079e48b2031c5e10bf24cc42ce95030f16180c03184fb0e9a06640f182c3139106664e88ba1142e28341e78892831b041c16c80610752042c02e94bb0bc24b5495c93d10b96565c03c818d0a3e0ab420596c8831b02ec1cf8d58820f01841d4810b00ba52ec2fc92d5082a0eb41ea8107033230dc3ff96910319066608583a900c24b5402e94bb082a0eb41ea81070bc217e4a8180bb00c606340f18a0713920e7c8eb418d93a205ec50641078fc24ae408389d114020e7c04f82c70a32427c769851f0175041e9e885c92c6204cc2f0951b020e171495c818d266e229c3f688a510a21c9c07b920b22ee17c418785992a5204540cc944f04021d7c39d8735284a098c10282870e7e271a0c6c9d5140a0b1c1cf953680bb017403092d5281d05ee9af86cb058e4ea2083c5e727a204cc2e885c50b7e172c020803f0a0a5ad2035c36b1691017603092d500ba01ac0c6815f04d901ae02e83a9021605ec296806b0f1a107c15f82d90cea1a248a1919480d701740bd852d00c20ea408583d5082a0d6c16c86750d1201e40838373223a36740358c2282f7017403083a902164b540bd878d0682107c15f83ad05b219d40d0859706e644a4256912f0e9e1abc9878aa702b230fa0d0c82311f2163ca3d885925324cdc403417b80c20ea408592d50bea1ce41ea921306b6041caa6817b0bca166ca8d9417087905ee0af81510abd041e1d4806107aa042c20a805d25aa208c47c858f28f6217c43a87230d5e01960ac898680bb0ea40858065020e019403083a902164b541ea841506b60b64344805d06e601e41a7405d80c2))) (q (q (ReplayFast.packedGroup 6 0xc567f7823d1c450b6e826912f046239e2130c561283a3e7210fd22b212a595c47d408584c2047a031c063043e24ac031821f117e0dac04285f902da05cc497933902aa237416d879112664fec1cb931285b74c74589891084d717542c78acc843f058c042c085043e09ac4b6815711d20b6c48c86fd12cd0b6e39c816f02e60f84089834884d7021403d821f00c605b40b993391f4e0de40ab931d02ba22b210fc063124e021445f815100f6018c316816d001e186c0b9801711ba513459783791ded0216031821f010a0f3446e8151117d087e042821f04d60f340ab88ad11de50cc479428780f604e2135c063010a0f3447b81571265087e042807b00c605cc1d6821f1266156c1d9891d161623da10fc063076a0f0c1e383c91222242ca7e88dc810b018c4938973076a25cc04282bd00c6249c10f896d07461d341ff880f25321da44b3408580c609ac042817102da0a1c08f82610d5a25cc49383b512da0d2c16895ca850f018c135817102da1e4425c427592ea3d7a042c08504d701ec03a421f86ca259a042c063124e021448c8791119a0d8c909817102de4134804909904d6243c0a983dd11d10216031817300ea01ec493834d05c61e4486f407582e205b48bb9465023d018e314861b00ba1af403180750822021203ac07500ba0d7c316861b0e3205c40b690d320fa087c7f6408580ba0d7c0b8816d1c3501d699c816d00c610340b986290806186c02e835f02e21af49eb836f17160bdc1c58f8680c701741af817102e602141ce862902da186c13a806300ea3e8411586bd2a31021613a805d06be102c1ce808484eb01741af862902e205b430d86bd1ec9021602e835f02e205b40b98fc721d241747c182f7043e101c373407580c601741af839d02da0e2c56b8413227d018e02e835f073a05c40b6817320663dec17b90410826469a011c613257d007e0088171277d006611f8f808023006400894eb003e2554494401f82c61b3c00cc01f00ba0044a75801923ba118200fc05d06be0044a0b859b003e00640af88af118a24e4463845b10b64a04aae401f82be236200cc011119e505a008c31500c6007c00880190bc24a1403a86190c421a04042862b0e2e108c8d58ddd231a11a4236401f803e018c30c862707621aea00fc063062a189c4a3801f29be14841f98b651eea1e7ca45401f810a018c4a3807b0c56186438b83152522008c00f89410d5e0e6c8af401f80c6251c011801f010a018c03d842307361abc96c914508562582011c61900c60c54948808500f618ac38b8951129e24dc339839b22b1007e03185f90022008c00f801912ee25440f183cd2a0d021603183150846189c30c80851262258c02e835f04ea1b0c4a8890701320e2474b85210856250213ac0630c4e186435e8946810b0214031807b0c56186438b80110c4e0b6c20b89210d7601741af828704e9105e03183150c4e18642ef89470a3e1af402e937e85b7018c1d8808500c618ac30c87170c4e248435d805d0f1624148d740858956018c03d862b0c321c5c00886270d760b6c1f9808500ba0d7c143c90522be3aac143823903060b5c86543f38c32189c35d806300f60c542138521239e3dd414d82a704c50b6e30c84ab0c4e1aec031862b0e2e0c542118275010a1abcadd9291121a4c540fa90ca84eb186431386bb00c601ec3158717003e01741af8905042e457c83b822d1d55021649689250a1e247a031c06304ea24c416d8085124109d60b1827485b7189c30c8f090d7a1ab4255827500c6109c2f3843b05b625844bb892d0a7a226c2a942db8c56186438b86210d02018c3cb91ab1d62236c0d48423231a18dc10e8673123e10bc2e782d101023fb4869824920f909d613a8f0900c624a4168862b0c321c5c3cb90d304ea189c31086bd049a096421d886d122909d64a6897100c6021631586190e2e189c35d87972585018e031808500ba18ac30c8717062a189c31082750d7a239428e895284eb018c042805d06be18ac30c87170c4e25343619184810b25c402e86b106bd018e02e86270c321af420c80630f1a4774482847080c7017431386190d7a10641af806311ca13ec042827512c102162ea858f0bd2216c940949480c7017431386190d7a10641af862b004618bc4828471010a10947ba886900c650643bd83f30826104416d8287288207449cf82f10a3643dc1c5906e810b017400f80110c4e186435e80230032021464d83f2810b14b402e86270c321af420c890508e2108c310840b08220a1c969901f010a46ec20b44718c56186438b91ae88df179c267441980ba0d7c31386190d7a106404c8f0912a1106602e86270c321af44bb835f062a0b2c23788e50a3a2504339841888df017431386190d7a18ac38b89071d5511b60ae88c487b70f6c9774463875a48541de446192d213f4476445b8b1a1432224c4651b7110ee18a8423084e179ca1f441fa7de09ea20cc15f1196231446c85d908d9105e7fd8837115d0fce02e835f002218649248e1a87b74094b218e5a850f047c313801f04ca1cf4143821684c73ca4131811e87630c5421184272d7509d62c28274872b0e544899031045e43321d4c5c90b76148c267426584ca17b408f437187660ec4536411f823e2cfc1afc35f25aa047c416815f0ea90d7eb6b811f86be20b41b883a907b6) (ReplayFast.packedGroup 6 0x4a5c044835f08c2179cab6800d175a4f1c1d882af05ee19248db812f0d361a746d9831308e231aa006c00d00ba4a5c04485e72ada1184103835f00f60e5c35691e52ac61934963954100761af409a869d024a133c27d8f35123611b408b880b0eb6226c43092bd28f5003602e9297011209848f292c7095a0032130c05d06be081c23092970112179cab682fd0761003602e92972aae1184103835f04c2004402e92972aae0d7c230831b040e01ec3c680890bce101459480632ac61934963800d00761af495d813505e61a6409296711e6a11b448d811710c5118602e869f0d7a47248db8bb5040e4d0c06c8e1f084f39dc17b8e648637017494b82fd063510962e692eb0bea1b7218dc08900ba179c2128207252e0d7c25c84a9063604d2212c20700ba4a5c0448bb50c9a1af434d869d00ba0d7ca6185e708c23ce421282231d610b266308cb3044631e2103c05d16524a5c044835f0822100c1649557097a2ed49ce864d258e07444b282d7102e1a742f3819d026a1184092833f084e44d403d8207281d12f602e92970592555c2088fa50fd259d2164c05d252e02242f182c9095a315c02e91e508221514b3a4207840e4f52164c0890bc6104402e929706be4b1c09782c90a920c6e3f48fa48593580c16486bd0d3e0c6a256c5e305fa1552238c223190d0abe9e38f1d175a0bdc17c82ae88db40f470144618bce10ee7cd8742884f179c212cc610b9a248c9068f3487730ee45c142c1858210940db8530884b36940d78fb687af17cc294836f19bd0c4e6378c83046a3262157cf1b044637da142c9171415090e7c2823f1c8105060a0822718b505067e3822d1c41043e0878fc71c4209147f4410f821e447c8b0410f848208fc75640fb9fae08fc74e408980ba0d7c03d828516aa11842138243050a017425e835f08b603ec200805d06be0a1403d8b5501120aba07dc05d06be0a140a082e3021e486407d807b16aa109c121841d0626492c1eb82ae86270174212835e81f701741af8285084e090c08780fb062646cc236814105c6109621d842488db0174142835f00f611845aa4313850a01741af80fb080a103c03d8b55084e090c08783132432118696a82af855e0ffa189cf35044a42b41c5908681f7090c087831315920174471840f1e9a1014925888f084e0a141af80fb2abd0c4e02e835f050a043c471840f1e9a1014925888f0282109c12191e500f646d410c8313127e514a189d1430a5a42fc11e8e8b1cde0c4c730445b9c8610ee11282311cb10e2602e8388884f109c206841100ba043c142807b06be2d540aa843b25aa48640a082e306a2437a21dc28500ba0d7c1ffc6b107fd109e142805d2abe0d7a121c28500ba0d7c121955e8847108c21282f90b5a3c9a212d02f1c65108e700822504620be47234243897a043c142805d030e5184a2f803b084619441af84251c02090c2d68808884b0174a2f803b28c20d7c1218117084a202411e8cfa884b08941188cfc884701741af840d05ae492c695823108463ffc08b8dfc8847046408e8cf484870174a2f800b048510661118e5685d740b406c8e3e850b017408784bd08320bac897840d050a433220cc05d021e12f41af8411081e464ca30945f244a002c001821904db3b941e382f904d9105e8968f5905f243f2203d0cb1d56088c83b43c7a10a398c111903a85d746bca3092251eb60be487f428581b23ab2136ce011e5903ee02e835f028203ec1a88e03047a3cca10fcf8b210a08d4731408980ba0494a3b92d511ea087c098808882831acc3588bd2821f01741af814104da435c175810f245612f403d83c708225b64a048284878f01748e4922700ba0f241af42eb80ba0f4498c419d8b6616fc09a410f8022050402e826d2392435c25e806300f60f1c208840f0f1a101c00d810f05d60674109440780ba0d7c8ea941a878f017413684bd06be12ec71096d901823af2136c141097a01741af8e1b0822590402e835f1c3610345c58411060a09b41e380f307e7494438d426d80ba0d7c934826c878f3cbc1148e02855f0554aaf414180ba0d7c25e81411c3610449eb840d17160bdcb2040fb80ba0d7caaf80fb171d05060a0840f081a017425e84bb06bd090e0018218828301741af84bd0282090ca0496d9082248ac03d82848283050402e94092db2104491584bd00f60d7c142d53f186a0dbc142414187e60f1c02e922b097a0d7c203813123ce04bc6468417083a1734b2b870d011623d4ad082af0ee64e1420c8f991f223acc7058f932abe050425a836b1545106625e805d06be106411e8e1d0dd2386220ccfe50de23f7a203c05d06be3c742039483047a383417c8e0e880f01741af8f1f047a545a121c4070832090c8728e488833421417b9092880f08d465043f3880610041e3805d245612f41af83f3080e106464687e4883304bc78e8235046e520ca8b4407878e0fcc02e84030802101425e835f191a3e2c20381311e463c7417c8942880f01741af84bd0806105c0018a5e87e70174b3b83d90f6d0f1e02e84bd06be0f1c1e183f3080d105e6428c8b18d1101e25e805d06be103ca0943ff8d662a921f9c05d06be12f41e383c9879208d412190ca87933aac11b8e58878f10342088fa487874d0c302923b1ced0ec69da93c68713492c16b88e286df142c28a851b1865)) (q (ReplayFast.packedGroup 6 0x9d407b858b82aa1f7c2c5898b13222dac4c648078fbe162c4c58991230626322c5c1610b151f7e54687df1305200667482748fbf4f94543458b80f62ae49f28aae82ab01ec0ab880102aa302c60a858b0fbd200603d89f513de460c4f847fd8e720d2213ac2752201198632d866105651fee41a80a704a6096c12c805d2ade54ec3f4920d24a24f243fd83610d6a0e54b3a832305620acc34c86dd09d216b20e6c1cd03911fee1ef8321091a33a4b3a44ad895a55bca7e82ee8b5b3a8c06c90c0895b017435a84ad014e16b23dbc5f729fa0de426f8ccb0ed732dc7d29577124516b6059807b0a5233a48cf44ad80ba096c2fb9329024a47bca3b83e30aee01ec246837905e632dc324813124b90a167ee8f5505fe43e2053c07b00ba029c25685150b5a1dac1b7841b00f613ec8e8815d05091dae2d684ad02ae029c27d807b00ba1464285876b0ff658b454b476b80f650a4614880700c6166c3db84350cd64d1c07f875b8a8616ca2d6c163095b017403d80a7015b1454b30851b17f658b440040a78a36145402e85ad014e123427d8259015a106c05980db187102b602e84fb014e01ec2d683970d8e1ab42568c15182e1d3c3ad8a892b1a02b23add25f2cc112b625084ad01660494b3644ad82ae1b1c356807b072e2ae455d874f076a02b63b588a325021d6a053c5ad014e1a64a9d86dc814f16b434c86dd0c3e1d5c2d686990dba01ec02e879304b6029c30f87fd07ba0bbc154968b1f49029e2d686990dba187c02e825304b2018c45087fd0bee02b405381250a36202c29985850f8a12b22d6c05d0d6a16b2405c50b100f01ec6248c4727ca2852400c51b0a1630122d6c6db00f616b4303836e8b5b017436d80630b5a1ff628d87fb8a161fea281c07b080a055c03d87fd0ff6140c54b47fd8a2e141c54947fb80f62aa40ab8c04883701ec20d8aa08ff30a3414594768fe757ec5fd47f19316058455747efa08e44941188e708fdb18b409a47e7869a0d9453d47e186520ad23efc3972b251f56316822a8f9f0cec26a47c1800608623dfc62909a91eee08085330b0a16cc02c85d08f6f04044af47a98eea1ea23d6cfad2ca602fc72843c7ac4a13521a9d023078e08c4723434f8b26051a1a2c353068a1bdc1a747ab8cda11e2143c5cb0b720a1a3d3c0b306dd087610e8f4c8f4308749354513843a144a29ec21d0a79047e454811e8343068408f453f843a14fa085c10b023d03f610e80fc855b0874156479f904a047a02ec05d023d1e6610e8b288f1b08748e94769843a334a3b3c21d16b91d5610e8b548e9b087494b474b843a230a2d2c5a5023d1d2610e925a82ff08740bf47479412047a3a1c21d23911cfe10e96548e7708749254735843a4382096c12d023d1cc610e90d68e5f087452f472b843a4fe2391c21d256d1c5e10e96d88dff087484a46f9843a46fa373c21d230d1b8610e8b6c8da70874b0746cf843a4902365c21d29e11b0e10e8a528d830874b4a4187843a061a35ec21d2cad1aee10e96768d730874b2d46a9843a1aa235bc21d10511a8e10e945e8d4308748db469d843a3c522bcc579023d1a6e10e90b48d1f0874a604659843a5022318c21d283118be10e939c8c5b0874a30462b843a4c62314c21d2455189e10e92248c43087491a46198d6e047a12dc25b023d095e12b811e8c1f0874924425984b2047a12ac255023d183610e8d8e84a7094c08f425184a2047a127c24f023d0926124811e849b093408f42118422047a125c24b023d083e107811e830308740c04183843a060a109c21d04250b7610e82dc8433087410c4217843a085a133c267023d181e35c811e84bb097408f43ab843a0eaa169c2d3023d10262c2921c872b0f7c90a427183ca07b40f581d3043a01248f2839508120e7409994611e2a45646d890a7201e44f48a3915f04e25b121cac133043a3c5401f85e5072a42d40478138879f1eec2d942eb84460baa002d2670009048e09183ce8af71a9423c4011802215ea302c01125e117b6008874a8bd300449b745d18022207a2d9c0110fcd053e008814e8b5b0044a6b45a5802250922d1c01124c516860089340861b00441864595802234d22c9c0110f41163600895e0887b004421e4585802254a22bcc01119c1158e00888768ac30044350455f80221eb22aec01125c5156e00892ba8ab300448ef4479802218c2012c01100490d7e02e835f1c361044115c9592c8208ac23c455380ba4794963939d001a4a5c25680488a7b04cc78a89ce8283050482e8e45047e3e22030c06115a514c6a7d8a010cee269a1b9c3730ff9018633a80608a27186caf941b7848a3ecc7b781b71a95070e12081c31b3e06b46b041c3838606bc803450d8a1a090468581c31ce5143667b8e07036e383a282ccf7035a33e2280c05d16b913fe0dc8e0689fb07140d88e2689db13b40e293ce89db3d9c0dc8faa81f703ec5cf44cd80ba1b0207dc0fb0482091470b44bd8a2612f40e281c71b4912f697b8fb6840f103410344a9a18642841228e5287930f24a0d448d80f61e4a238c241048a383a236d15106023f6a230c48d2bfa2a3a202d62717de140c60243b18f2632da1b0c64924210c6e59a836115d90c4e38d873285e71e4c7d242af9992323c17b8cb884c3333464982f7197d045e7588ddd01ae467a006c20700ba) (q (ReplayFast.packedGroup 6 0x38c434882090c2105fe0f5817e84b71c2419d8cfd2d8a393a12cc12f022653f40a3920906da248a129c715063507860b18a2483bf1b9434a41cd822603c20e0c55b0f1106f60de8d80828b152438d40d1a4a61c6a056c0d1018a33f2053c0cb0f5901f6b2980e3295d01c602e86b504b6051405688010bce4cec02e825b00e202b40a2807d10023d4c13a864900f6029c17e938b0e360a1438587830cd63cc428b83b880fb096c0a280ad04ea3cf412f807d00e2018c02e80a719d20bf438d82850bce1c2c33581c10b92049426783e50a061514221832b0b0211642ac41c1815a096c0a283f304e90516056807d00e2096402e8f9b05de05148e181c106422ea41f394350c3e1c44389956f089e1e020e0c14522fe07041bc8325029107060a283bd064e070409a41458b96049c09288d301e63d1c1938783028907062dc85e50f060d840a2d0d322fe0fdc230412b8256335a053c07d014e33a2096c65f0b4902b602e86b504b202b438d90d301b23ac2056c07d00ba0de403d879701fe0404038825900c606fc98e8113237647bc2d1832d0dc604b4b5584ad015a0dbc2a7814505a2117c868412d80c633a42a482e9025a1eea0dfc05d063906ae2fb85f502560fac66b419b839207340e38f8c832f3e6c157414582c21d4203ec07104b6096403d805d0f2e01f42f28145032e05e47d2870b05f905e638887e880fb017403d879704a6096c12c871b2cea3e948698cf1025e3e6c3f487132ade1f1489a907d1fda463475884ab037a01f20a2c07b0f2e17940bc8197025e05147d290d319e21fa43898f110c3e55bc15f87610982569c8cf957907fa10120a2c07b0f2e17940cb812f0a66018c3248ce927160bf491385490ec209848e28f11028a1e0425283230f76140a0cbd675196e55c4913417980f61e5c0bc96750cd633a20bcc5e50b36580c03d879702f21c64ab68fa482f317942cd96030a6601ec3cb80632ade153caa7938b04c2248c25287bb161d046e01881e0814f131c255825304b6096403d80a70e36046c0cb918d20fa3fb475881790102173c3e5845d247a09bc8d893bd1e31065e7cf8e5b206201f485b411b8e36434c38d81a91fda3e3c0e092ed2355029e26484c7095601c412d82590a76029c2b58cb51926109495981bf035606a41548c670d2e325a053c05d014e06a41bf40a780ba0dfc02e84c10992131c30380a70aaa15449c58f6d00f6049458740a781fe14cc29d805d0982132426386070956094c12d825900c6248c1bc938b256615b42b78571014e156c0cd8c9d0efa19b40fb811b0fa63e247108feb1ee635746a740a7898e1324303938b256615c42b7854f00ba0de403d861900e2096c12c87570c3e1c4cad380a703fa0ca48dd8b0e823742dc06c8e98814f077c1a4872907d501c6031807b00ba01c408d8197007204bc05383790b422c3a053c05d0d6a01c408d83d705e6130430c8607014e096c02e8427061616c41bc442781de01743db80ff01ee01742964197823601741bc81970236096c12c805d0b15109664987d319b9107e2f984e48617130403185f510d21b5c2ad8537124509ee00287ca83c3020413d87b50f66240c91e8d450c1608320cbc3d70c0e1864179805d02361ad4185841f00f6094c12c837906fe07840cb82b2883f196c57986dc8617018c185837885e7029c12c805d0d6a16b2177c05d0d69046e03883d70956029c129825b04b20174179811b083e49a4177441f884a3ebc8478e6f208a107c88e4425884a385c06c8f94884b0bdc8418e61206e43d420fc41f176d0c8e246919f1fba448c93482f721f1046e1eb80710c32029c12d805d0982046c246832305de3e92191c48d1e7a49a4212411b87ae130403886190c0e096c02e86b5025e018c185830d25123e942fa811b0efa1f92179c07107ae04bc30c860704b601741798f3d24d21ad419184c1084a17d49c58144884b09843b5432380ba0bcc35a807124d2029c12d90f91fba0bdc89142f387ae01c4053825304b60964031807b00ba0bbc9a182f30e66169433083231fb60364213432380f60bcc2fa82af025e05143ba8fa485df04bc7cd87e925121c4c177848d19e205148cf42ef80f6567a038c05d0d6a01c20a2c4c9111901c61eb86190c0e094c12d825900c601743fd84c90982051438692272cea01c430f85370e260bbc469842485df0c8c18583212a7901c61eb87fb0992131c303805d04b2096c12981450e1a489c2aa967500c601ec2d28ba90cc6199c32d86d90cca0ac418e85f70a560bbc192837f091601c42c085390a85122e03d837f0b3e122c9ad470d8992131c03d8cb704ea1c64385871b0aa215c41bf837903260d240cbc3dd161d05161eb87fb09821324303825304b6096402e8197196e09d412f8f3d0e321c342e6807b06fe0de40c987df05660514587419784a6096c12c805d032e1c3cb3a87e106f1065e1eb860704a6096c12c806300ba169438c96750fc22ea40cb82b28ff70f5c30380a704b63f747aa82ff233e489c87c47e186460c841594197832e0dda08dc0630aba046a3efc7e1056d162e9ad837e87af017405383d719d21ad48cf452d80f6162a256c48d233d0f5e3fd825b00f6017435a84ad100204bc1eb859b0a590f5e2f2807b07ae5212256c05d04b6029c25687fb0d6a55bcaab807b00ba) (ReplayFast.packedGroup 6 0x84c20882ad28820f3413942ad84260ab4030945d0ffd0ab620581b700ba1044a2042138bf206dc0b6840b08220174a6782130f7a51dc302851b2abe14a474e84712299084e2fc805d0426179447c955f11620ab42c18bf8842701742088133081606dca6794312abe54620dbc0610e7601720ccce710dd239d208cd3d10252084a084c4fb06de47b48a140618232102c0308109082251dc5ab87a68233042403084fb0816522a084c06109f60b5c084878b0d8a046428a8519036e06641b492b90bbe180c2c1835f02a2280450289fd0a621764a92435f952a2a744c2835f15310da636283d30c660e9c553836915450e9e0a885e10c0616744fc43698cea1624a9241998212018428c851509f606649b68c26836f017435883ff03334ae40a6c1991535046616b81090796018428c8119257210642024119947205444ce410985ae45ec20c81090822017418f86b1269903a6074805c821301749c981090982053416b840b0826104402e9651107e1c8c34f82bb265a13b2084c14d0826104402e848d176101860db805d08220b5c1b484e5029a104c9c98b5700c20c7c8bd83a7176101860308411036e01749c98b570c920b5c1b484e50d5a053420982bd0f160f5cab5807902320424802411996960f2c393872d077e1c14980887310a204644ce8b791345046608c81510edd0efe34581510a61018602e841105ae06dc1b484e50d5a05342058413095a13fc289874d27261e841df85e7057653cc099801928aa13b407b849b00c2131c2ff83d70e9e1c641e592b326f22bda27fc05d036e13f634f91f8895b003c005800900ba104416b81b706d2053420981330b0a00e425684eda7262d5c8bd831f074241a2272c1b705ae01743cc818889931a7c39144c185ae01743cc92ae895b104c208805d07aa1d34aab920d1f4d0f5e1eb805c893713b424d823f045a113c0dc8f6089370fc427e84fe836f10640db4061863e4ae4030441985ae0ff62088500836f0ff424d828d051e053416b840b0826104402e81b728ee45ea0dbc0fb083212b40db923687fb126c14782d708220ff426484c10bfe0b5c95c94210d120f2c15e82d70f16139402e85030ce62bf457a936325f61d8a281c05d082248da272cafb161a2c5ca978b1a899301749b68689229e130426482410d6201847ea44c98d1204248c744c1880a0f2a1fec41100ba03ec02e814d0826104416b849b036e0a3c1fe9236836f4bb40db43fd89da0ff4256c1b9038a3dbc3748f7089371044132414d829a1044144927504c911c6116906e829b10440b7814d00a201749c9842382664f4401c8558829b10440a682931ab10da60c58132834b3ad4211418b8c9a00fc0c1414d85260a5414482d70816104c20882bd00ba126c25687992726062c95c94ff00f20424238814d034a0da49d28d71045a34220d2c4c1079505365a6814d02220692260cb4b09822684a97899c898304740a894c91ba104262988b57021112b602e848d0526102ca3b449b85ae104c02e878b0f3212340b7849b15fe4e82246c3a1063d122e2458e3d048a41ca245c22f045a3a92238d047221208b4738441987fa55a200cd2d1003208b420c444f9ef238d411f9040880b101402e807b2726099a202c40505ae01749c9807b0bc2113c1328139051e04a422f82190d661ac49d38b050cea48da227c5e1080a0b5c02e939300f6099409c81290432185431293a70e3248dc374844e87df178403d85f107de099222fcea922ba08fc7f2444f9fce3aac11f915e884f04746d743ef827217141f743ff87fe0544aaf4425842a0992202c05d080a084c04783d4880b01749c984048847378c6ef82271bd110661138e18880b01ec13243fd88e239cc11f8fb287e338d41138e0e87df1aa435d929b04250f5e95c9392836f06dc8344019803238f216cc0110cd1070e85482d91cb506de28681c3036d0ee602e83758d3a04ca1b9c563261600921b6c5dd07dd046e114811a84ff08a413f435f8bb20dca0c6c01b0319082627d8208815b032c056427184e201721a9c1b923fd0cae1af826486530eac038432580ba52a2191c7132b4105ae0b8816a843b0874127411f8156047a18dce1b01090c663508070862b519412e430b864e503217ec55902710bce984844e85df1c5c02e42678e7a099a175d20b26360fc441742bf8362356a142c28519a10abe131869d28c90a1668285fa84df4784a65897e84db013400f422580fa05f411280ad1a2d029e03e8001015a082468b407d814e01f212fc28f243508961048fad02f9074e19d862d0e36534c2b585e50ca24e2c00195732ce608940e9834b0e5e09b436583ab0696154c1364225844a1ab40e9862d0ca255cc211425b9cce0be470241d38756009e0c381d3004e18b4928804883a7074c77282258d46002c3e0421798e6327c66242099f5a52ca0e9c65103a6179c00186be83a71fb4013c0270e9a5502013c3ab0d4616ec2e4868501e600ec19d81870c5a000c3068ee503a6103c1ba840127ee082401383532052085c20c902c842f08c418a84b510120c644ed420984123ab41128e44841308f4175416b8cb615ea074c0030d41009e351803b19fa18b46fd80270016061c19d8e4f0842395431d95410c4a1c1c3878e4702d60be40748e4903da074c7298e2504b6011c32a8269042e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e2c49143cb836e0f2c02e421da4e61ad402e8061036e0f5c10e83c887af1ad40db806100ba0c6c1e5c73f067602241e3c5e7078d0f063a987e927910efe03d8c1527ca302a1dcc55902690ec62ae8788866b13ac0a342d9866a03c2143c417050e08f416c9096843f087c78e4287850e380a1d3c5e709a90be615e8f5105f23ab411d8e8903a63ac217cc2bd047a08e48b081d3235d08de0698dd8843f087c79d93851f1608f417c9516843f08d411b8e7305ee087a16ccf3705f2421a143ce6505f239da0c0c07b0f2609d207ec31900c617d41bf81810e360de4299854b02021ce41ef819301fa0ac4934957d06d2156404683152b0e173207ec063028a0dfc0c083790e3614cc08080ff04f20f7c39c854b0bea0c6416c82870c5a03f4133428783260f7c39c857924d20d220c0c37f03ca0b4c18c800306f21a841328181051e0a1cadb43698ac61ff21afcd551a7a034c70643538ac60d2218cc00306960c641a9805d081e103401384ba86a701ec1bc94fd161d0c5e3f98a8285df416c1148e8685cf0eb4b3883bc84bb0974519826685cb3f3c17d90ee85b70bbc73d427b84f623fa0e7c3230b9906e60e781b885ab3a4474686e91d1d0b2616a8e5080230044aa98024857f01ec1d842ab8c2a086213cc1250b4106ee0dd8f60848315743c0422f99fe08b46b4420b84163fd40d78d708417071c0d88d50839f073c80981af1b71073e0e382be83733f2c7b481bb1a85063e13c818f048a0904709418f9a5e3ee20c0c2650ff22c3a084c1092ae905a67f18f730376353a07cc43b0e5d02960dc81cf1a6d00a65c587ef1dca00a40528fff2c4203e471a822f1cd103e61188245208102960148ee51716029407c82311fe207440c0861316ea02fc76340f99c4e07440c38e76814b00a405296c504d23b9416d806105b902967728b8b01f208c41229043014a410207ccee5171639b471a80a5045e0d4a014cee5171641247398169045a02048859621014a3ffc88c84690052108431b912d16fe18b40e88f43200e011c0c787d72a1a206407c8ce2831f011c32a8169031e059c188820b0c42436c17282e70c21085e8e38a8b07822f020ebc05d0cb21e1c1ec876882774c7458741038b8a21f42ac40a586760952022c045014a0cec03882ab04aa017403d879719ca33b437b8cb2814b0114299933d0b8a4f42022c317008a00ec05286a328b633ac1af8c76814b1174052907b00e2093c6308cd918ee33ac31d84b522b5024e0498024814b040c5a740458ad215cc24b86470926040c18b80a50b8a16d409d81d70c1e1b3c39a804501120b2410b83fb09bd0b2604494710d6a0b221afc23d1961075e2b48573092e040c02e86470a6e14cc38f85b50b8a04ec03d81d704a60dfc66441d783da075c1fd879709be332a081c5330a7200fc08143178b8a16d418b962102710c5e18b803f0ae615a424b81e92d0d0c5e2b98569062e125c3608255169d0c5e2e285b52c4204ea052c0a50606148c2e085730b6a15a426a945b0d3a18bc01d84970d8201145a7800d062d088e630822318ea08846384223845a088c6524317976a1e5c16440a58b8a17042da84d500e2029401f85c5014a14cc29c8102860717042da84ce82130424116844e844f089c63442ef86063df411f82ee860739ec11682ef9cf638e41138e1285af0a3c69842d5a13e08fc7ca42ada0a64d3c84f42439f86090c11682271c39072e0e781ca84e70cac0dbc40f001903a67678ecd0dde3b2a030c061082206dc209805d0e9a03a493d410987e239a2030c05d00c206dc20882650d52042413983ef02321ae461a42799f9a3a3c11f913a84e7104402e81b704ca1a940308424821301740308411036e099435480fb021218c43c6878b0232450c9a4836e821306dc20880610211084e37a86ef08bd042602e80fb04ca0fbc08c82ef021106de02e8411036e0ff40f3840b04e6084c13c8d731ad6091467d427980ba079c917805d045e0e0c6dd42138822104c20581b707fa084c13982d703a2079c0d4805d06060c5c117822d1c5a0174116822f0956011c16a82ad04f22c8474b42ad855a0d7c8b5431786061044209827300ba0c5c1a9d10b046239a218bc27300ba10440db830308160ff410982d703a2079c0f481a9062e40341188e28862f0474255805d008e0d7c19d805d228a44dc118827927010c0e2088413081606dc1fe8213095609cc16b81d100ba0c0c8208ff3209e011c1a987d70676206442b90508607017413981b708260c0c82482451c690c0e02e8273036e104420583fd042612ac16b81a9062e0c0ca20435f88d2215c01787b0862f017413981b707fa07447fb82451c450c0e02e8655062e52843eb830310320cec42b8f2b0c5a41aa16bc1e900ba0b5c245905485af017416b915504623a0216bc48b00b90b5619d805c8427084c139c4110771084e1fe81d103ce07a40db840b0826104402e821305aa18b413982d7045e091471a811d19f50b5e16b9103023a369a16bc2d7200244246cb904104f25b1419d910485af04749148d6a84e709cc213910a84e70174139811d1bad0ab6889811d1b7509ce824822d1ce5084e44583fd03a2102c209805d0c5a00fc109833f09ae03bc19d92790205084e02e8213036e102c208928904e61e2c3aa951884e7102c0db805d00c2) (ReplayFast.packedGroup 6 0x1754044824b00ba0c2209ac135011a03e40db807b02aa069c5f091c1075e468a0aac08d02c2023409a80f9011201740db89e5069a0ebc1bc9116826b04d403d95130119048e2d385a9011201c41258205036e0e5c1da90af22f20e4c376880511461db2046c0f90112017403d808d02462f0c58594b082470554091808d011201741cb81ab1782073c5fe8dc90b2227ca0e7c5d5011201c402e81b7039e4aa41d3849d241212841ca8c0727ce306a0e7c08900ba01c40e7874f0baa0e5c21a8bf128fa216c940875c839f13ec288850717fa4b9460341ab960e048a0aac08900e2092c0db871b027746bc86986ed2362238478c413581f22c2a091c08900ba01ec4f88c150e9e02345df8205072e304c1b58597026a305c0918a4b28662a2436484bf066d04d6044805d00f6304c4f883bf011a2efc07c807100c606dc39c957b0f0623842d58a8903c6106c9548441061a4e2c1c8917e811b022402e807b026a02344f84135826a02361a883110112093c038824b00ba06dc1bc808d057d04d6044805d13ea2c4c4f940f98112093c02e80f90e3604d409d80f7036e33bc678825902a904ee0db9675064209d209ac0f90e360224127941f063903e6044824f049601740db80f9054a04d42d8837909be023417f41358112017407c824b03f60a8c127808d164e07dc1bf40f98bca14cc044824f00ba48240c0813507ce0fac09282591e2203e409d41358bca14cc3a28135011201c412581b7032f11248d491a50dda431a0c0c5f70bea0faa09ac08900ba06dc0d58089049e0234904853300ba0de4190813507d6049412c8f1102772b7c0c041358112093c046805d0275023e04783d681f348240e785650b9a1d4c9184089842a022410383aa81130eac0cb80f90112179c3e0808f271a04d42a69452832f08541d584030e2e19643148063036e075c3c285e90fee15bc2dc86bd01124e34269843712b903e610a840d0712065c0db821f19e202242f3832301f1087e10a840d071206dc7d2421587560854373821f26ca0c640db800b2cc6434c11a80d91c4108d60db82351d61087e0068215842a0f1c20083c907a21cc41e182870676087c04443c98c561cec1e142158c521c6c00185330bca183410c8215003647541e4843b1e221d4c20380888793074c18c8c8c878f0f1c09883c907ba02221e4c1b709750f1e0db841d07920cec60f83c7159201221eec6290f9d0c760db8fa5251259d217fc071036e0afe84c91290dee44ba0fdc0630546083c0fd81010b660c720fdc071054a093c15f83e903f60c840db843d089243ec17f8fe283f706dc0fd82532af10afe0db83dd2d160afc5929674889346b486686e90dee43420c2c03f030910f67ad8f5d0dd23d5a213c07b04ce1d2c213443b843255dc314929a884f01ec2f094cf084b04cc25881388833192427e41c385f2070a20bc0d31ac910560db8c91197a0bdc66544139d5a1bdc75344119bd6036476a440b8c861582203c5c725524f2435b871c880b10146db916708d245b2202c4051b6a11ac8b4440588ce1122138c791047708ec0db8061080a1404133423b84e206dc2028061047607ac133423d995a2d0465586e9195d08ee0db8061082a102c20982a5054609c4208805d0d1e101411d84a9080e1ba411e90a4880f2dcc76e423d848a46f211dc407047a08ec37b8e80880f105c11c8406882f3aa43788ea488270174205873b082306dc030840504cd09c60db840500c2099c138805d0da606dc0994271836e09c40308b2700ba102c0db80610dfe1052207c77b0dc5102e03081b7080a098a203d0a322aa1bc48ae440580c206dc266805d02664f442f385c50b7e172c39582ae86c740ac1168e5084e74cf495c9242843f017409887be836f087c35a806100ba04c40db833b03a64b1c01f83630d364e3404441b7836e022435a41b78d6a01741398629080a087c098840f00c206dc26a82e9078506de0db86b4880b087c35a840f00c20174934800d0791087e35a840f001a022402e84070d6a103c030805d04e6087c02e8743080a0f22203c33b078d101690880f324a1073e7cd81ce82ab01ec0aa880687ff53144c143fd82be058c4cd43fb8ae614dc3d543f180c61d6a052d005038a02921c6ce9d1d361ba474f430980e2055c3f38397042e4f749558891112e200c3fa838d061208140ba808487df3674a338d3e87af1e7410d436388b6101a19bcb89259e2e1a0f0c07b06c60d940f0433383e20b8216cc7f1150d087610e86f50dde3f9210ecfd70dd23f6207cc62901f1023616c83d700ba0874031807b04c23e9432191e32ce64e2c38d89230a922c3c3dd808d23de044c26f8eed018239e216cc3d7043a49a467882d9026204bc7cd87e90e26173430f861702f24a2402e806300f62c3c0e68147011a10f434042d987ae1fa43898f9b24d24a24098812f043a33c42e682d904964824381961f10950b661eb870307ae1fa4038808524d2087467887131f3605e40779289026204bc02e807b07de0ccc19b82d9037e051ca7e84eb0b02167c2448116866f01ec46a8b0e86674a2403d8333066e07748dd917a87df0f5c3f481a910950f667db8c0922350f5e10e967524e6087465b43cb8c0a16ca09dc07b02760de210ec6b5043a01742078061036e0f2c18d83c3191a087c31486431ff2)) (q (ReplayFast.packedGroup 6 0xc760068fba84cb00341324319801a37fa18ac00d1cbd0c3600690e28613003466742ff801a44e217cc00d21a90b360068cc0859300346514139801a04e2161c00d22950afe0068dac850f00348504279801a442213ac00d214d099e0068db084c700347e24261801a427a12dc00d1cfd09660068d0084ab00347de424f801a36aa125c00d1d7d08ee0069106846f00347254235801a35e2119c00d1de508c60068de8845700348294227801a3fca10fc00d1c6d08560068d1a840f003473441fb801a365a0f5c00d194d07860068e8883af00348a941d3801a459202ec00d03a5001e006805d073a08ec00341d390ce1b9a0e7d06720d90736252958e838728dc1d994a6837f003418a41b7801a3184644822d044d06ae00693d0834f003400341a39a9a0d741a1419b8532103a086c10d052e1ef20c3c639036219ea0aac00d1ec504ce00681c280c30f7c1b440358ef600c611d878e800b003401890a3006a00340308031214600148ae813314c6149c6d74133801a00c41314035819a3bd2018c00d006a36bc00680311dea00148ae806114c6068c0f3826480c300340304031801a00c2077c00d04c501868a680db1d0500160068e83000a003406c90a2800b0034030800d000a079c099960b22bd00c60608e82800b003401880050352061c1334005801a0014133407f879a02ea002c00d000a01866d78035801a034c7414005801a00c4077800d00c201fc0188fc10f8607c41998f4b006a0b7c149828d201a415c00292ed0f9649548aa407f801a00c403f8daf02aa04dc0f8800d030f0994030828d05bd0556006803100fe36bc077d10b001a01347e09059060a3d2c01c80ef003e099203fc00d01c24532018c00d1dea3a0c0aa803101a636ba018c00d04ce2194006826504ce3f048aa8031035206c403f900c806300347418031017e36ba018c00d04ca099c01881db00ff0a2403082de806300340c3914508423f048aa8e83006201fc1338165201a012ca4e87d70f9a214c92a80e700c20ccc885931723aa4162030c00d00c1061e0068267030e066c6d7848103e201e20cdc00d017e3a0a0c3c00d1f82442c1828f4b001a442c98b926920b105fe22e838e82ab003477a914d018a3a0a030c06122c1050e0069538827711743444137801a099a09ac00d229d04be0068b56824700341d19150821f0034a11800d059208cc11c8e1681e7018c23c40d18aea0fea052c00d021d023611d8796811300347d34085801a04da03dc00d1e9d01c600694ce80b700340994027814a009a024c19b07dd009e80280271aae34fa013c1c712f10036044805b00f6016c02e800d069610340138048801b0034038805b00ba034c097400d801a016a024c08d026a0124317407180e206dc758407180e2016c044807b8656081c079407180b601740db862d030e189c0e981e504b639e202dc089036e0344194805b1d621f5404280d1036e016c6878eb105d23a6401792691cce0ca4756807b018e038406f92cb1bea396c12a8e2105ee048c73c89b324fa1f44753881d10ae1ba425588d11d5d016e06981b701a20224194813b045605540428d7518ce31946ee8d4f010249a417480310c7a36546e1814300e210bc17b827f04d211746d281a92cd605146ea805b0362105a09dc329010a06dc069812f0275055604281b7065208da038c071010a02240db8d751bb2050c99f40d1810a06dc0688ddd01a63ac2068c07b01a22c3a09dc25501b23622098c7c52c35012626692e1009104be0428089036e35d41188dd88247343c1a081af251e38ba042c085036e048cb10803b1722396c09a80710825048e0428123036e39e4710830505ee3ac470292691ccd03ce04481b701e5048e04481b702460dfc02e840d02fe12e2091c089036e07c40f580f389720552042c089027601c4091808501e607c402e837e81e7069c09d8123036e03cc65b81bf05d2048c0db80f30276017465b8039082a09840d3808900e20214031807b025e04c40d5872905521c6c0d482d308ba01bc29d858507b247649bb84df0f4a0dbc29481e126d22e048ce41ab80c601ec58794f3079d03ce0d380f30e1e1fa41f941a7811204ec0388123010a0174b61813b024606dc67896751f4a03bc01c805d00c601ec5879431025e17943f4928902f20734394871304f20cd4938413b824602240db84b9027608aa0aac071010904ee10383288247048c01d955b2c4206dc06c90d28247588401d813500e22e4404481b7024641d483c86f72061048eb10803b024604d6a2d808c82470754b1081b701b23ff45c890c70caa02040d4807b00e243340cb863509661bd477190c109d2234429584ab08ba120421790b681f307ac9b3408d811206dc17c90cd0586396a044c0f9011a048c044824b00ba06dc0d5412381f22c2c046816302aa04d404680f90276055c03d8397156e069c55d83b502462b2a0d3c71b0a76055c03d8ab706ca022412780710496017403181b72af61ce436387830ea6102c9c582cd0c9e4aa420d84af0d5e13ec7f492ff1986462209dc08900e2092c0db813a82ab02340ab80f9036e01ec0aa8a79075e0b8c8788b25034d06aeb3c837921320fdc88b41a7836e45fa0aac1350baa02340ab87e702aa4b9c2c7808900e2092c0db889b112e2184428874128f61bd437d90cc82ab) (q (ReplayFast.packedGroup 6 0xd240bb4183964e01d4044c543091901e61ea82ab026e02242f0805b0072060c03c818b0c1501e626383a900f1060e301859d00f102261ea82ab02520f340c18089037e2c9c05b88e129fe182a044c2ab026e016c30b87e90c920222208c29f164d02261bf80888307178415581370012060c0c5c6490c96062a0c1c3d50306049c00482ab0b8a17842e5805b15aa06fc2f8825d164e0a8c47081370d3e0df43c4803087b308441bed43b00610cfe2d183d9067e0df41de84108557016c038960b243e01c42f08653031753b421241838252016c20b80710316060c15580ee8c43157413844db8a7e1abc29843fd87fa167c0ae89a4862f136c2bc41618bf2058418b461388d20d421c4d427096509e61c4823b08ca09e2308c6ed0dd20a1a006c495001a0532139c6c504e51836234814c8613318466a83830611182e09b959d037d01be037814c8bf7095c268445188a205321b6c6b106d917be5d182648bbb16740a644dd89ba0532153c2a7053606fa2e3c3cd27b202ea2e0d11d035a405a003c0070d850606003818087ff001c1ff43fd800e0ff216cc00705b116ee00387c885cf001c1734217800e085a07ec00701f90c5e003831684a7001c129412b800e04aa230c00708c1118e003846282ef001c0bb41c3800e070a05ec0070179137e00384de8407001c10145b3800e4b7a1ddc00707750df6003837c8b63001c95645ad800e4dfa2d4c0070f290ef600383bc8b4f001c76245a3800e357a2d0c007297d056e003815a8b3f001c5754597800e249a170c00705c10b7e00382de85bb001c16e4591800e22fa2c5c007178516260038bf68b07001c541457b800e2ff22bcc00717f515be0038c068ad7001c5c24565800e27b22b1c007150915860038c048abf001c4f74555800e302a2a9c007181915460038c148a9f001c60c4549800e2ffa2a2c00715dd14fe00389ea8a7b001c4f94531800e27d2296c00713e1149e00389d68a2f001c4cd437f800e0dfa286c00718390fae00383ea87cf001c1f34509800e2e1a283c0071389140e0038a8a8a03001c54444ed800e2a1a275c00714c113960038a8c89af001c4c143e5800e0f921f4c00707d1134e0038c12899b001c60b44c1800e2efa15fc2bf1a910f6e20d84d2876f3b8c06290c0808b14cc0229242857f364417d82be874b0e6c0d3436d874a00121acc49502990556003879702670f6c0998bb502a90d5e95c814c85f312849c3814c85d7093c6db838105050b8e28c913084d703bc9dd81be829b0edc13584c1029a0e6c175426b89820d641ab414d84d613341b6896b076e05341bc928905c60be21bcc00706f109ae13584eb13090ede1db814d04d60f34538426b82ae13020a6c14d04d630c40a6826b09820e6c26a8a0502a60f3454e44d5800e1e4c0d3426b8982055c27284c109aa09ac98e898509ae0db427693e5152a1664a1085ef152213fe357800489db0e8c26044d589aa4c7454c44e589d6280a175c15d1405053627280070eca0edc2f0937f098213b428f814d02ae0baa26ac4d5140113b61db85f909da30bc54d81e3184d13b600383b70bf230dc3b2878f2722130426a8a991522541454a44eb82ba1302272c3cd076f0edc26044d782c2130226ac153098113360b184c1800e13041b6815f13d1130600383cd150205444f444bf874200121dbc16306d90d5e1ab8a0086db001c5f7815d13fd0bae54c826b84d60bac0b18a9684d70bac1b6826b185a12fc1d683b716162f1a25fd43313fd09ae1b6826b02c228121b6c2eb0dfa4c745e3816113b10bae1b682eb079a4f9454a42eb8e5a27f44c2896b01ee0bac5eb8a0523b64c7444095a913b10db600385990bba227c1cd83cd0dfa29c439c83cd0b32177429985f1027204a41b684bb8662101a254c4a91fd912d68108469202912ce003889c8963083c0df44ad824a053a18dc2a1063512a61838f5e86ef001c1bb44a5800e2b740ae8998893b106c27c449b8b72172c09c448d800e2c3a245c00729610cbe8f48264801b00341974489801a4cca0a5c00d02951096006842488e300343b3413d801a04f2236c00d248d069600681a48487003412143ed801a0fb212ec00d04b9117e0068bb28213003408442ad801a0ab2111c00d04450bbe00682ee85fb003417e445b801a4e0200cc00d0031108e006842284bf003412f4141801a05020c7c00d031d084e0068212889f00346a042af801a0aba08cc00d02311126006929e86eb00341ba443d801a14f221dc00d0d4d068600681a0885f0034a8d40fb801a03ea20ec00d08d901d6006807488370034a2c4417801a14fa20ac00d24f5042e006810a80d700340354413801a1e7a16dc00d05b5103e0068fbe881b0034910440b801a4ac2072c00d01c9101e0068d588807003457343db801a0f6a200c00d246d0fee006874687ef00348d343f5801a14221f9c00d1fc10fbe00696b487b300341fa43d7801a51521e8c00d1eed0f3e006855e879300349fd43c7801a49fa1e1c00d1c510efe0068f66875700347404397801a3a1a1cac00d22a10e4e006913c8723003473e438f801a3bba1c4c00d22090da6006914886bb00348284351801a42721a6c00d22810d2e0068ef0868300348524337801a455a19ac00d1d090cce0068fa0865700347e34329801a3dea190c00d1c21) (ReplayFast.packedGroup 6 0xb7c06d8de4823706a408d8edb065207bc1998ed7037e3acc27e85ce823706a416e81db03ce09340fa80e91d7237bc08d8ec283bb13ec1a480d7019601f476482df05ba1bac3778df11bde095c0f98ddf0602379a056c21504b21bac37781dd018a02b46858d0905be0b7412b81f319ee0c0467f41dd8dde1bac10485151a2e33cc6918d2105be0b74126825703ba06a42388d111a26046e13e811a84b334340628d24842b0964062821488e333ec0628d148507093c1418c63070e17349048d6e88db3b24033846b0736286436689d288d71594366850688d3016c36282c380821092156c2c305590b660e585a705b1073e1ac81550a320e0c0e74467873e0e642a784e503c61522232c3c3060b0c140a641698a3205a2231c1610a324b040b4446187320e7c298445d8c9a131ca4042ed9f36005402c805505da08e456243b58ae215f41da445b829a0d640fe83192679115632d802c88a70e641cf8544889f17842ee86028897238427844478b6e5892222c2db09b9110e2ee82db0c050dce39c85f506e50f8e25083e2887f17649bd40958aba025221cc46902c10f7e1ce800686a71ce41ef858d03261c3c1a9443788a213da21ac451029910ce43e807287c7114427942ef87c60bba081c5bf0205108677f8358820f041c0fd422f845e001a208c2890821103e2dc8496839b179c0e6418d88c6039a010c0210319060616885ba82570604095440588ba14aa1e8c45d08890f0e22e844a877f1174223414d893205321dac49102990eae249814c872f14740a6439388fe05321c8c48102990e3e21a814c871710e40a64385890605321bdc47b02990dc623b814c86c711d40a6436188e605321aec67d02990cde21b814c866b10fc0a643338cfe0532197c48f02990ca6243814c864311f40a6431d890a053218cc59b02990c5622a814c860b114c0a642fd824a0f1a17ac5e502710bbe2fa87a885cf4c243d2410b882e042a04ac16f0129098e7d782f51f4505a61318dcc827f05a41bd81c7027d051e302814685cb418c19742db8a46053216cce932c8e3bf2161c2c31a06031468e42c38196035c6f542ad9df23a2c05f8db6843b08740d890190dd2406a11cc3272b79088615683630472088471d415ba0ce11942358d6c805312540a6815b058600a46bf42c388ca11ac6be415b892a056c0a6401980320fa214ec46508d200020add0b91b02119c859415385b2056c50e81530aa90a1e263961a845b1254116814c84c746542349180849746946ec84692311091e05f838c845b001c1238229045a419a123c2470585090e12182c2848f3a6c116906c84873f5411f8e9a846716c41384231819e036c6fa42299d2a341c74d84950c19089e8e6814c843f14840a6420785ca0e4a0e9c211037d05de1d680e702ee223c0e141cb85ce039a0e4d393014906f6266852d165613020d2c1a501be031c77041a59a4e03346c341878952074a0bacd95211203547334167811a05961c28f0a809301240e581c9037a35220aac40506b1039e0738460823b049402d8039078d039e1da837081330a1c0024095853a17b2036cee91b3e02fc7394047896a3592017c16d0bce01c417e402b8836133a014d0b108d242e200cd6a507c9001e0158337000e113c00c8029017e069200cc0070056113c00c802902aa5234017826905260a9c14b824305b60b8404c81a9008e08a4113835d1642526c20787d703e62064084843305de0bdc29d836107a1011e0d4809523d62e9c18e8329077e1084023949b0fae214c073838b06664754131402f85ba0552003c155088608c4003829305b9001e0158155088608c4a46821f00320e4401483210c7e0594210844f174e0f0c02381af005e0eac234865505ba001c13483352936116c34987d70fb61f7440c884f0f5e2034671806d030e1c94a17402f80520c840aa82e103e6081c18282f7072e0c649348314805700a426182648053055415e817500521ab408e82470fd62114227846d0786011c00c8391005e0b8416e81a903d2079413483ab040e116c0b384690fae1f6c40c87af19c601b401585d70a810476069844e8053113c2368019023a0554002802904660e3c1c8423385ba0a3c11983350dd20eaa119c2dd051a09a411980bf2d8a092a1c7c2dd017e0a341c7423385ba02fc1468232823b1b040aa402982aa1b040aa8005089e006401483ef023a557a014c02908e111b60aa81d108e1113e261844f06ea11b2221c09d080d006600c84430987055416e828d080d110e19d8264849f093c2ce834a884f010402d4019884e4e4c221864b06820064307844e8033109c9c98435029a110c26584c70c96354c3cc834102aa006496d85bc8033183c1eb846b0031109e32584272486111426384cb098613f42de46118a32093c2ce8519069516f60a683d7089e11ac37c896f0031089e113822907850aae26382aa8b3b032c05f825a892f170c2de85cb0e91109e15581a725720232155d54500b5058624b814c80cb0aac0b0806482ab0554213833706ea06fa1a0c64b09f90cde02e9392850f18441a086f7066d08d611a8613050d0ea61d4859d04c2035c11b459d81c6035412d43a9846a093c06e8258805309940f280288693032c06b823080f301e4046837f04a6426406c8e78862f04dc324860a85570c5c505418b8f12)))) (q (q (ReplayFast.packedGroup 6 0x262105c08900260814209819f03f608bc1078171054a082a117c3350c1508960fd819f01120e4c1b0839100260e3c1128529045e0a3424e422f81120e4c0098391033e08bc0fe83fc845f02241c881fb053e02340644225851e0a840fe85290db6114c26a420b895a45ea103c08d22ea45f4374917883f707ec102c19f05a60ff20fdc013037d074632594808377082c69c81bb1f01067e0d4808907260e44009808d06fe12f20cdc19f06ed0666046813e832707f403c417f8a66155c813417784e20322008c5c9024e0042057c5cb024a169a044c0890026101496084c7098a104c1328171015e0a34147964f0272109c2ac40af825e02ba088cc7918ca02fc63e40af815e039c1f5805b02fe09c48bf40af80260994217808d015d02e6217821a8113022432584c7006e04f41e84089811205fc02d40898bc2022404940af82e21b940ef821b07ca18542f440938586016a044c05f0026166490e80410112110404980af05a604ea057c2df03e602ba047c08f06463c42057cf170c3e1052049c265079a018c2cc85e10356126c12f93910126171c16f808f039602bc24d8063008602e43bc8103020f0e7c20340b985aa2f14b3880c103e2137c77340af87d6081a049c26505a60a24145828d042231b40788bc50f12070c33b80692796030468440898b32487402080370c2a017c03b80ff00c617840098265085e106c12f80110435017e0098136808b1ce41bc4043a9220442009c653008600bc01b933d163e05b40bc801304ae017c022839306c651cc67494811aa613c40c18ac8808b017c0098257005e51c40b680430ca62c7c99e8179006e499402294811aa60224049831500de13e42948224812715640494089811255bc1e78319062a01bc02a814d027255b42df81250a4a168c04680b8811305e40449481056a0adc0ca81930ab20c9492e406d862a01bc0ca845a80bf00bc99e8653008600dc1e685f10026095ca388319163e4994022816d079e09cc983806f043e117459380bb00ae4a2c15987790061004e0bb816d0086194c58f802f267a05e401b831924ca0114009824905a607a40e8810700da06642538451004a1c0402f85d1015d06660b6852906de0534182817d062a156417381fa80db01b422480ba80db05e418c85f308a218140a6951f09c60f3c24d86ab00d9041e01780430ca62c7c0b69265267a00dc0bb801305a607a40bc842f020d05e600a80ff0771041e1e68319004a0c540a6821f017602c638080af87ca0ef45e2401382ee194c0218b1f008a05b4077817900260f3459385f1005e4cf43298043006e0c64022816d251602bc05d821101e2159c08340af862a087c058844a802700540cc848d0026164c09280af0409066602d8183878e2c9c092822e82f300bc99e816d079d05de017933d0ca6010c01b926502da059603783ce805f00bc02d406d80ae4a2c2d1862105da02e2017c02f0ca6010c58f9265008a48fc2a68547071e05942638015078e16fc24d812f02da05dc0c1824903ca0b4c0f481d102f2017c1199307284201b40cd8bc524060ef2036c407048a01b407680d3033109161fc846102a202f2119c405011a11640c6870107ca2f120bcd51f2516171c8b881790b46188405c41838b7e126c097801501de2c9c470928b0466060c2d181cb15e108ce98383d90b8d05de09781a902da079c0ea80f9009a040c077817902ee4c1ca1083d9067d05de2df849b025e05b4202964f081a525c43583d902ee11ca0b2c043005e00541e3923f071e151c329816d04e64a3412b86190a3223c40be804d020618840b2422f830602ea102d1bb01920bbc13841fb848e046a0fcc71b022d0476097848c820f0924470819681e702ec16c40f18aba00c2076cda303f6041c6cf80ed048a33fa076c0ed1ad203cc1248d3f03f60c1c0788d2c81db041c10282652ae603b40fd410781e6041c12b8bb5045d041e8e18106822314c40a884e481e709dc6bb40f1a4d2041a076c3871b15007e01c8102801703cc0b883cd001646ec088811301da51dc00f811d079e03c401f8f2502ab02341e4414b86560da40a585ce823b02ccb4240f3879a047400591bb0222044c2bf857d0ae2018c07891d90b261614020803f007206fc13283df03f20b4c079816102aa04bc96040f38c8208cc34c865b1e7e0c4c07941f985be2124138411da376044c07880b984fa0fda005d1bb022203b4092811d28ee02e400583c6823b04bc1e6852906de04748dd811108ea0f3404692ca823b04740df803f237603b417e411da376044408980ed28ee022c00f811d017200fc208828d00f20de40fc4475807201cc0f382d3272603ea239d4d11d2511a6175824f055a056e1c18da882ab0d640aa800d07060e040ad903888974824225416982d20d6213ec469107505ce0b9817107ee09f4234c383070240fa13ec17302e220ec1fb42598a2a146c4a54175904e0e040ba41cf839e0032104c2090bc611a210bc673042d08262f1802a83bb17742cc83c282373c1c78186e91e0903a601c96be810f18042ee8067010d033e16882c70ad502b606784fb03ba02b428a811b1be6037476f82df05ba079c0d481f51d763c3c37a86391e2609fc12680e88237077405686f30dd61bbc08d8f0d1dba076e0fa82de82371bbc37984fb0a32077405685150236) (ReplayFast.packedGroup 6 0x186c32784088093006c27a801b252a03d404280270036004c02482bb049a012c0818061000204540d79398822b3b0405f8e2a8207087478180c10719018603d94728097021402482bb004e093410780f5084e0b4c00d804b00c245bc15680a198da0ca2030c171075e070c2528061078256da025c02705a612ca024c02705a60e24025802701ea0b4c00d801300923adc0888fd50cea140c050856e8097009c14580f5010a0b4c134801b0026040c0248fd91d6e3dac7bf865700960a043f187a303220c441aa83771f5d044609d83292015012607a8085004e0b4c00d804902760ca400081af20163b02024c0130036009c169808501ea0a2c2f88343022219dc0e281b10bba0dc464a804920050446042801b01ea009c16982692322405c78185c120da195c02582810fc61e8c0c8831106ed043678180c11d35040e01382d30711021601382930036021428c8437084e040c07a836f071e2c7c2124103804e0a4c00d80850a3210dc28585150c96191419b81350732162207ac51901a7006c22740d18ac2055c55440958c960992049d00b02350216013828905220a4c21382d30036531c036c2ad0002056c12740518aba19b4042402780a201b4159801b012a009c93b82b900f2004c0fe803d04da2c7c0bc8092812b0344028806d0566083c15c92770036004c0e980d30206006c19483a906c6009c07a8013026e0434aa28721016e015404a8b8d0f12006c01881f8821b006c1d4802701ea0674813844709e202dc94580958aba165432e80310129034e068805100da0acc10782b90036009c08680d30cbe4fa2086c01b00a201b415c82b3041e49dc081c5e50d8a04f409c805b079e05e4008804d030503d62b6838501a6151c02d40d387a20f0c3908009016d0346036800b00b50256388817480db0144036801303a6025400981bf02e2006c013803d28fe0f0c22680d1063a113c1a2803d004e0d6c0788271020617d43ba87c480db025401e85e5002612c400d802703a601d40df8179054600940699473006e01b403c40d380ea006c01380d310f603ce078875e81a7006c1c7851902cd025600981bf00360a8c05340518026006c028803d011306fc14f80a680a305bc00d802700262c7c0df829f01120ee402880a68113004c00d8027163e12c40b78079032a161404940858aba0702013c64b0c8a0d1200dc01301a604dc04a82d3003603cc2fe8027085e0e244b5810d00820fc2013c0d3012a02241c983910026009c07a81b30532021207ac295063502160d9845f03720a3c1c181ba8093204c1bb4027802602241c88393009206cc04a802703720a2c0698264804f006c07980490bfa0eb401385770aea14dc2e185c5029202143f4818a804f02241c883930036004c02483610642117c01381a90be20e041bb823906bd01260d4801b01a602242f8839306c20e44190801301ea08f40cd804881eb034c04a801305120992079c08900360c849cb40d3802602241c88393003602541e680b1049a10440c940b1837e0b4c1bf825301da034c1c48e71038e383a057c0a109d502a611c8378812b02541e6801a812b02bc05480890036178410f82db002604dc04a80bb008602c40a894cb09b611ac78940af80361784217801328d602bc0df40b9822a160439c8030816313ac2c18b9d0ac502be044801b05b6087c1b0839105be0f3402d80bb015e5512054c0890036087c1c883cd01760e642034099873613fa04ac25f04c9015e31c827e8037067c1fe801301120e441b08393012a026400d838f0bca14cc132852900ae07fc0d282f50be617242e58ba309f1015e00d8089071e14a42f980130132099409b85e50a6602541c9836106420de440981fb0936097c0e582068037022402b801b072e02c200dc529098a006c2df81388037015c29484c50112025404c801b0026044413283910272172c5d1808d01e5015e02b80950026026430a80b904c9015e04483370a5202540098099026e0b7c132801b06c20e442da85b70b72016c02b84f91e4202a45e2808d031902a6009801b012a02241c9836107220c8407a405781120cdc29485f30e36006c04a839307220c84009808b016a015c94581ff061602a2088c39102fe0e5c04680bb022103d62f985a307ca1dec7cb8111083e204ca4340a98026055200dc01b025e14a200dc089072e02c409280890c360cd400d85770a72051a00dc08d01120cd4327861b0c2e0e440928099012a0e4c1b08321002602a407a8f210b56053c00d82f10791053e2e8877f029d03d6009808906420e441b08393012a0264046864f066a02a430d81250f360d3a054c61b0c2e13a430280a9032e174416f80f5030e38541e440f582ee07fc19e833901e905de193832d01eb002c07a40b18aae016a04cc08d013102be03180b1079d026615580af013202241b084c705ea17240e884f8815f05dc04a808901320b7c12685330722069c2f984c707260d84190801311a206940ff81fb05ea04a40578127016a09f4945871104720bc20fdc5e50891069602b816f079d05de263864b0026182a04cc4c70a51025604483930722004c0fd8205012a0a7c0c9409583f602241c88013040a0e4c04c821103fa05dc04a864f034902560b8809482ef0814044839102ed02660098205044a02240cf8413045e0a1c1c9820b08a6)) (q (ReplayFast.packedGroup 6 0x1562061c00f05be2c2414d82f8809b003c0fa804d065201cc058c039091100ee01385190a16146c055800f07c615841d28c48804f001c03c803a800f001c01380ab801e5b22013c027000e003c03a809b014603ac026842281470b4416382cf0a36038c06e86f30a12167c6878eaf03de0a9a04dc00f2182036c72d4027800e003c61c83b7001e030a003c0070136009c2f3808d0146146422140a389920b2c00783f51db21a3c063817c800f168404d80270992088c04d8641004e103c3d085e7001e1b840e68125000e0be428c80aa800f02dc02680e1000d009e0078027037e00bc04a402780ea026c32085e7001e094420d84cf0146009c2f8804f11c214d4053808104b9009e051800f0bce106c267809b04e202c401380a70cb61b6c9c140b184a2179c217810a8147003c2f3841b099e026c1288329013f146401d409b801e039c02f4079801e07a417080ae80a7003c009825109a100ee007803b0476095420e82f70c86489c186403b801e00ec7d782fb224249cc86c403b801e0c0420e927304c5007e2ef93e90885005e18a8160802b005c078887c801f014c00d811d05b60054007803b003e186425183a68077014c00d860707dd003e00b800f2d7d007e04f811d05b6147c1e6801500f231b40d480530036007c01d81e701de12ac0518df51e02026c75e40a380aa03040f0403b813e005401d80a3023a179c2cc84248147047400f94e6807700e401d8403037d007e00a811d0bfe03c40d5801f00b5027e08e82db002a31b4029801b05a601d41fd809f0bfe06ac1f7805b0c0e03c400f409f80a6047416d801518da0b4c28f83cd00f2027c77180c11cb5027e06c80cd1be901e6026932b2d7d01664bd81570a2d005600a8059023a0f3416d805300360fbc03c813b049a02c416f409b81363b42045c0b706fa0cc202ac26f050a0e6c02a815109d50156051809f0ac5005602c811d079a147c16d8053020604dc0df80e50c0e02ec04582a3053e02dc9d595a5002a01541bc8c9d27d1040e16980bb0206101a072c0e50207021c0a8846080e30e641cf854e80b305b408e8053003606ac1f7805b00e2049c2ac86070c32095c593805500b22b5491f80f123e903ce037842281df179c029801b07de10bca3540ed825e02ea02ec67104fd014e029805d01cf04dc07785e707b90176029837500ba06fa070c3a10085014e02987b9014b001c1d081ab024a010a029c0a500a602340a04053814a050407083cd0be202940db851305c217fc02183a1000e07c42118053021202e426f40e1814a099206bc6b1097d029602e80a50b42034c145828f01ae02342f380d305b60f3424d95b70f1215d439b9201043218549f4818f042e100206bc031014b017405240d385ba016c08c82ae81a306ac094843d082d033e1e283b30a0d032e01e80c583ba180a059c4d1025a0eaa057c0130bf5027601191c50cb605ac831809d09a102ae0878bb50441017e02f84d0813b004c13240958bce00aa043c399073e1392041c38b06b1020679f865b0ee61df40b9855a80c3503c18f84b702a5013e1ab83cd006e006c28c8061013a58fc1378067009e4a84308404f86ae00f4b5f801b006e0f34030809d2c7e013c04285e70102192c1ed4081802e00f407983c2809f013c13785190bce535404382e303b64302030c3570a320f3401b801b0026020404a806110f61a1c1e180bb007a020c1a54095802e05bc00e800f02e202d4b5f8ecb1bda3adc7838ec12622347a040c64b0c8a171c08d406186ae14641e685f10036021401b80610093179cb1f8721094215cc02c8457016a11e40458129039a1c4c3a9804901ce0202042c5e70c320c3a030c3cd006e02ec00d83570a320d2c030803d010711b468f406184120f0a027c2c7019e0b4405740498b9a1dd41f54037804e109c01b828d0092013c0308356810343ac17f838720bd01860098051012a0f0a028c01b0d89013e02484270036013c36283be809f034c024c0370092146428a851b009e0cdc1b785790166055c550404f809200dc213804f06de096422680ab00220bd2027c04f0036009c02485190a16146c01b828d052e021421382d30026099430c82f91612255c030805104e253cc09f406180260dc40cc404f804e012428c8329006e0a3414b808d034e03846ba83831b7901260468027006e0a3414b801b0f8e075a01bc0270092013c169917b0036009c024804f00c200dc1698c6d0652043433a940e80c3013c024801b0a32142c28d843701a1013e01382d3084e00dc8f7804f00e500de042801b002601840408001006e031c7608eb71e0e3c1476581af04f500de00d8081006e1914024802702e20844145849b25960ec4138408180c2012400d85190a2a142c28d843700f630ca030c049010a009c169801b0026018428c850b0a3610dc58480810106035c6ef81af1bc1020e6948d111a26549c0d68d1881030314065850501da549c6874061810a009c126803705a6006c00980011d9236a408a8081035e044475b40378092021401382d30036004c01b824d00c200041a18ec91b520454040cd3b010602046f640618a32142c28d84371612158422f804b8736312201bc049010a009c169801b0026068c01b804b0a16146c584404b8036024a01bc427003613dc21b963f023e15b422c83bf006e) (q (ReplayFast.packedGroup 6 0x122401f84d10c0e2f342ef830310624bac9a38053015e05b404285f1003a001c11385dd06b20ed407880150116009407c81d50042006415840018076009c08e801f007a003c00e8001006e0a3c02f860703ba1362011c11d0be2003c00a8b7c803f000400e8027000e003c00f803709a20d641268519009a00a404481b505a207f428b401f803a003c153828f014d000600e8027000e003c13281bf0c0e000428c802b06b2008c01782ad00f20e0c00f402b823a14642ee801d004e0b4c07a8025804a003c013811d010a17c401a4001804e00740df82d3004a0994303800f023a02142f8800118da177401580358606027c244402b823a31b42ee8025001e009c04285f1004600f403983090029000601381bf003a001c007800106b2008c017806c8003003c00e8001004e06fc169812f009a01a402c4025823a177c00e8007001e111428c8c6d009a000403482e3134d008e013801d006e004c14c82a5037d007e6d48470803b003c00f801d0a3202b417c80ec803b003c00e818105be394401180c11db1008e00e82df001e001c0c0801f217a2cb4654802700be1864303807501da04bc024401d803e003c01385e700960072010c0212a2a009200ec01f0352007407680ad011a009c003800f09560d6c33c8ea3232a02bc1268fdd00ae41c200ec00f004e02142f381a9003e17ccb1f82f90e424c94097851908b2181c05a801d009214640138007001e12ac1ad86791d464654057824d0ce23f7413f9070803f00ac046802b001e00d401190c1058e0b44284812f003d008e007803503ae008c01380af05be07c47ee8301224500d6011802b000e146428d80db1d4e078437d8e5b05be07c40378e7907f2165c2114023806a008c02d40358056009c003800f0026014c0b485a9039d008e015808d001e001c011835900820e3c07b802b2612179c01a86e305ca0c142b4804f001604943be81310bdd013e00780bb04624b2a01ac5e7001e001c1ac838f264a1ab40978060804700d4007804f004604bc23784a10175008e0078022809f1464984800f009e008e02083c30c964ba4011404f8bce01ea01ac02b000e003c04681690a9a045a015d309001e177c027802300ce00ac01a80550a32031403d4055806a00ac003800f06b20e3c02e40358056001c00780830056019c02785df2612009c28c807b0026010417280272612177c033802b0a3201ec00980070c3a199c02a8035057a07f40c040358a3200ac033800f006a01f46bf40558806099201ac51900ce003c0158079009e009c12683cd08d2015401a8f0a80f7001c0078bcd099e108411485c9017e0a0a015c00f005600f4058402b801e01ec2ef802a80f7013c01185df001e0312033c04f00fd01760278023004e004c1728007001e0774232404f8bbe009c00784a127b2133c30380cb001e177c02786d50b59013e027800f006a5b22027c3cd2612009c9ec86190dbe013c16f81a9049a01ec28c800f00ba0bac03380cf07fd01ee003800f0bba10d202ec027001e177c25084cf0026001c156805d09de17740a6405d800e003c255851922da3a2c82f805d1f91013e013800f0bbe1284267801327b2181c03a85a50ab614dc12e402f853600da013c02701a20b84052802f0a2603ca017c0d105c202940f380d3000e003c07d840104ca0a3c109402781a2034c1708007001e146401381e7005e0a341478bb5012500be06882e1004e079c28c8007001e0cec11640278a32001c00782430a32003c1eb80d105c2003c0698027053a07c42148519000e0a3c017813504f2106420e402f81a2034c170800f004e0a740f884290a32003c26884191d4208fc20e8fae804f1464013802f01a2034c1478007001e0d341a08134805f1464013800f005e0d0407d402f801e3f4c11f8e94804f003c1eb401f82b2057c26b4007800e003c03d4007803e00c40558027005e007c0038031001e0214320804f03e60b7c01d80370cb61b7422a82a707c5013e003803b009e07dc050404f801e032407580a3013500ee0078094805f001c007802f030a1222013c01f000e1e64264802704e200ec1708132807707cc0f684b8804f007c32085e700624fa4222401f8c82009c046803b0f32007a01dc03b004e02342f3800f0097013c015403b804e0234320865b003d009e2fa86410bce001c013865b007601d429a855b009607b40df8b951465012ea7b80268077196c01d4027800e009c3118075007707cc0c44027804e172c0d540278c82001c6e582410c321a0c0f98132800f003c003803b0b42012c042802703ea020404e8329060613442448641013f00e400a8072813b07d409d408198da0cba013c00f004e102a03cc24f06920852013c04b0076001c01382df00f2003c046884b291217740598645120200da03cc007004e0b7c0078519000201a42294027800e009c03c809e804f001c02582d30076003c1ae808d079a009c04080bb013a02b2040c03b011a177401885a10bce003c25082f907c64c9426787770ee60e2c0318535018d013600794988097001c17081f507bd00ee01d839d034d00ee013850b0a3602ac0d3803b0096158201dc00700f2003c042803b0156009c28d850b0a324a3c02682c101860b4cb42826502560ccc1ae85e709420be426780810dbe0e2c1c280630a6a1574063c2f32516) (ReplayFast.packedGroup 6 0xc1e68000800702340d38399000900060218003000a00040058b9d0a2a0b140048157162205744c480070ce64f82005c0030a2a00140018099000a0e6c002800f00360014001800b001e003412d8017069a0064126809700220052006c005002e010400c801d05a631b4009800c803b001400dc2d104c1005600780150455005e0028019006e192c01a4015800a000c00c820d1fa21a34349889900ae21d415e930480230014019803f00321f8c40d82d104c2095c12a863f086214ecaab8122801f002c0088003000a000416885dd043e003c00c801b07362c44337801506f60f5400280031fa222443a7839b00021784983801905a217c400485db0242171402d8039002e093416994c7086601cca7982bb0ef202e41f4401780060d4416481eb278608da00ac0010bc210bc2ee8009002e02dc2034011802201a2009c6410059004600280030016003c00c801b0d5e0044009839b028610b2009c009000a055ca5c4011800a006408f80010bc217c42cc85af0202018c008804c801f000c00286c705a22b1c982400b800a00240ae815712fd00261e680018002000a002c003001e008c00280090006001400084e50006000400e808d00161434009858b0a2a15442e9935110ba21449c440138006212428a96dd07c20d1c36884e9002900161e684d7009e13942818087002601ac01e8004803b000c00e801f001e00942fc8021004e013c272802909da00ac26b8087002602f41668104805717842f88121009a021c00240298006176c24f85eb0bc214bc3a7937923fa1d62013c0030046003e29e801f001d0096001801d0bba166400f80250a1e13b2012c0030047581400e40218006078c2b1401f879a007600180010aa2000c000815f0a61002e001801f0a2a002c2af801d0a5a0564a6684d710b2049494c935f04062214283401d8006007c005855f0a62014400e400b803e002c029801f00160f34296400b8016016c07f8101003e16440ac802109ae1594089939b0795002e00f85270046000c00f87650406228c940805b01fe04042c8800b07ce150c3ad81a12aba14c2011c01f09ae182402140218006174c24f93e6803b007c2988007003a159200fc021079a007a010c003003e008401194fd02f6057c28440238eca057c0de402182be154200fc0030eca003c018801f0002122a00fc0030bc205449c8930709da143c2ee401d9056000a007c1510a05002600180010a9d001e10f844e8007000c011800302ba007a001c00702ba000a003c009005e0f34003400982c6000a003c00302ae0072001c00300420f340144003804a146c2ea802729c64d42000c00900060234357800f09a614540008007225d00062698001000f0dac296400180aa001c09285f7011a448c00d802b0bca012c000402b811a00ec89a400f8006003c046836507d9003e62580098a2200242c786af17f100260b185110012080429e400990b64a0403892b48007000c024800f0012004c00c80470119003e02280308013012402c80090bfe0232004c049002601641d18003011a00c41bf8379001207dc0f9800e8013016c00c85e1085e4c741f982d100360e8c2d08063247e00ac004805d043e12ea02ec06909ce101a004c42f263a05841b9823505a60022015c02b00720dec1b9405980260e8c0248003011a113c28c839480270124009808c80a3161c357842b0e9e10fa014c151005100262178009016a041a015c87d01d2016a009c02b0026015406b40138b32000ca7685e1002500ae2fc804906f200c498e805327ca00ac2a981e309d9000693c94ed00020c62024c39f034d011e02894ec8027006c30140038006190c3ec80030c860aa434181ed00bd000e02e85e10be20dfc0098031008e05b432881e52ce64e2c38d800306f2015c2cc9201259a0d4c10d4047802600c402e85e100b604e407e8129007a000c023401380ba5b2402480590036004a024c37f0e12079401e82a90006015c0648771032d004e02e837f00be0b4c03080130b5e3c9401d804784360992009c06106fe017c16981d903e201742f881450026018c01e871b05520de42c282650622077c16b806f0092005c1258ddb008e1ba415f4047808e092c1b38dda80931c6c04780a909c20122030c37f00be07c402e83cd0bc217c42fc81a90252012c030806c80bb016c046837f05d20514031803d0e36152c09c8065024a0172032c067000211440b280648097192401d8533009501be7f18feb0dd23fa2036c43b02950176257805c800300049604069800201da033c0010a510196000846280c30004233405f80020c5a02ec00100c9016600081c880af0004135405580024e4a029c0010b65013e00083ba809b0004a42404b80024972024c00101210106000953a807f0004ab7403d800233a201dc0012afd00d60009480805f0004505402b80020f4a014c0010b05009e000857a804b00042bc402380021522010c0010a7d007e0008a0e803b00044c3401980024e4c1b6401583ae5a143e340138ae6319466d843919c9003e13a80df04cd001e28080010af2078c2694001804e001c0078001002602bc00a8519003205f401480d50451006600a8001023a003c0138013091200fc268860706060214b5f80230b3248fa00ac001025e047400780270026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33585 : (runProg 6 (evenMask 217) (s33585,get4 s33585 0) p33585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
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
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h29 h56 h58 h64 h70 h76 h78 h90 h93 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z7522,(R u1 Z3 1)⟩,⟨Z1040,(R (R Z5026 u76 76) u124 124),Z1040,Z1040⟩,⟨Z1652,Z5767,Z1652,Z1652⟩,⟨Z2482,(R Z6913 u70 70),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z200 1),Z3859,Z7634,(R u1 Z200 1)⟩,⟨Z1164,Z5268,Z1164,Z1164⟩,⟨Z1876,(R Z6232 u64 64),Z1876,Z1876⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7004 u70 70),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z503 78),Z4337,(R (R Z7732 u58 58) u64 64),(R u78 Z503 78)⟩,⟨(R u26 Z1318 26),Z5392,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u8 Z2053 8),(R Z6722 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7157 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4925 u76 76),(R Z7822 u64 64),(R Z931 u90 90)⟩,⟨(R u29 Z1467 29),Z5531,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u107 Z2241 107),Z6824,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3258,Z7418,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3652,(R Z7560 u64 64),(R u65 Z31 65)⟩,⟨Z1097,(R (R Z5045 u76 76) u126 126),Z1097,Z1097⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5790,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3881,Z7655,(R u8 Z309 8)⟩,⟨Z1187,Z5287,Z1187,Z1187⟩,⟨(R u109 Z1918 109),Z6456,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R (R Z7025 u58 58) u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z618,Z4560,(R Z7757 u58 58),Z618⟩,⟨Z1387,Z5423,Z1387,Z1387⟩,⟨Z2080,Z6743,Z2080,Z2080⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7200 u58 58),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z984,(R Z4945 u76 76),Z7843,Z984⟩,⟨(R u29 Z1528 29),(R Z5569 u124 124),(R u29 Z1528 29),(R u29 Z1528 29)⟩,⟨(R u45 Z2297 45),Z6845,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3321,Z7435,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,Z7588,(R u65 Z70 65)⟩,⟨Z1113,Z5203,Z1113,Z1113⟩,⟨Z1774,(R (R Z5835 u124 124) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2549 113),(R Z6968 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z4083 u76 76),(R Z7677 u64 64),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u8 Z1207 8),(R Z5312 u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1972,Z6533,Z1972,Z1972⟩,⟨(R (R Z2784 u120 120) u126 126),Z7089,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4616 u126 126),Z7776,(R u16 Z732 16)⟩,⟨Z1408,Z5464,Z1408,Z1408⟩,⟨(R Z2178 u58 58),Z6784,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R (R Z3074 u58 58) u64 64),Z7248,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z1002,(R Z4965 u76 76),Z1002,Z1002⟩,⟨(R u29 Z1584 29),(R Z5669 u124 124),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2322 109),Z6864,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3436,Z7457,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7608,Z141⟩,⟨(R Z1144 u70 70),Z5225,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1841,Z5978,Z1841,Z1841⟩,⟨(R u113 Z2605 113),(R Z6986 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4220,Z7697,(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5358,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2023,Z6674,Z2023,Z2023⟩,⟨(R Z2836 u120 120),(R Z7116 u58 58),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4684 u124 124),(R Z7793 u64 64),(R u16 Z796 16)⟩,⟨(R u26 Z1424 26),Z5494,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2222 43),Z6802,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3183 u58 58),Z7398,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨Z1024,(R Z4997 u76 76),Z1024,Z1024⟩,⟨Z1617,(R Z5700 u126 126),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6887 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3519,Z7480,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7530 u64 64),(R u65 Z19 65)⟩,⟨Z1045,(R Z5030 u76 76),Z1045,Z1045⟩,⟨Z1658,Z5773,Z1658,Z1658⟩,⟨(R Z2486 u80 80),(R Z6933 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z231 65),Z3863,(R Z7642 u64 64),(R u65 Z231 65)⟩,⟨Z1175,Z5272,Z1175,Z1175⟩,⟨Z1880,Z6314,Z1880,Z1880⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7008 u64 64) u70 70),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4366,Z7736,(R u43 Z522 43)⟩,⟨(R (R u26 Z1329 26) u58 58),Z5398,(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R u8 Z2058 8),(R Z6726 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2916 u58 58),(R Z7161 u58 58),(R Z2916 u58 58),(R Z2916 u58 58)⟩⟩,⟨⟨Z957,(R Z4930 u76 76),(R Z7829 u64 64),Z957⟩,⟨(R u29 Z1472 29),Z5550,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u43 Z2245 43),(R Z6828 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3263,(R Z7422 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,Z7571,(R u1 Z36 1)⟩,⟨Z1101,(R Z5050 u76 76),Z1101,Z1101⟩,⟨Z1731,Z5797,Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R Z6950 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z341,Z3885,(R Z7659 u64 64),Z341⟩,⟨Z1191,Z5293,Z1191,Z1191⟩,⟨Z1939,Z6472,Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R Z7031 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4572,(R Z7762 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1391,(R Z5428 u124 124),Z1391,Z1391⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6747 u64 64),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u43 Z3007 43),Z7217,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z989,(R (R Z4950 u76 76) u126 126),(R Z7847 u64 64),Z989⟩,⟨(R u78 Z1559 78),(R Z5575 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2301 45),Z6849,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,(R Z7443 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,Z7593,(R u1 Z92 1)⟩,⟨Z1122,Z5208,Z1122,Z1122⟩,⟨Z1780,(R Z5845 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2553 113),(R Z6972 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4096 u76 76),Z7682,(R u8 Z359 8)⟩,⟨(R u56 Z1214 56),(R Z5324 u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1983,(R Z6562 u58 58),Z1983,Z1983⟩,⟨(R u56 Z2795 56),Z7098,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z773 u80 80),Z4628,(R Z7781 u64 64),(R Z773 u80 80)⟩,⟨Z1412,Z5468,Z1412,Z1412⟩,⟨Z2197,Z6788,Z2197,Z2197⟩,⟨(R (R Z3078 u58 58) u64 64),Z7257,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z1006,(R Z4971 u76 76),Z1006,Z1006⟩,⟨(R u29 Z1588 29),(R Z5677 u124 124),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2326 109),Z6871,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,Z7462,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3773,Z7614,(R u8 Z160 8)⟩,⟨Z1148,(R Z5232 u124 124),Z1148,Z1148⟩,⟨Z1853,(R Z6042 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z6992 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4234,(R Z7704 u64 64),(R u1 Z414 1)⟩,⟨(R u29 (R u26 Z1260 26) 29),Z5373,(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨Z2032,(R Z6693 u58 58),Z2032,Z2032⟩,⟨(R u56 Z2841 56),Z7133,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4700 u124 124),Z7798,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1428 26),(R Z5500 u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2226 107),Z6808,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3234 u64 64),Z7403,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1028,(R Z5012 u76 76),Z1028,Z1028⟩,⟨(R Z1621 u93 93),(R Z5707 u126 126),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6892 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3531,(R Z7485 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7538 u64 64),(R u65 Z23 65)⟩,⟨Z1072,(R Z5035 u76 76),Z1072,Z1072⟩,⟨Z1666,Z5778,Z1666,Z1666⟩,⟨(R u49 Z2505 49),(R Z6937 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,Z7647,(R u65 Z239 65)⟩,⟨Z1179,Z5277,Z1179,Z1179⟩,⟨Z1884,(R Z6346 u64 64),Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R Z7013 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4474,Z7743,(R u107 Z556 107)⟩,⟨Z1360,Z5403,Z1360,Z1360⟩,⟨(R u56 Z2063 56),Z6733,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2934 113),(R Z7165 u58 58),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z962,(R (R Z4935 u76 76) u126 126),Z7834,Z962⟩,⟨(R u29 Z1489 29),(R Z5556 u124 124),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u43 Z2249 43),Z6834,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7426,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R Z7577 u64 64),(R u1 Z41 1)⟩,⟨Z1105,Z5193,Z1105,Z1105⟩,⟨Z1755,(R Z5816 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z6959 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z345,(R Z4061 u76 76),Z7667,Z345⟩,⟨Z1195,(R Z5300 u124 124),Z1195,Z1195⟩,⟨Z1956,(R Z6486 u58 58),Z1956,Z1956⟩,⟨(R u56 Z2749 56),(R (R (R Z7036 u58 58) u64 64) u70 70),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4584 u126 126),(R Z7766 u58 58),(R u78 Z716 78)⟩,⟨Z1395,Z5445,Z1395,Z1395⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6758,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3019 43),Z7227,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z993,(R Z4956 u76 76),(R (R Z7852 u58 58) u64 64),Z993⟩,⟨(R u29 Z1574 29),Z5580,(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u45 Z2312 45),(R Z6854 u58 58),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3359,Z7448,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7598,(R u65 Z117 65)⟩,⟨Z1128,Z5214,Z1128,Z1128⟩,⟨(R u107 Z1815 107),Z5856,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R Z6976 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4109 u76 76) u124 124),(R Z7686 u64 64),(R u8 Z363 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5330,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R Z1992 u70 70),(R Z6598 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2827,(R Z7106 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4644 u126 126),(R Z7785 u58 58),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u26 Z1416 26),(R Z5478 u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2203,Z6793,Z2203,Z2203⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7270 u58 58),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1016,(R (R Z4976 u76 76) u124 124),Z1016,Z1016⟩,⟨Z1603,(R Z5684 u124 124),Z1603,Z1603⟩,⟨(R u45 Z2330 45),Z6875,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3495,(R Z7467 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z183,Z3827,(R Z7622 u64 64),Z183⟩,⟨Z1153,Z5249,Z1153,Z1153⟩,⟨Z1863,(R Z6054 u70 70),Z1863,Z1863⟩,⟨(R u56 Z2640 56),(R Z6996 u70 70),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4244 u124 124),(R Z7711 u64 64),(R u65 Z446 65)⟩,⟨(R Z1304 u90 90),Z5381,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2043,(R (R Z6712 u58 58) u64 64),Z2043,Z2043⟩,⟨(R u56 Z2847 56),Z7139,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4704 u126 126),Z7805,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1432,(R Z5508 u126 126),Z1432,Z1432⟩,⟨(R u107 Z2230 107),Z6813,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3238,Z7408,Z3238,Z3238⟩⟩,⟨⟨Z1032,(R Z5016 u76 76),Z1032,Z1032⟩,⟨Z1626,(R Z5758 u124 124),Z1626,Z1626⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6897 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3563,Z7491,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7553,(R u65 Z27 65)⟩,⟨(R Z1093 u93 93),(R (R Z5040 u76 76) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1674 u80 80),(R (R Z5786 u124 124) u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2509 113),(R Z6941 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3877,(R Z7651 u64 64),(R u8 Z263 8)⟩,⟨Z1183,(R Z5282 u124 124),Z1183,Z1183⟩,⟨Z1888,Z6404,Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4494,Z7750,(R u16 Z577 16)⟩,⟨Z1371,(R Z5416 u124 124),Z1371,Z1371⟩,⟨(R u56 (R u8 Z2068 8) 56),Z6738,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7172 u58 58) u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z970,(R Z4940 u76 76),(R Z7838 u58 58),Z970⟩,⟨(R u29 (R u26 Z1520 26) 29),(R Z5564 u126 126),(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R u107 Z2269 107),Z6840,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3317,Z7430,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,Z7583,(R u65 Z63 65)⟩,⟨Z1109,Z5199,Z1109,Z1109⟩,⟨Z1770,(R Z5826 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R Z6963 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4074 u76 76),Z7673,(R Z349 u72 72)⟩,⟨Z1199,(R Z5305 u126 126),Z1199,Z1199⟩,⟨Z1966,(R Z6526 u58 58),Z1966,Z1966⟩,⟨Z2779,Z7077,Z2779,Z2779⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4596,Z7770,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1401,Z5449,Z1401,Z1401⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6780,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7237 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z998,(R Z4960 u76 76),Z998,Z998⟩,⟨Z1580,Z5663,Z1580,Z1580⟩,⟨(R u109 Z2316 109),Z6858,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3380,Z7453,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7602,(R u65 Z127 65)⟩,⟨Z1136,(R Z5219 u124 124),Z1136,Z1136⟩,⟨(R u107 Z1828 107),(R (R Z5866 u124 124) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2591 49),(R (R Z6980 u58 58) u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z4116 u76 76) u126 126),Z7691,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1238,(R Z5338 u126 126),Z1238,Z1238⟩,⟨Z2017,(R Z6646 u58 58),Z2017,Z2017⟩,⟨Z2832,Z7112,Z2832,Z2832⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4656,(R Z7789 u58 58),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1420,Z5487,Z1420,Z1420⟩,⟨(R u43 Z2212 43),Z6797,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3179 u58 58) u64 64),(R Z7288 u58 58),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z1020,(R Z4993 u76 76),Z1020,Z1020⟩,⟨Z1607,(R Z5695 u124 124),Z1607,Z1607⟩,⟨(R u45 Z2335 45),(R Z6880 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3501,Z7476,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3831,(R Z7629 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨Z1159,Z5253,Z1159,Z1159⟩,⟨Z1869,(R (R Z6098 u64 64) u70 70),Z1869,Z1869⟩,⟨Z2648,(R (R Z7000 u64 64) u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u26 Z469 26),Z4252,(R Z7722 u64 64),(R u26 Z469 26)⟩,⟨(R u26 Z1310 26),(R Z5387 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2048,(R Z6717 u70 70),Z2048,Z2048⟩,⟨(R u56 Z2856 56),Z7146,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z906,(R Z4728 u124 124),(R Z7814 u64 64),Z906⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),Z5526,(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2235 107),Z6820,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3244,Z7413,Z3244,Z3244⟩⟩,⟨⟨Z1036,(R Z5021 u76 76),Z1036,Z1036⟩,⟨(R u16 Z1637 16),Z5762,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2435,(R Z6904 u70 70),Z2435,Z2435⟩,⟨Z3570,Z7506,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7525,(R u1 Z4 1)⟩,⟨Z1041,(R (R Z5027 u76 76) u126 126),Z1041,Z1041⟩,⟨Z1653,Z5768,Z1653,Z1653⟩,⟨(R Z2483 u80 80),(R (R Z6915 u58 58) u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3860,Z7637,(R u1 Z206 1)⟩,⟨Z1166,Z5269,Z1166,Z1166⟩,⟨Z1877,Z6300,Z1877,Z1877⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7005 u70 70),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4338,Z7733,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1319 26),(R Z5394 u124 124),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u56 Z2055 56),(R Z6723 u70 70),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7158,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z932,(R Z4927 u76 76),(R Z7825 u58 58),Z932⟩,⟨(R u29 Z1468 29),Z5542,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,Z6825,Z2242,Z2242⟩,⟨Z3260,Z7419,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,Z7567,(R u65 Z32 65)⟩,⟨Z1098,(R Z5046 u76 76),Z1098,Z1098⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5791,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6946 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3882,Z7656,(R u8 Z310 8)⟩,⟨Z1188,(R Z5289 u124 124),Z1188,Z1188⟩,⟨(R u109 Z1924 109),Z6457,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4564,(R Z7758 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1388,Z5424,Z1388,Z1388⟩,⟨Z2086,Z6744,Z2086,Z2086⟩,⟨Z2999,(R Z7201 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z985,(R Z4946 u76 76),(R Z7844 u58 58),Z985⟩,⟨(R u26 Z1532 26),(R Z5570 u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2298 45),(R Z6846 u58 58),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3322,Z7438,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,Z7590,(R u65 Z71 65)⟩,⟨Z1114,(R Z5205 u124 124),Z1114,Z1114⟩,⟨Z1775,(R Z5836 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2550 113),(R (R Z6969 u58 58) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4084 u76 76),Z7678,(R u8 Z356 8)⟩,⟨(R u56 Z1208 56),Z5315,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1975,Z6553,Z1975,Z1975⟩,⟨(R Z2785 u126 126),Z7090,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z750,Z4620,Z7777,Z750⟩,⟨Z1409,Z5465,Z1409,Z1409⟩,⟨(R Z2179 u58 58),Z6785,(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨(R (R Z3075 u58 58) u64 64),Z7253,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z1003,(R Z4967 u76 76),Z1003,Z1003⟩,⟨(R u29 Z1585 29),(R Z5670 u126 126),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2323 109),(R Z6868 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3437,Z7458,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3763,(R Z7610 u58 58),(R u8 Z148 8)⟩,⟨(R Z1145 u70 70),Z5226,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1847,Z6006,Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R Z6988 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4224,Z7699,(R u8 Z372 8)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z5360 u124 124),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2026,Z6678,Z2026,Z2026⟩,⟨(R Z2837 u120 120),(R Z7117 u64 64),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4688 u126 126),(R Z7795 u64 64),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u26 Z1425 26),(R Z5496 u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2223 43),Z6803,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3184 u58 58) u64 64),Z7399,(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨Z1025,(R (R Z4999 u76 76) u124 124),Z1025,Z1025⟩,⟨Z1618,Z5701,Z1618,Z1618⟩,⟨(R u109 Z2360 109),(R Z6888 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3521,(R Z7482 u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7534,(R u65 Z20 65)⟩,⟨Z1046,(R Z5031 u76 76),Z1046,Z1046⟩,⟨Z1660,Z5774,Z1660,Z1660⟩,⟨(R u49 Z2491 49),(R Z6934 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,Z7643,(R u65 Z232 65)⟩,⟨Z1176,(R Z5274 u124 124),Z1176,Z1176⟩,⟨Z1881,Z6334,Z1881,Z1881⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7010 u70 70),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4382,Z7737,(R u43 Z531 43)⟩,⟨(R (R u26 Z1330 26) u58 58),(R Z5400 u124 124),(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R Z6727 u70 70),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u113 Z2921 113),(R Z7162 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z958,(R Z4931 u76 76),(R Z7831 u64 64),Z958⟩,⟨(R u29 Z1477 29),Z5551,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u43 Z2246 43),Z6829,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3300,Z7423,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,Z7572,(R u1 Z37 1)⟩,⟨Z1102,(R (R (R Z5054 u76 76) u124 124) u126 126),Z1102,Z1102⟩,⟨Z1742,Z5806,Z1742,Z1742⟩,⟨(R u113 Z2518 113),(R Z6953 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z342,Z3886,Z7663,Z342⟩,⟨Z1192,(R Z5295 u124 124),Z1192,Z1192⟩,⟨Z1943,Z6474,Z1943,Z1943⟩,⟨Z2731,(R (R Z7032 u58 58) u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u109 Z657 109),(R Z4578 u124 124),Z7763,(R u109 Z657 109)⟩,⟨Z1392,(R Z5429 u126 126),Z1392,Z1392⟩,⟨(R (R Z2100 u72 72) u120 120),Z6751,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u43 Z3009 43),Z7220,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z990,(R Z4951 u76 76),(R (R Z7848 u58 58) u64 64),Z990⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z5576,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u45 Z2306 45),Z6850,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,Z7444,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R Z7595 u58 58),(R u1 Z100 1)⟩,⟨Z1123,Z5210,Z1123,Z1123⟩,⟨Z1781,Z5846,Z1781,Z1781⟩,⟨(R u113 Z2554 113),(R Z6973 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4100 u76 76),(R Z7683 u58 58),(R u8 Z360 8)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5325 u126 126),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1986,(R Z6566 u64 64),Z1986,Z1986⟩,⟨(R u56 Z2796 56),Z7101,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z774 u80 80),Z4630,Z7782,(R Z774 u80 80)⟩,⟨Z1413,(R Z5470 u124 124),Z1413,Z1413⟩,⟨Z2200,Z6789,Z2200,Z2200⟩,⟨Z3105,Z7261,Z3105,Z3105⟩⟩,⟨⟨Z1007,(R Z4972 u76 76),Z1007,Z1007⟩,⟨Z1590,(R Z5678 u126 126),Z1590,Z1590⟩,⟨(R u109 Z2327 109),(R Z6872 u58 58),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3488,Z7463,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z161,Z3774,(R Z7616 u58 58),Z161⟩,⟨Z1149,(R Z5233 u126 126),Z1149,Z1149⟩,⟨Z1856,(R Z6044 u70 70),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z6993 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z429,Z4235,Z7706,Z429⟩,⟨Z1296,Z5377,Z1296,Z1296⟩,⟨Z2035,(R Z6694 u58 58),Z2035,Z2035⟩,⟨(R u56 Z2843 56),Z7134,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4701 u126 126),Z7799,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u26 Z1429 26),(R Z5501 u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2227 107),Z6809,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3235 u64 64),Z7405,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1029,(R Z5013 u76 76),Z1029,Z1029⟩,⟨(R Z1622 u93 93),Z5754,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6893 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3533,(R Z7487 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z7541,(R u65 Z24 65)⟩,⟨(R Z1089 u93 93),(R Z5036 u76 76),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1669,(R Z5780 u124 124),Z1669,Z1669⟩,⟨(R u113 Z2506 113),(R Z6938 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3874,Z7648,(R Z244 u70 70)⟩,⟨Z1180,Z5278,Z1180,Z1180⟩,⟨Z1885,(R Z6348 u64 64),Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R (R Z7015 u64 64) u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z557 107),Z4476,Z7744,(R u107 Z557 107)⟩,⟨Z1361,(R Z5409 u124 124),Z1361,Z1361⟩,⟨(R u8 Z2064 8),Z6734,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u113 Z2937 113),Z7167,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z967,(R Z4936 u76 76),(R Z7835 u58 58),Z967⟩,⟨(R u29 Z1490 29),(R Z5557 u126 126),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u43 Z2250 43),(R Z6837 u58 58),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7427,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7579,(R u1 Z42 1)⟩,⟨Z1106,Z5194,Z1106,Z1106⟩,⟨Z1756,Z5818,Z1756,Z1756⟩,⟨Z2522,(R Z6960 u70 70),Z2522,Z2522⟩⟩,⟨⟨Z346,(R Z4062 u76 76),Z7668,Z346⟩,⟨Z1196,(R Z5301 u126 126),Z1196,Z1196⟩,⟨Z1959,(R Z6490 u64 64),Z1959,Z1959⟩,⟨(R u56 Z2750 56),Z7070,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4586,(R Z7767 u64 64),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1397,Z5446,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6760,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),Z7228,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z995,(R Z4957 u76 76),Z995,Z995⟩,⟨(R u29 Z1575 29),(R (R Z5584 u124 124) u126 126),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2313 109),(R Z6855 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,Z7449,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7599,(R u65 Z118 65)⟩,⟨Z1130,Z5215,Z1130,Z1130⟩,⟨(R u107 Z1818 107),(R (R Z5860 u124 124) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z6977 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z4111 u76 76) u124 124),(R (R Z7687 u58 58) u64 64),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1228,Z5334,Z1228,Z1228⟩,⟨(R Z1993 u70 70),(R Z6600 u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2828,Z7109,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z783 16),Z4648,(R Z7786 u64 64),(R u16 Z783 16)⟩,⟨(R u26 Z1417 26),Z5480,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2204,Z6794,Z2204,Z2204⟩,⟨(R u109 Z3143 109),(R Z7271 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1017,(R (R Z4977 u76 76) u126 126),Z1017,Z1017⟩,⟨Z1604,(R Z5685 u126 126),Z1604,Z1604⟩,⟨(R u45 Z2331 45),(R Z6876 u58 58),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3496,Z7468,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3828,Z7623,(R (R Z188 u72 72) u76 76)⟩,⟨Z1154,Z5250,Z1154,Z1154⟩,⟨Z1864,(R Z6062 u70 70),Z1864,Z1864⟩,⟨(R u56 Z2645 56),(R Z6997 u70 70),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4246 u126 126),(R Z7716 u58 58),(R u65 Z449 65)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5382,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2044,(R Z6713 u70 70),Z2044,Z2044⟩,⟨(R u56 Z2850 56),Z7140,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4706,(R Z7807 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1433,Z5522,Z1433,Z1433⟩,⟨(R u107 Z2232 107),Z6814,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3239,(R Z7410 u64 64),Z3239,Z3239⟩⟩,⟨⟨Z1033,(R (R Z5018 u76 76) u124 124),Z1033,Z1033⟩,⟨(R u16 Z1628 16),(R Z5759 u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6898 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3564,Z7492,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,Z7554,(R u65 Z28 65)⟩,⟨(R Z1094 u93 93),(R Z5041 u76 76),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R Z1675 u80 80),(R Z5787 u124 124),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2510 113),(R Z6942 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3878,Z7652,(R Z272 u14 14)⟩,⟨Z1184,(R Z5283 u126 126),Z1184,Z1184⟩,⟨Z1889,(R Z6448 u64 64),Z1889,Z1889⟩,⟨(R u113 Z2712 113),(R Z7022 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z579,Z4496,(R Z7753 u64 64),Z579⟩,⟨Z1381,(R Z5417 u126 126),Z1381,Z1381⟩,⟨(R u56 (R u8 Z2069 8) 56),Z6739,(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7189,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z971,(R Z4942 u76 76),(R Z7839 u64 64),Z971⟩,⟨(R u29 Z1523 29),Z5565,(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u107 Z2270 107),Z6842,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3318,Z7431,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,Z7584,(R u65 Z64 65)⟩,⟨Z1110,Z5200,Z1110,Z1110⟩,⟨Z1771,Z5827,Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R Z6965 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z350 u72 72),(R Z4076 u76 76),Z7674,(R Z350 u72 72)⟩,⟨Z1200,Z5306,Z1200,Z1200⟩,⟨Z1967,(R Z6527 u58 58),Z1967,Z1967⟩,⟨(R (R Z2781 u120 120) u126 126),Z7079,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4600,Z7772,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1403,(R Z5451 u124 124),Z1403,Z1403⟩,⟨Z2155,Z6781,Z2155,Z2155⟩,⟨(R u107 Z3045 107),Z7244,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z999,(R Z4961 u76 76),Z999,Z999⟩,⟨Z1581,Z5664,Z1581,Z1581⟩,⟨(R u109 Z2317 109),Z6859,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3403,Z7454,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z7603 u58 58),(R u65 Z128 65)⟩,⟨Z1139,(R Z5220 u126 126),Z1139,Z1139⟩,⟨Z1833,(R Z5867 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R Z6981 u64 64) u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4120 u76 76),Z7693,(R u16 (R u8 Z368 8) 16)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5339,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2018,(R Z6650 u64 64),Z2018,Z2018⟩,⟨Z2833,Z7113,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z787 16),(R Z4664 u124 124),(R Z7790 u64 64),(R u16 Z787 16)⟩,⟨Z1421,(R Z5491 u124 124),Z1421,Z1421⟩,⟨(R u43 Z2213 43),Z6798,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z7289 u64 64),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z1021,(R Z4994 u76 76),Z1021,Z1021⟩,⟨Z1608,(R Z5696 u126 126),Z1608,Z1608⟩,⟨(R u45 Z2337 45),(R Z6882 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3505,(R Z7477 u58 58),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3833,(R Z7630 u58 58),(R (R Z193 u72 72) u76 76)⟩,⟨Z1160,(R Z5255 u124 124),Z1160,Z1160⟩,⟨Z1870,(R (R Z6100 u64 64) u70 70),Z1870,Z1870⟩,⟨Z2652,(R Z7001 u70 70),Z2652,Z2652⟩⟩,⟨⟨(R u26 Z475 26),Z4280,(R Z7726 u64 64),(R u26 Z475 26)⟩,⟨(R u26 Z1312 26),(R Z5388 u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2049,(R Z6718 u70 70),Z2049,Z2049⟩,⟨(R u56 Z2859 56),Z7147,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z921,(R Z4921 u76 76),(R Z7815 u58 58),Z921⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),Z5527,(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2238 107),Z6821,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3246,Z7414,Z3246,Z3246⟩⟩,⟨⟨Z1037,(R Z5022 u76 76),Z1037,Z1037⟩,⟨(R u16 Z1639 16),Z5763,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2456 u64 64),(R Z6905 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3572,Z7507,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z7526,(R u1 Z8 1)⟩,⟨Z1042,(R Z5028 u76 76),Z1042,Z1042⟩,⟨Z1655,Z5769,Z1655,Z1655⟩,⟨(R Z2484 u80 80),(R (R Z6916 u64 64) u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z207 1),Z3861,Z7639,(R u1 Z207 1)⟩,⟨Z1167,Z5270,Z1167,Z1167⟩,⟨Z1878,Z6302,Z1878,Z1878⟩,⟨(R Z2677 u120 120),(R Z7006 u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z512,Z4340,Z7734,Z512⟩,⟨(R u26 Z1321 26),(R Z5395 u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u8 Z2056 8),(R Z6724 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7159,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4928 u76 76),(R Z7826 u64 64),(R Z933 u90 90)⟩,⟨(R u29 Z1469 29),Z5544,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u43 Z2243 43),Z6826,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3261,Z7420,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,Z7568,(R u65 Z34 65)⟩,⟨Z1099,(R (R Z5048 u76 76) u124 124),Z1099,Z1099⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5793 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6947 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z314,Z3883,Z7657,Z314⟩,⟨Z1189,(R Z5290 u126 126),Z1189,Z1189⟩,⟨(R u109 Z1925 109),Z6458,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z7027 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4568,Z7759,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1389,Z5425,Z1389,Z1389⟩,⟨(R Z2096 u120 120),Z6745,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u43 Z3002 43),(R Z7213 u58 58),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z986,(R Z4947 u76 76),(R Z7845 u64 64),Z986⟩,⟨Z1534,Z5571,Z1534,Z1534⟩,⟨(R u45 Z2299 45),(R Z6847 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,Z7440,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3713,Z7591,(R Z87 u70 70)⟩,⟨Z1115,(R Z5206 u126 126),Z1115,Z1115⟩,⟨Z1778,(R Z5837 u126 126),Z1778,Z1778⟩,⟨(R u113 Z2551 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4088 u76 76),Z7679,(R u8 Z357 8)⟩,⟨(R u56 Z1210 56),Z5317,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1980,Z6554,Z1980,Z1980⟩,⟨(R (R Z2786 u120 120) u126 126),Z7092,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z764,Z4624,Z7778,Z764⟩,⟨Z1410,Z5466,Z1410,Z1410⟩,⟨Z2195,Z6786,Z2195,Z2195⟩,⟨(R Z3076 u58 58),(R Z7255 u58 58),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z1004,(R Z4969 u76 76),Z1004,Z1004⟩,⟨(R u29 Z1586 29),Z5671,(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u109 Z2324 109),Z6869,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3439,(R Z7459 u58 58),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3765,(R Z7611 u64 64),(R u8 Z158 8)⟩,⟨(R Z1146 u70 70),Z5227,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1849,(R Z6026 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R (R Z6990 u58 58) u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4228,Z7701,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u26 Z1257 26),(R Z5361 u126 126),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2028,(R Z6686 u64 64),Z2028,Z2028⟩,⟨(R Z2838 u120 120),Z7125,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4692,(R (R Z7796 u58 58) u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1426 26),(R Z5497 u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2224 43),(R Z6805 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3211,Z7401,Z3211,Z3211⟩⟩,⟨⟨Z1026,(R (R Z5000 u76 76) u126 126),Z1026,Z1026⟩,⟨(R Z1619 u93 93),(R (R Z5705 u124 124) u126 126),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6889 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3524,Z7483,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7535,(R u65 Z21 65)⟩,⟨Z1065,(R (R Z5033 u76 76) u124 124),Z1065,Z1065⟩,⟨Z1662,(R Z5776 u124 124),Z1662,Z1662⟩,⟨(R u49 Z2493 49),(R Z6935 u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,Z7644,(R u65 Z233 65)⟩,⟨Z1177,(R Z5275 u126 126),Z1177,Z1177⟩,⟨Z1882,Z6336,Z1882,Z1882⟩,⟨Z2681,(R Z7011 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z551 107),Z4384,(R Z7739 u58 58),(R u107 Z551 107)⟩,⟨(R (R u26 Z1331 26) u58 58),(R Z5401 u126 126),(R (R u26 Z1331 26) u58 58),(R (R u26 Z1331 26) u58 58)⟩,⟨Z2060,(R Z6728 u70 70),Z2060,Z2060⟩,⟨(R u113 Z2924 113),Z7163,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z959,(R Z4932 u76 76),(R (R Z7832 u58 58) u64 64),Z959⟩,⟨(R u29 Z1487 29),Z5552,(R u29 Z1487 29),(R u29 Z1487 29)⟩,⟨(R u43 Z2247 43),Z6830,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7424,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,Z7574,(R u1 Z38 1)⟩,⟨Z1103,(R (R Z5055 u76 76) u124 124),Z1103,Z1103⟩,⟨Z1745,Z5810,Z1745,Z1745⟩,⟨(R u113 Z2519 113),(R Z6955 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z343,(R Z4054 u76 76),(R Z7665 u58 58),Z343⟩,⟨Z1193,(R Z5296 u126 126),Z1193,Z1193⟩,⟨Z1950,Z6478,Z1950,Z1950⟩,⟨Z2734,(R (R Z7033 u64 64) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u109 Z659 109),(R Z4580 u124 124),(R Z7764 u58 58),(R u109 Z659 109)⟩,⟨Z1393,Z5430,Z1393,Z1393⟩,⟨(R (R Z2101 u72 72) u120 120),Z6754,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u43 Z3015 43),Z7223,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z991,(R Z4952 u76 76),(R Z7850 u64 64),Z991⟩,⟨Z1572,(R Z5578 u124 124),Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z6851,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3339,Z7445,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R Z7596 u64 64),(R u65 Z115 65)⟩,⟨Z1125,Z5212,Z1125,Z1125⟩,⟨Z1782,(R Z5854 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2555 113),(R Z6974 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4102 u76 76),(R Z7684 u64 64),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u56 Z1219 56),Z5326,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1990,(R Z6568 u64 64),Z1990,Z1990⟩,⟨(R u56 Z2797 56),Z7102,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z775 u80 80),Z4632,Z7783,(R Z775 u80 80)⟩,⟨(R u26 Z1414 26),(R Z5471 u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2201,Z6790,Z2201,Z2201⟩,⟨(R u45 Z3108 45),(R Z7263 u58 58),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1008,(R Z4973 u76 76),Z1008,Z1008⟩,⟨Z1591,Z5681,Z1591,Z1591⟩,⟨(R u109 Z2328 109),(R Z6873 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,Z7464,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z165,Z3800,Z7618,Z165⟩,⟨Z1150,Z5234,Z1150,Z1150⟩,⟨Z1858,(R Z6050 u70 70),Z1858,Z1858⟩,⟨Z2626,(R Z6994 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z4236,Z7708,(R u65 Z434 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5379 u124 124),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2038,(R Z6698 u64 64),Z2038,Z2038⟩,⟨(R u56 Z2844 56),(R Z7136 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4702 u126 126),Z7803,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1430,(R (R Z5506 u124 124) u126 126),Z1430,Z1430⟩,⟨(R u107 Z2228 107),Z6811,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3236 u64 64),Z7406,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1030,(R Z5014 u76 76),Z1030,Z1030⟩,⟨(R Z1624 u93 93),Z5755,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6895 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3540,(R (R Z7488 u58 58) u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R Z7551 u64 64),(R u65 Z25 65)⟩,⟨(R Z1090 u93 93),(R Z5037 u76 76),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R Z1672 u80 80),(R Z5781 u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2507 113),(R Z6939 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3875,Z7649,(R u8 Z250 8)⟩,⟨Z1181,Z5279,Z1181,Z1181⟩,⟨Z1886,Z6378,Z1886,Z1886⟩,⟨(R u49 Z2699 49),(R Z7016 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u107 Z558 107),Z4480,(R Z7746 u58 58),(R u107 Z558 107)⟩,⟨Z1362,Z5411,Z1362,Z1362⟩,⟨(R u56 (R u8 Z2065 8) 56),Z6735,(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨Z2942,(R Z7168 u58 58),Z2942,Z2942⟩⟩,⟨⟨Z968,(R Z4937 u76 76),(R Z7836 u64 64),Z968⟩,⟨(R u29 Z1491 29),Z5558,(R u29 Z1491 29),(R u29 Z1491 29)⟩,⟨(R u43 Z2251 43),(R Z6838 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7428,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,Z7580,(R u1 Z43 1)⟩,⟨Z1107,Z5196,Z1107,Z1107⟩,⟨Z1768,Z5823,Z1768,Z1768⟩,⟨(R u49 Z2523 49),(R Z6961 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4063 u76 76),Z7669,(R Z347 u72 72)⟩,⟨Z1197,Z5302,Z1197,Z1197⟩,⟨Z1962,(R Z6492 u64 64),Z1962,Z1962⟩,⟨Z2754,Z7073,Z2754,Z2754⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4588,(R (R Z7768 u58 58) u64 64),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1398,Z5447,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6762 u58 58),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),Z7234,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z996,(R Z4958 u76 76),Z996,Z996⟩,⟨(R u29 Z1576 29),(R Z5585 u124 124),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2314 109),Z6856,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,(R Z7451 u58 58),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,Z7600,(R u65 Z125 65)⟩,⟨Z1132,Z5216,Z1132,Z1132⟩,⟨(R u107 Z1819 107),(R Z5861 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R Z6978 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4112 u76 76) u124 124),Z7688,(R u8 Z365 8)⟩,⟨Z1229,Z5335,Z1229,Z1229⟩,⟨(R Z1994 u70 70),Z6606,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2830,Z7110,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z784 16),Z4652,Z7787,(R u16 Z784 16)⟩,⟨Z1418,Z5483,Z1418,Z1418⟩,⟨Z2206,Z6795,Z2206,Z2206⟩,⟨(R u109 Z3145 109),(R Z7282 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1018,(R Z4978 u76 76),Z1018,Z1018⟩,⟨Z1605,Z5686,Z1605,Z1605⟩,⟨(R u45 Z2332 45),(R Z6877 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3498,Z7474,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3829,(R Z7626 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨Z1155,Z5251,Z1155,Z1155⟩,⟨Z1866,(R Z6066 u70 70),Z1866,Z1866⟩,⟨(R u56 Z2646 56),(R Z6998 u70 70),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z455,(R Z4248 u126 126),Z7718,Z455⟩,⟨(R u26 Z1308 26),Z5383,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2046,(R Z6714 u70 70),Z2046,Z2046⟩,⟨(R u56 Z2852 56),Z7141,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z883,Z4708,(R Z7811 u64 64),Z883⟩,⟨Z1444,Z5524,Z1444,Z1444⟩,⟨(R u107 Z2233 107),(R Z6817 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3241,Z7411,Z3241,Z3241⟩⟩,⟨⟨Z1034,(R (R Z5019 u76 76) u126 126),Z1034,Z1034⟩,⟨(R u16 Z1631 16),Z5760,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6900 u64 64) u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3566,Z7496,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,Z7557,(R u65 Z29 65)⟩,⟨Z1095,(R Z5042 u76 76),Z1095,Z1095⟩,⟨(R Z1676 u80 80),(R Z5788 u126 126),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2511 113),(R Z6943 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3879,Z7653,Z300⟩,⟨Z1185,Z5284,Z1185,Z1185⟩,⟨Z1890,Z6452,Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R Z7023 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z582 16),Z4510,Z7754,(R u16 Z582 16)⟩,⟨Z1383,Z5419,Z1383,Z1383⟩,⟨Z2076,Z6740,Z2076,Z2076⟩,⟨(R (R Z2996 u90 90) u124 124),Z7190,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z980,(R Z4943 u76 76),(R Z7841 u64 64),Z980⟩,⟨(R u29 (R u26 Z1524 26) 29),Z5566,(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u107 Z2273 107),Z6843,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3319,(R Z7432 u58 58),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R Z7586 u58 58),(R u65 Z65 65)⟩,⟨Z1111,Z5201,Z1111,Z1111⟩,⟨Z1772,(R Z5830 u126 126),Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R Z6966 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z351 u72 72),(R Z4081 u76 76),Z7675,(R Z351 u72 72)⟩,⟨Z1201,(R (R Z5310 u124 124) u126 126),Z1201,Z1201⟩,⟨Z1969,(R Z6530 u64 64),Z1969,Z1969⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7081 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4604,(R Z7774 u58 58),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1404,(R Z5452 u126 126),Z1404,Z1404⟩,⟨(R Z2176 u58 58),Z6782,(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R Z3047 u124 124),(R Z7246 u58 58),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1000,(R (R Z4963 u76 76) u124 124),Z1000,Z1000⟩,⟨Z1582,Z5666,Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R Z6862 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3432,Z7455,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7604 u64 64),(R u65 Z130 65)⟩,⟨(R Z1142 u70 70),Z5221,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1837,(R Z5868 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z6982 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z369 8),Z4214,(R Z7695 u58 58),(R u8 Z369 8)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5353,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2020,(R Z6652 u64 64),Z2020,Z2020⟩,⟨(R Z2834 u120 120),Z7114,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4668 u126 126),Z7791,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1422,(R Z5492 u126 126),Z1422,Z1422⟩,⟨(R u43 Z2214 43),Z6800,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3181 u58 58) u64 64),(R Z7291 u64 64),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨Z1022,(R Z4995 u76 76),Z1022,Z1022⟩,⟨Z1615,Z5697,Z1615,Z1615⟩,⟨(R u109 Z2356 109),(R (R Z6883 u58 58) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3506,(R Z7478 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R (R Z7632 u58 58) u64 64),Z194⟩,⟨Z1161,(R Z5256 u126 126),Z1161,Z1161⟩,⟨Z1874,(R Z6166 u64 64),Z1874,Z1874⟩,⟨Z2664,(R Z7002 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u26 Z479 26),Z4288,(R Z7728 u58 58),(R u26 Z479 26)⟩,⟨(R u26 Z1313 26),Z5389,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2051,(R Z6719 u70 70),Z2051,Z2051⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7151 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z922,(R Z4922 u76 76),(R Z7816 u64 64),Z922⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5529 u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u107 Z2239 107),Z6822,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3252,Z7415,Z3252,Z3252⟩⟩,⟨⟨Z1038,(R Z5023 u76 76),Z1038,Z1038⟩,⟨(R u16 Z1642 16),(R Z5765 u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2475,(R Z6907 u70 70),Z2475,Z2475⟩,⟨Z3574,(R Z7511 u64 64),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7527,(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R Z5029 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1656,(R Z5771 u124 124),Z1656,Z1656⟩,⟨(R Z2485 u80 80),(R Z6932 u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z213 1),Z3862,(R Z7641 u58 58),(R u1 Z213 1)⟩,⟨Z1172,Z5271,Z1172,Z1172⟩,⟨Z1879,Z6304,Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R (R Z7007 u58 58) u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4364 u126 126),Z7735,(R u43 Z519 43)⟩,⟨(R u26 Z1324 26),Z5396,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u56 Z2057 56),(R Z6725 u70 70),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2893,Z7160,Z2893,Z2893⟩⟩,⟨⟨(R Z934 u90 90),(R Z4929 u76 76),(R Z7828 u58 58),(R Z934 u90 90)⟩,⟨(R u29 Z1471 29),Z5546,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u43 Z2244 43),(R Z6827 u58 58),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3262,(R Z7421 u58 58),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z35,Z3656,Z7569,Z35⟩,⟨Z1100,(R (R Z5049 u76 76) u126 126),Z1100,Z1100⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5794 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6949 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z340,Z3884,(R Z7658 u58 58),Z340⟩,⟨Z1190,Z5291,Z1190,Z1190⟩,⟨(R u109 Z1931 109),Z6459,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4570,(R Z7761 u58 58),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1390,Z5426,Z1390,Z1390⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z6746 u58 58),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u43 Z3005 43),Z7215,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z988,(R (R Z4949 u76 76) u124 124),(R Z7846 u58 58),Z988⟩,⟨(R u26 Z1537 26),(R Z5574 u124 124),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2300 45),Z6848,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3328,(R Z7442 u58 58),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,Z7592,(R u1 Z91 1)⟩,⟨Z1121,Z5207,Z1121,Z1121⟩,⟨Z1779,Z5838,Z1779,Z1779⟩,⟨(R u113 Z2552 113),(R Z6971 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4092 u76 76),(R Z7681 u64 64),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5322,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1981,Z6556,Z1981,Z1981⟩,⟨Z2787,Z7097,Z2787,Z2787⟩⟩,⟨⟨(R Z772 u80 80),Z4626,(R Z7780 u58 58),(R Z772 u80 80)⟩,⟨Z1411,Z5467,Z1411,Z1411⟩,⟨Z2196,Z6787,Z2196,Z2196⟩,⟨(R Z3077 u64 64),(R Z7256 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1005,(R Z4970 u76 76),Z1005,Z1005⟩,⟨(R u29 Z1587 29),Z5675,(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u109 Z2325 109),Z6870,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R Z7460 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3767,Z7612,(R u8 Z159 8)⟩,⟨(R Z1147 u70 70),Z5230,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1850,(R Z6028 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z4233,(R Z7703 u58 58),Z406⟩,⟨(R u26 Z1258 26),Z5362,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2029,Z6690,Z2029,Z2029⟩,⟨Z2839,Z7129,Z2839,Z2839⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4698 u124 124),Z7797,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1427 26),Z5498,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2225 43),Z6806,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3232 u64 64),Z7402,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1027,(R Z5001 u76 76),Z1027,Z1027⟩,⟨(R Z1620 u93 93),(R Z5706 u124 124),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6891 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3525,(R Z7484 u58 58),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z7537 u58 58),(R u65 Z22 65)⟩,⟨Z1071,(R (R Z5034 u76 76) u126 126),Z1071,Z1071⟩,⟨Z1664,(R Z5777 u126 126),Z1664,Z1664⟩,⟨(R u49 Z2495 49),(R Z6936 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,Z7646,(R u65 Z237 65)⟩,⟨Z1178,Z5276,Z1178,Z1178⟩,⟨Z1883,(R Z6342 u58 58),Z1883,Z1883⟩,⟨(R u49 Z2687 49),(R Z7012 u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4402,(R Z7740 u64 64),(R u107 Z554 107)⟩,⟨(R (R u26 Z1333 26) u58 58),Z5402,(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨(R u56 Z2061 56),(R (R Z6730 u64 64) u70 70),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2928 113),Z7164,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z960,(R (R Z4934 u76 76) u124 124),Z7833,Z960⟩,⟨(R u29 Z1488 29),Z5553,(R u29 Z1488 29),(R u29 Z1488 29)⟩,⟨(R u43 Z2248 43),Z6833,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7425,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R Z7576 u58 58),(R u1 Z39 1)⟩,⟨Z1104,(R (R Z5056 u76 76) u126 126),Z1104,Z1104⟩,⟨Z1754,(R (R Z5814 u124 124) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2520 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z344,(R Z4056 u76 76),(R Z7666 u64 64),Z344⟩,⟨Z1194,Z5298,Z1194,Z1194⟩,⟨Z1955,Z6482,Z1955,Z1955⟩,⟨(R u56 Z2748 56),(R (R Z7035 u64 64) u70 70),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4582 u126 126),(R Z7765 u64 64),(R u78 Z703 78)⟩,⟨Z1394,Z5444,Z1394,Z1394⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6755,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),(R Z7225 u58 58),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z992,(R Z4954 u76 76),(R (R Z7851 u58 58) u64 64),Z992⟩,⟨(R u29 Z1573 29),(R Z5579 u126 126),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2311 45),Z6852,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3357,Z7447,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z7597,(R u65 Z116 65)⟩,⟨Z1126,Z5213,Z1126,Z1126⟩,⟨(R u43 Z1789 43),(R Z5855 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z6975 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4104 u76 76),(R Z7685 u58 58),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5328,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R Z1991 u70 70),Z6578,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2807,Z7104,Z2807,Z2807⟩⟩,⟨⟨Z776,(R Z4640 u124 124),Z7784,Z776⟩,⟨(R u26 Z1415 26),Z5472,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2202,(R Z6792 u64 64),Z2202,Z2202⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7264 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1009,(R Z4974 u76 76),Z1009,Z1009⟩,⟨Z1592,Z5682,Z1592,Z1592⟩,⟨Z2329,Z6874,Z2329,Z2329⟩,⟨Z3491,(R Z7466 u58 58),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z177,Z3826,Z7619,Z177⟩,⟨Z1152,Z5248,Z1152,Z1152⟩,⟨Z1862,(R Z6052 u70 70),Z1862,Z1862⟩,⟨Z2628,(R Z6995 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),(R Z4242 u124 124),(R Z7710 u58 58),(R u65 Z440 65)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5380 u126 126),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2041,(R (R Z6710 u58 58) u64 64),Z2041,Z2041⟩,⟨(R u56 Z2846 56),Z7138,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4703 u126 126),Z7804,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1431,(R Z5507 u124 124),Z1431,Z1431⟩,⟨(R u107 Z2229 107),Z6812,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3237,Z7407,Z3237,Z3237⟩⟩,⟨⟨Z1031,(R Z5015 u76 76),Z1031,Z1031⟩,⟨Z1625,Z5756,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6896 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3543,Z7489,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7552,(R u65 Z26 65)⟩,⟨Z1091,(R (R Z5039 u76 76) u124 124),Z1091,Z1091⟩,⟨Z1673,Z5782,Z1673,Z1673⟩,⟨(R u113 Z2508 113),(R Z6940 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3876,(R Z7650 u58 58),(R u8 Z251 8)⟩,⟨Z1182,Z5280,Z1182,Z1182⟩,⟨Z1887,(R Z6400 u64 64),Z1887,Z1887⟩,⟨(R u49 Z2700 49),(R Z7018 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 Z576 16),Z4488,(R Z7747 u64 64),(R u16 Z576 16)⟩,⟨Z1365,(R (R Z5415 u124 124) u126 126),Z1365,Z1365⟩,⟨(R u56 Z2066 56),Z6736,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7170 u58 58),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z969,(R Z4938 u76 76),Z7837,Z969⟩,⟨Z1519,Z5560,Z1519,Z1519⟩,⟨(R u43 Z2252 43),Z6839,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7429,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,Z7582,(R u1 Z45 1)⟩,⟨Z1108,Z5198,Z1108,Z1108⟩,⟨Z1769,(R Z5825 u124 124),Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R Z6962 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4064 u76 76),(R Z7672 u64 64),(R Z348 u72 72)⟩,⟨Z1198,(R Z5304 u124 124),Z1198,Z1198⟩,⟨Z1964,Z6520,Z1964,Z1964⟩,⟨Z2770,Z7076,Z2770,Z2770⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4592,Z7769,(R (R u78 Z720 78) u80 80)⟩,⟨Z1400,Z5448,Z1400,Z1400⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7236 u58 58),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z997,(R Z4959 u76 76),Z997,Z997⟩,⟨Z1579,(R Z5586 u126 126),Z1579,Z1579⟩,⟨(R u109 Z2315 109),Z6857,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,(R Z7452 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7601,(R u65 Z126 65)⟩,⟨Z1134,Z5217,Z1134,Z1134⟩,⟨(R u107 Z1827 107),(R Z5862 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R Z6979 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4114 u76 76) u126 126),Z7689,(R u8 Z366 8)⟩,⟨Z1232,(R Z5337 u124 124),Z1232,Z1232⟩,⟨(R Z1995 u70 70),(R Z6628 u64 64),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2831,Z7111,Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4654,Z7788,(R u16 (R u8 Z785 8) 16)⟩,⟨Z1419,(R Z5485 u124 124),Z1419,Z1419⟩,⟨(R u43 Z2211 43),Z6796,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7286 u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z1019,(R Z4992 u76 76),Z1019,Z1019⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨(R u45 Z2334 45),(R Z6879 u58 58),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3500,Z7475,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3830,(R Z7628 u58 58),(R Z190 u72 72)⟩,⟨Z1157,Z5252,Z1157,Z1157⟩,⟨Z1867,(R (R Z6094 u58 58) u70 70),Z1867,Z1867⟩,⟨(R u56 Z2647 56),(R (R Z6999 u58 58) u70 70),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z459,Z4250,Z7719,Z459⟩,⟨(R u26 Z1309 26),Z5384,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2047,(R Z6716 u70 70),Z2047,Z2047⟩,⟨(R u56 Z2853 56),(R Z7144 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4724 u124 124) u126 126),(R Z7813 u58 58),(R u26 Z894 26)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5525,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2234 107),Z6819,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3242,Z7412,Z3242,Z3242⟩⟩,⟨⟨Z1035,(R Z5020 u76 76),Z1035,Z1035⟩,⟨(R u16 Z1633 16),Z5761,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6902 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3569,Z7497,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,Z7558,(R u65 Z30 65)⟩,⟨Z1096,(R (R Z5044 u76 76) u124 124),Z1096,Z1096⟩,⟨(R Z1677 u80 80),Z5789,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2512 113),(R (R Z6944 u58 58) u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3880,Z7654,(R u8 Z308 8)⟩,⟨Z1186,Z5286,Z1186,Z1186⟩,⟨(R u45 Z1892 45),Z6454,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z7024 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z589,Z4556,Z7755,Z589⟩,⟨Z1384,Z5422,Z1384,Z1384⟩,⟨Z2077,Z6742,Z2077,Z2077⟩,⟨(R (R Z2997 u90 90) u126 126),Z7198,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z983,(R Z4944 u76 76),(R (R Z7842 u58 58) u64 64),Z983⟩,⟨(R u29 (R u26 Z1526 26) 29),Z5567,(R u29 (R u26 Z1526 26) 29),(R u29 (R u26 Z1526 26) 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6844,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3320,(R Z7433 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z7587 u64 64),(R u65 Z69 65)⟩,⟨Z1112,Z5202,Z1112,Z1112⟩,⟨Z1773,Z5831,Z1773,Z1773⟩,⟨(R u49 Z2532 49),(R Z6967 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4082 u76 76),(R Z7676 u58 58),(R u8 Z354 8)⟩,⟨(R u8 Z1204 8),(R Z5311 u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1970,(R Z6532 u64 64),Z1970,Z1970⟩,⟨(R Z2783 u120 120),Z7086,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z724,(R Z4612 u124 124),(R Z7775 u64 64),Z724⟩,⟨Z1407,Z5453,Z1407,Z1407⟩,⟨Z2177,Z6783,Z2177,Z2177⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7247 u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z1001,(R (R Z4964 u76 76) u126 126),Z1001,Z1001⟩,⟨(R u29 Z1583 29),Z5667,(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u109 Z2321 109),Z6863,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,Z7456,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z7606,Z139⟩,⟨Z1143,Z5223,Z1143,Z1143⟩,⟨Z1840,(R (R Z5872 u124 124) u126 126),Z1840,Z1840⟩,⟨(R u113 Z2604 113),(R Z6983 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4216,(R Z7696 u64 64),(R u16 (R u8 Z370 8) 16)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5356,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2021,(R Z6672 u64 64),Z2021,Z2021⟩,⟨(R Z2835 u120 120),Z7115,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4672,(R Z7792 u58 58),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1423,Z5493,Z1423,Z1423⟩,⟨(R u43 Z2216 43),Z6801,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3182 u64 64),(R (R Z7292 u58 58) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1023,(R Z4996 u76 76),Z1023,Z1023⟩,⟨Z1616,(R Z5699 u124 124),Z1616,Z1616⟩,⟨(R u109 Z2357 109),(R Z6886 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3517,Z7479,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3858,Z7633,(R u1 Z195 1)⟩,⟨Z1163,Z5257,Z1163,Z1163⟩,⟨Z1875,(R Z6227 u58 58),Z1875,Z1875⟩,⟨Z2670,(R Z7003 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z492 78),(R Z4304 u124 124),(R Z7729 u64 64),(R u78 Z492 78)⟩,⟨(R u26 Z1315 26),Z5391,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u56 Z2052 56),(R Z6721 u70 70),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7152,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4923 u76 76),(R (R Z7817 u58 58) u64 64),(R Z930 u90 90)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R Z5530 u126 126),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2240 107),Z6823,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3255,Z7417,Z3255,Z3255⟩⟩,⟨⟨Z1039,(R Z5024 u76 76),Z1039,Z1039⟩,⟨(R Z1647 u64 64),(R Z5766 u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2478,(R Z6908 u70 70),Z2478,Z2478⟩,⟨Z3575,Z7517,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33585 ok33585)
