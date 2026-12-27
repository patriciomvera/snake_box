import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s18848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563317338136) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 140748495519780) (lf 22542605918217) (lf 22542605918217)) (lf 5302231115) (lf 16443662515)) (node (node (lf 92919001391241) (lf 123156845821996) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686309) (lf 8560081973902582349860) (lf 11879686309) (lf 11879686309)) (lf 1745107) (lf 141304224555201)) (node (node (lf 44533509398541) (lf 96767761342512) (lf 44533509398541) (lf 44533509398541)) (lf 1515577) (lf 794717) (lf 3227955)) (node (node (lf 6789122479188201341064) (lf 1044923083876270092) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1441187619047669808) (lf 16443547813) (lf 3178869))) (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 882798996190953514) (lf 97318121824421) (lf 97318121824421)) (lf 121510062301325) (lf 17114783975)) (node (node (lf 13624254603) (lf 1638472) (lf 13624254603) (lf 13624254603)) (node (lf 16040583345) (lf 8707691956389057855526) (lf 16040583345) (lf 16040583345)) (lf 729111) (lf 3178761)) (node (node (lf 7674638256168252850316) (lf 7674512142180183867400) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 67624193450035) (lf 778271) (lf 3178821)) (node (node (lf 1279072873453092876) (lf 8560081960708442816524) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 141300197630113) (lf 1908841) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 102265185058846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289417) (lf 828760198708920370) (lf 128104984289417) (lf 128104984289417)) (lf 100949364644900102929432590) (lf 17114816747)) (node (node (lf 112709673787531) (lf 139653010145376) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055115281) (lf 8560118009296671146032) (lf 26941055115281) (lf 26941055115281)) (lf 729173) (lf 3375389)) (node (node (lf 10182981044251920580612) (lf 1153011673687425032) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12886425772) (lf 9445746397715736690848) (lf 3424597)) (node (node (lf 88521357598865) (lf 855771899660582926) (lf 88521357598865) (lf 88521357598865)) (lf 1630279) (lf 15906726059) (lf 7822176171160722800656))) (node (node (node (lf 40134926016521) (lf 1376296) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 1098986071956291652) (lf 1417261) (lf 1417261)) (lf 12396576851988690042896) (lf 16980484317)) (node (node (lf 9731956871) (lf 113263120072776) (lf 9731956871) (lf 9731956871)) (lf 864788446778294416) (lf 1007699) (lf 3309861)) (node (node (lf 10671546503) (lf 7674728314962298044424) (lf 10671546503) (lf 10671546503)) (lf 12953575611) (lf 7852597349) (lf 3260771)) (node (node (lf 1315106069726691365) (lf 9002839851673342902292) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 99135754527527676485861384) (lf 1135037413930598572) (lf 116557896908816)))) (node (node (node (node (lf 1161938600137375748) (lf 116558433779736) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57727649128487) (lf 828753601639153702) (lf 57727649128487) (lf 57727649128487)) (lf 1053955576194228362) (lf 2007157)) (node (node (lf 7379382255801213173892) (lf 116560715481146) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218149) (lf 7010591500505180471332) (lf 15906218149) (lf 15906218149)) (lf 64327135043605) (lf 141304157438144)) (node (node (lf 79724190736521) (lf 17181179987) (lf 79724190736521) (lf 79724190736521)) (lf 3825541145) (lf 8389369933) (lf 3424567)) (node (node (lf 7969822190145161576584) (lf 6272631652368769122316) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953575585) (lf 7047274567) (lf 3408249))) (node (node (node (lf 4630683653) (lf 94568603549726) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824393) (lf 1071950180540858410) (lf 97318121824393) (lf 97318121824393)) (lf 130305886822541) (lf 206715971371064)) (node (node (lf 11476885643) (lf 1671244) (lf 11476885643) (lf 11476885643)) (node (lf 16040419495) (lf 6789194546121779052586) (lf 16040419495) (lf 16040419495)) (lf 1777863) (lf 3293453)) (node (node (lf 3422724115) (lf 792721504474628104) (lf 3422724115) (lf 3422724115)) (lf 12819325099) (lf 1826975) (lf 3293509)) (node (node (lf 156136825323532) (lf 1153019370537369612) (lf 156136825323532) (lf 156136825323532)) (lf 11953940565911115726917) (lf 128108541542568) (lf 3441023))) (node (node (node (lf 2617368583) (lf 112160789856286) (lf 2617368583) (lf 2617368583)) (node (lf 8560118009301034123400) (lf 140749435043890) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8781650092566125297806) (lf 2072701)) (node (node (lf 918813498284261508) (lf 9298059835337991585850) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369121227708629008) (lf 1153029268558086192) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 729161) (lf 3490077)) (node (node (lf 116558434312338) (lf 8560036922513145774088) (lf 116558434312338) (lf 116558434312338)) (lf 16912957612) (lf 942183) (lf 3359067)) (node (node (lf 123705863954577) (lf 747685509006147604) (lf 123705863954577) (lf 123705863954577)) (lf 13490512007) (lf 16846250155) (lf 94567664025616))) (node (node (node (lf 79791760605864921497911300) (lf 113260972589096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 1099005863165591656) (lf 24741897609229) (lf 24741897609229)) (lf 114912858284177) (lf 1720444884831944766)) (node (node (lf 13892722831) (lf 116561923440716) (lf 13892722831) (lf 13892722831)) (lf 12483715218) (lf 104576584825608356753915930) (lf 3227943)) (node (node (lf 10330573011789929414664) (lf 9002947931467330224136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 17114341567) (lf 7315693637) (lf 3211625)) (node (node (lf 94569275629700) (lf 747687708834709540) (lf 94569275629700) (lf 94569275629700)) (lf 114912455598217) (lf 1135037413527748780) (lf 139647641436176)))) (node (node (node (node (lf 1138823) (lf 139648178307096) (lf 1138823) (lf 1138823)) (node (lf 31339370061861) (lf 1062940782262845478) (lf 31339370061861) (lf 31339370061861)) (lf 59928551661581) (lf 7852564565)) (node (node (lf 7379454317793767399556) (lf 139650460008506) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879669927) (lf 1153035864822644772) (lf 11879669927) (lf 11879669927)) (lf 121510330671253) (lf 3227907)) (node (node (lf 114908697043081) (lf 720652915320127496) (lf 114908697043081) (lf 114908697043081)) (lf 106115288604825) (lf 15101305037) (lf 3506491)) (node (node (lf 483355) (lf 1153011673955860492) (lf 483355) (lf 483355)) (lf 12953526449) (lf 16040927463) (lf 3539321))) (node (node (node (lf 11074084997) (lf 105563719991326) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222821) (lf 828759099197292592) (lf 101716705222821) (lf 101716705222821)) (lf 8707800064226900869260) (lf 8389615675)) (node (node (lf 1140957195) (lf 1687630) (lf 1140957195) (lf 1140957195)) (node (lf 12819161231) (lf 8707691958588081111082) (lf 12819161231) (lf 12819161231)) (lf 1728663) (lf 3440913)) (node (node (lf 12013723795) (lf 1062937482117349384) (lf 12013723795) (lf 12013723795)) (lf 16845856947) (lf 1585320401457348696) (lf 3457357)) (node (node (lf 86441664369572064459407374) (lf 1153025967607234572) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 117111747322053) (lf 128108407095464) (lf 7526956208386795044880))) (node (node (node (lf 13355786375) (lf 139648580960286) (lf 13355786375) (lf 13355786375)) (node (lf 1342104577746755594) (lf 1062950677867495480) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 44535523156041) (lf 17249050875)) (node (node (lf 1171471) (lf 9298113878533520130106) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 1153025970560024632) (lf 12953460909) (lf 12953460909)) (lf 14564368585) (lf 3440927)) (node (node (lf 2080579607) (lf 7674638242969750470664) (lf 2080579607) (lf 2080579607)) (lf 35738356244511) (lf 1925349) (lf 3408225)) (node (node (lf 123708011454617) (lf 855771900063236116) (lf 123708011454617) (lf 123708011454617)) (lf 44535120453641) (lf 13429788191944845590604) (lf 123154966773776))) (node (node (node (lf 84122371432583) (lf 105564659515436) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416805) (lf 140753864228980) (lf 59926672416805) (lf 59926672416805)) (lf 123709085556881) (lf 9445881521099734106334)) (node (node (lf 113810124955783) (lf 138552290541646) (lf 113810124955783) (lf 113810124955783)) (lf 133053390676114) (lf 1728667) (lf 3195179)) (node (node (lf 84122774184073) (lf 747685508469276684) (lf 84122774184073) (lf 84122774184073)) (lf 140200551866527) (lf 15906709733) (lf 3244397)) (node (node (lf 125355869642884) (lf 828752502127525924) (lf 125355869642884) (lf 125355869642884)) (lf 128107132035209) (lf 17114718443) (lf 9297870665461944008728)))) (node (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 792727003643379754) (lf 57728185999397) (lf 57728185999397)) (lf 130305886871749) (lf 138554908754132)) (node (node (lf 2885804043) (lf 139650862661696) (lf 2885804043) (lf 2885804043)) (node (lf 12819243175) (lf 8560081975002093977638) (lf 12819243175) (lf 12819243175)) (lf 9003002018649834406036) (lf 3293443)) (node (node (lf 114909770817673) (lf 8559919828922833928200) (lf 114909770817673) (lf 114909770817673)) (lf 105565532782744) (lf 16980353229) (lf 3440961)) (node (node (lf 12550660251) (lf 6494019602851450667020) (lf 12550660251) (lf 12550660251)) (lf 17248559281) (lf 16040911047) (lf 3391869))) (node (node (node (lf 13221601413) (lf 123155906297886) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160357) (lf 1044931881311469616) (lf 128105521160357) (lf 128105521160357)) (lf 61028331806735) (lf 17114833147)) (node (node (lf 5167521805) (lf 1736788) (lf 5167521805) (lf 5167521805)) (node (lf 855780697633505422) (lf 1153019372953288752) (lf 855780697633505422) (lf 855780697633505422)) (lf 9076798002143725928598) (lf 3408153)) (node (node (lf 5704425491) (lf 6493992579054663139336) (lf 5704425491) (lf 5704425491)) (lf 12953542829) (lf 9445746397716005191888) (lf 3539279)) (node (node (lf 8191210140627843104918) (lf 747685508603494414) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 117111747289221) (lf 7449960491) (lf 9371630615761105649680))) (node (node (node (lf 13356032135) (lf 102265856147496) (lf 13356032135) (lf 13356032135)) (node (lf 1342130966965346314) (lf 1062953976402378814) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 53331750412305) (lf 17249050861)) (node (node (lf 9961593089371192508422) (lf 9372080998813587701818) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12953460881) (lf 1153051259730493502) (lf 12953460881) (lf 12953460881)) (lf 14564270233) (lf 3178789)) (node (node (lf 10268893331) (lf 7674674271766769500168) (lf 10268893331) (lf 10268893331)) (lf 4228341791) (lf 1990891) (lf 3539297)) (node (node (lf 1008911880453079192) (lf 140748226986004) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 57729259970569) (lf 139104127639757) (lf 9297996761853464100880))) (node (node (node (lf 92918464454789) (lf 139649520484396) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234469) (lf 1153012775078117412) (lf 11611234469) (lf 11611234469)) (lf 1008921229322158224) (lf 9408965512754617893054)) (node (node (lf 26939175854093) (lf 116009483894820) (lf 26939175854093) (lf 26939175854093)) (lf 4228276263) (lf 9224371956932425629850) (lf 3211569)) (node (node (lf 101715094446217) (lf 828750301762093068) (lf 101715094446217) (lf 101715094446217)) (lf 35738356228145) (lf 16443613413) (lf 3211631)) (node (node (lf 126455112851590) (lf 1044925284241702948) (lf 126455112851590) (lf 126455112851590)) (lf 8560262138234951729288) (lf 1990771) (lf 6862963498122637312024))))) (node (node (node (node (node (lf 155653) (lf 109961363914776) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 765703206855852070) (lf 57727112241189) (lf 57727112241189)) (lf 13893214411) (lf 16577880243)) (node (node (lf 110511187435657) (lf 138550008840236) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686285) (lf 8707655926492527198244) (lf 11879686285) (lf 11879686285)) (lf 1990867) (lf 141304291885280)) (node (node (lf 10035244958226898321416) (lf 101165807853624) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4362543145) (lf 6241820749) (lf 3277107)) (node (node (lf 7969714099905612644488) (lf 1062937482385784844) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 175926222979120) (lf 15369543845) (lf 3277173))) (node (node (node (lf 1409392645) (lf 139648178307096) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 936842191719497770) (lf 101716168335525) (lf 101716168335525)) (lf 130306155323533) (lf 139654554599654)) (node (node (lf 10403045515) (lf 138551887888456) (lf 10403045515) (lf 10403045515)) (node (lf 16040468623) (lf 1153022670817132582) (lf 16040468623) (lf 16040468623)) (lf 581655) (lf 3293449)) (node (node (lf 7674638256168252850312) (lf 738678308946083848) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11585104751532957909018) (lf 1843423) (lf 3195205)) (node (node (lf 156136825372692) (lf 8707655913298387664908) (lf 156136825372692) (lf 156136825372692)) (lf 9445602264933327044768) (lf 7047028777) (lf 3359103))) (node (node (node (lf 1006706695) (lf 9297996769550045495326) (lf 1006706695) (lf 1006706695)) (node (lf 6789194545579406164104) (lf 936846589766008882) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 131405532717199) (lf 17114816699)) (node (node (lf 95117487743109) (lf 2064508) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605713) (lf 8707691961886615994416) (lf 35737416605713) (lf 35737416605713)) (lf 5973385241) (lf 3391773)) (node (node (lf 117108257235091) (lf 6494001586253917896712) (lf 117108257235091) (lf 117108257235091)) (lf 138551351525548) (lf 843877) (lf 3490133)) (node (node (lf 106113677910169) (lf 140748226936846) (lf 106113677910169) (lf 106113677910169)) (lf 5302198343) (lf 16846282987) (lf 92368640737296))) (node (node (node (lf 40134926082057) (lf 139649252048936) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131685) (lf 1044949473497514064) (lf 26941055131685) (lf 26941055131685)) (lf 123709085573325) (lf 9445872513900345131228)) (node (node (lf 113809185431687) (lf 9371873840927309676616) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 679963) (lf 3326245)) (node (node (lf 1253401) (lf 8560226073697495678984) (lf 1253401) (lf 1253401)) (lf 106115691405471) (lf 7047258181) (lf 3309923)) (node (node (lf 10773348923201055662084) (lf 1153022669609173012) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 128106595147973) (lf 1067481769849749676) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 882796797167697958) (lf 31338833174537) (lf 31338833174537)) (lf 1679437) (lf 8389566579)) (node (node (lf 7379454313395251101828) (lf 123157785346106) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 8560118002699601379364) (lf 130303739076749) (lf 130303739076749)) (lf 102762974726248130400632900) (lf 3162371)) (node (node (lf 97316511015053) (lf 140749300195376) (lf 97316511015053) (lf 97316511015053)) (lf 466985) (lf 761933) (lf 3359035)) (node (node (lf 7969822190145161560200) (lf 6493992581253686394892) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 17248559295) (lf 7047274535) (lf 3424633))) (node (node (node (lf 4630814725) (lf 6862963501421172195358) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 1098971778305130538) (lf 128104984289447) (lf 128104984289447)) (lf 130306960629901) (lf 206715166064696)) (node (node (lf 13624500363) (lf 138552156323916) (lf 13624500363) (lf 13624500363)) (node (lf 12819193999) (lf 8707655929791062081578) (lf 12819193999) (lf 12819193999)) (lf 2023641) (lf 3162383)) (node (node (lf 10134659219) (lf 828750301493657608) (lf 10134659219) (lf 10134659219)) (lf 12819325083) (lf 1843297) (lf 3342661)) (node (node (lf 1302559) (lf 7010591487311040937996) (lf 1302559) (lf 1302559)) (lf 11953940561512800755716) (lf 1049465172316979368) (lf 3506559))) (node (node (node (lf 9597689991) (lf 9298086841542593069086) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 855785095008075832) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8781650092566125265038) (lf 1711436586065756252)) (node (node (lf 918828891648401546) (lf 9298077849736501100602) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369129474381414416) (lf 8707691962986127622194) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 5973286937) (lf 3522845)) (node (node (lf 116558232961156) (lf 1153012773199069192) (lf 116558232961156) (lf 116558232961156)) (lf 16913006764) (lf 942187) (lf 3391835)) (node (node (lf 123708011454623) (lf 765699907515662356) (lf 123708011454623) (lf 123708011454623)) (lf 1035941177416278150) (lf 15772246187) (lf 102264245534736))) (node (node (node (lf 79791760605869319544422404) (lf 123156577386536) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 140753058922600) (lf 59926403964965) (lf 59926403964965)) (lf 123709085573265) (lf 1720444884026638398)) (node (node (lf 10671480971) (lf 9298167931624653324364) (lf 10671480971) (lf 10671480971)) (lf 16241868979) (lf 1810635) (lf 3309863)) (node (node (lf 10330573028832560988180) (lf 1153035862943596552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 140200686117023) (lf 7315693605) (lf 3309929)) (node (node (lf 125355869667493) (lf 765702107344224292) (lf 125355869667493) (lf 125355869667493)) (lf 128107668906181) (lf 1957999) (lf 9372080975723843518480)))) (node (node (node (node (lf 1204359) (lf 7379535382582227583000) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 1071947981517602854) (lf 26940786647049) (lf 26940786647049)) (lf 100344237589254090412032012) (lf 13724936101522781798484)) (node (node (lf 1138699) (lf 116561118134336) (lf 1138699) (lf 1138699)) (node (lf 12819243179) (lf 1153051257985663012) (lf 12819243179) (lf 12819243179)) (lf 134704470204565) (lf 3252619)) (node (node (lf 97317584773261) (lf 6124949611188743929864) (lf 97317584773261) (lf 97317584773261)) (lf 12886417576) (lf 16980386013) (lf 3350935)) (node (node (lf 3959676955) (lf 6494001588452941152268) (lf 3959676955) (lf 3959676955)) (lf 12953526433) (lf 16577798375) (lf 3187075))) (node (node (node (lf 13221568645) (lf 109961766567966) (lf 13221568645) (lf 13221568645)) (node (lf 97318121808009) (lf 855780696961564720) (lf 97318121808009) (lf 97318121808009)) (lf 8707854109071898132620) (lf 8523833459)) (node (node (lf 3020005387) (lf 138552290541646) (lf 3020005387) (lf 3020005387)) (node (lf 16040583335) (lf 1153022671085568042) (lf 16040583335) (lf 16040583335)) (lf 2023623) (lf 3522833)) (node (node (lf 12013756563) (lf 1098966279136378888) (lf 12013756563) (lf 12013756563)) (lf 12550758555) (lf 1585320401457348688) (lf 3359055)) (node (node (lf 105014166282383) (lf 1153051256375050252) (lf 105014166282383) (lf 105014166282383)) (lf 112713432342661) (lf 1925227) (lf 7822104113566684741648))) (node (node (node (lf 11208351879) (lf 9372080983420424912926) (lf 11208351879) (lf 11208351879)) (node (lf 1342130966965354539) (lf 1098979474886524984) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 53331750412365) (lf 16980599029)) (node (node (lf 17043571204103) (lf 123157785346106) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879686289) (lf 1153035866164822072) (lf 11879686289) (lf 11879686289)) (lf 14564368537) (lf 3473695)) (node (node (lf 204823) (lf 8560081958509419560968) (lf 204823) (lf 204823)) (lf 4362592287) (lf 1990885) (lf 3440993)) (node (node (lf 123708011454609) (lf 1044923084413141012) (lf 123708011454609) (lf 123708011454609)) (lf 57729259986953) (lf 13429788191944845590572) (lf 1179664))) (node (node (node (lf 92919001325703) (lf 112161729380396) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416781) (lf 6494001601647080685604) (lf 59926672416781) (lf 59926672416781)) (lf 123709085524113) (lf 9445881521099733975230)) (node (node (lf 13892837519) (lf 139654889193596) (lf 13892837519) (lf 13892837519)) (lf 4228325427) (lf 2056395) (lf 3244331)) (node (node (lf 101715094462613) (lf 765699906978791436) (lf 101715094462613) (lf 101715094462613)) (lf 17114325151) (lf 16443580645) (lf 3309933)) (node (node (lf 1368103) (lf 855774099891798052) (lf 1368103) (lf 1368103)) (lf 8560262142083443769540) (lf 17114718439) (lf 92369177608216)))) (node (node (node (node (lf 872488965) (lf 7822320290746845429784) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 801734202898137130) (lf 57727112224777) (lf 57727112224777)) (lf 112713566560397) (lf 134706416615636)) (node (node (lf 9597722763) (lf 112163608428616) (lf 9597722763) (lf 9597722763)) (node (lf 11879637135) (lf 1153018272770555942) (lf 11879637135) (lf 11879637135)) (lf 9002984002601856041108) (lf 3326211)) (node (node (lf 114910844690577) (lf 1152998479547695112) (lf 114910844690577) (lf 114910844690577)) (lf 105565532782744) (lf 794719) (lf 3506497)) (node (node (lf 12550627467) (lf 6789167508031340363788) (lf 12550627467) (lf 12550627467)) (lf 17248559265) (lf 16040911015) (lf 3416479))) (node (node (node (lf 11074183301) (lf 1294366) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 1062946279820984368) (lf 128104447385737) (lf 128104447385737)) (lf 100949364644900102929465414) (lf 16980599019)) (node (node (lf 5167751181) (lf 139652204838996) (lf 5167751181) (lf 5167751181)) (node (lf 1071961176731369638) (lf 7010591507102250238000) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1777753) (lf 3424537)) (node (node (lf 1677893637) (lf 6789140484234552836104) (lf 1677893637) (lf 1677893637)) (lf 16980123835) (lf 8302034753247350751392) (lf 3244369)) (node (node (lf 8191210140627843104910) (lf 765699907113009166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1026932878649892996) (lf 16040960235) (lf 86871082516496))) (node (node (node (lf 1122313) (lf 112161460944936) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 140750240350270) (lf 12550774955) (lf 12550774955)) (lf 44535388905489) (lf 17249050845)) (node (node (lf 87420906365067) (lf 109964048269376) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751766697) (lf 1153055657777070142) (lf 106114751766697) (lf 106114751766697)) (lf 1007709) (lf 3195173)) (node (node (lf 10671562903) (lf 1153022668803866632) (lf 10671562903) (lf 10671562903)) (lf 8523341883) (lf 133056612319460) (lf 3162467)) (node (node (lf 1008911880453030032) (lf 6789194534027151147028) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 57729796874249) (lf 130307900154029) (lf 105562780467216))) (node (node (node (lf 92919001325701) (lf 8264979109117012951084) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611234445) (lf 6494019616045590200356) (lf 11611234445) (lf 11611234445)) (lf 1008921229187940496) (lf 141304359002337)) (node (node (lf 26939175854089) (lf 122606553661476) (lf 26939175854089) (lf 26939175854089)) (lf 1396149973103820822) (lf 6510321749) (lf 3244337)) (node (node (lf 119307280490633) (lf 855771899526365196) (lf 119307280490633) (lf 119307280490633)) (lf 1441187619047669808) (lf 15906676933) (lf 3285391)) (node (node (lf 1384489) (lf 1062939682751217700) (lf 1384489) (lf 1384489)) (lf 8560262142083443769480) (lf 7852679219) (lf 94568200896536))))) (node (node (node (node (node (lf 90119) (lf 112160387203096) (lf 90119) (lf 90119)) (node (lf 31339370061863) (lf 792724804620124198) (lf 31339370061863) (lf 31339370061863)) (lf 15772262603) (lf 16846315699)) (node (node (lf 110512261243017) (lf 105565599039546) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906250925) (lf 1153018272636338212) (lf 15906250925) (lf 15906250925)) (lf 1728659) (lf 141304291885248)) (node (node (lf 82209907429028706310520840) (lf 104464342736958) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4362543129) (lf 8389369941) (lf 3359031)) (node (node (lf 7969822190145161576596) (lf 1098966279404814348) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12953575609) (lf 1892455) (lf 3252619))) (node (node (node (lf 2483134469) (lf 9372080980121890029592) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 1044928582776586282) (lf 92919941079177) (lf 92919941079177)) (lf 130306960629957) (lf 7852597305)) (node (node (lf 11476787339) (lf 139651399532616) (lf 11476787339) (lf 11476787339)) (node (lf 12819194023) (lf 1153025969352065062) (lf 12819194023) (lf 12819194023)) (lf 12617996333166321254422) (lf 3326217)) (node (node (lf 7674638256168252833928) (lf 747685508200841224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11585104751532957843482) (lf 1827023) (lf 3227973)) (node (node (lf 156136825372684) (lf 1153018271025725452) (lf 156136825372684) (lf 156136825372684)) (lf 1613893) (lf 13282128667113555558440) (lf 3383707))) (node (node (node (lf 2617319431) (lf 105563719991326) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034123428) (lf 1044932980823097394) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 131405532684431) (lf 16846315707)) (node (node (lf 112711552868493) (lf 2080894) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132547092496) (lf 1153022671488221232) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 794713) (lf 3440925)) (node (node (lf 117108257235077) (lf 6789149491433807593480) (lf 117108257235077) (lf 117108257235077)) (lf 16913006778) (lf 876645) (lf 3359063)) (node (node (lf 123705863954585) (lf 1153022669206519822) (lf 123705863954585) (lf 123705863954585)) (lf 13893181639) (lf 16040943819) (lf 94567664025616))) (node (node (node (lf 79790579942186610048679940) (lf 7822320299542938452008) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 140751448309840) (lf 26941055131661) (lf 26941055131661)) (lf 114912858316945) (lf 2089087)) (node (node (lf 10671497359) (lf 138551887888456) (lf 10671497359) (lf 10671497359)) (lf 7718002739) (lf 614427) (lf 3162407)) (node (node (lf 31337759285257) (lf 8707800026287440527368) (lf 31337759285257) (lf 31337759285257)) (lf 140200686117051) (lf 7047258149) (lf 3342691)) (node (node (lf 1315106069458231300) (lf 1153025968144105492) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 128107132035271) (lf 1135037413930401964) (lf 9298167898639304491024)))) (node (node (node (node (lf 1138821) (lf 1245208) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 936839992696242214) (lf 57728185999399) (lf 57728185999399)) (lf 59928820162629) (lf 8389566565)) (node (node (lf 7379454317793297612932) (lf 1523770) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906218125) (lf 1153022670682914852) (lf 15906218125) (lf 15906218125)) (lf 102762089264516544363790356) (lf 3187075)) (node (node (lf 114908697059465) (lf 140751649833016) (lf 114908697059465) (lf 114908697059465)) (lf 466969) (lf 1024093) (lf 3391803)) (node (node (lf 1269787) (lf 6789140486433576091660) (lf 1269787) (lf 1269787)) (lf 106115691389105) (lf 7449927719) (lf 3449251))) (node (node (node (lf 9463472261) (lf 94568603549726) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 140748898172970) (lf 101716168335497) (lf 101716168335497)) (lf 8707854109071898132676) (lf 2056315)) (node (node (lf 7453250302387237781643) (lf 139651667968076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583339) (lf 6789203553321033809962) (lf 16040583339) (lf 16040583339)) (lf 1777815) (lf 3293455)) (node (node (lf 10403094675) (lf 936836692550746120) (lf 10403094675) (lf 10403094675)) (lf 12550824107) (lf 12986944728738600517712) (lf 3424585)) (node (node (lf 10551960965571011592206) (lf 8707691942095406694412) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 11953940565910847266820) (lf 1049465172316979368) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 123155906297886) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 882806692772347960) (lf 1400875) (lf 1400875)) (lf 8781650092016033906830) (lf 1711436586065690716)) (node (node (lf 918828891447050372) (lf 8265069188806141919290) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369129474381381648) (lf 1153025970157371442) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 729113) (lf 3359007)) (node (node (lf 116558434312324) (lf 7674611221371986198536) (lf 116558434312324) (lf 116558434312324)) (lf 1564735) (lf 1594336947366314084) (lf 3318163)) (node (node (lf 106113677861009) (lf 792721505279934484) (lf 106113677861009) (lf 106113677861009)) (lf 1646665) (lf 1941613) (lf 109960827043856))) (node (node (node (lf 79791760605869320014209030) (lf 138549740404776) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403964941) (lf 1099008062188847212) (lf 59926403964941) (lf 59926403964941)) (lf 123709085556937) (lf 141304358985975)) (node (node (lf 113810124955787) (lf 139651667968076) (lf 113810124955787) (lf 113810124955787)) (lf 16241811602) (lf 2056413) (lf 3326247)) (node (node (lf 10330573028832560988168) (lf 720657313635139596) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12819325087) (lf 7852564549) (lf 3342697)) (node (node (lf 1026915284316102788) (lf 792723705108496420) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 128106595131529) (lf 1648386740300103782) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 7527109335172172431384) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 1098969579281874982) (lf 57727649128485) (lf 57727649128485)) (lf 114912724082885) (lf 139104664461525)) (node (node (lf 1006739467) (lf 123158187999296) (lf 1006739467) (lf 1006739467)) (node (lf 11879669903) (lf 1153014974235623462) (lf 11879669903) (lf 11879669903)) (lf 9003002018649834406084) (lf 3260675)) (node (node (lf 114909770817677) (lf 6493884492663606050824) (lf 114909770817677) (lf 114909770817677)) (lf 12886417560) (lf 14832804045) (lf 3375425)) (node (node (lf 10671579283) (lf 6789149493632830849036) (lf 10671579283) (lf 10671579283)) (lf 17248559289) (lf 15638257863) (lf 3219847))) (node (node (node (lf 10000375941) (lf 112160789856286) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289445) (lf 882802294725836848) (lf 128104984289445) (lf 128104984289445)) (lf 8707854107422429315212) (lf 8523833451)) (node (node (lf 5167489035) (lf 139651802185806) (lf 5167489035) (lf 5167489035)) (node (lf 16040386703) (lf 1153025969620500522) (lf 16040386703) (lf 16040386703)) (lf 1630359) (lf 3277077)) (node (node (lf 1220629) (lf 140748226887688) (lf 1220629) (lf 1220629)) (lf 16845856939) (lf 1585320401457315920) (lf 3440975)) (node (node (lf 87421577519247) (lf 720657313769357326) (lf 87421577519247) (lf 87421577519247)) (lf 117111478853765) (lf 7449976939) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 94569274638376) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966025822218) (lf 140749837697080) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 44535523155985) (lf 16980599021)) (node (node (lf 43432789811215) (lf 138550948364346) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953460905) (lf 1153051259327840312) (lf 12953460905) (lf 12953460905)) (lf 15101272265) (lf 3490079)) (node (node (lf 253975) (lf 1153018270757289992) (lf 253975) (lf 253975)) (lf 8523358271) (lf 1925351) (lf 3490145)) (node (node (lf 864779649745617040) (lf 1062937482922655764) (lf 864779649745617040) (lf 864779649745617040)) (lf 57729796874309) (lf 13429720636300764741676) (lf 138548129792016))) (node (node (node (lf 110511187370119) (lf 123156845821996) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 6789149506826970382372) (lf 59926403915789) (lf 59926403915789)) (lf 941365585509941392) (lf 9445881521099197104318)) (node (node (lf 1187857) (lf 950373879711924232) (lf 1187857) (lf 1187857)) (lf 3825623079) (lf 1663131) (lf 3326251)) (node (node (lf 101715094462601) (lf 792721504743063564) (lf 101715094462601) (lf 101715094462601)) (lf 1144019871287689374) (lf 15638241477) (lf 3342701)) (node (node (lf 6912532487) (lf 882795697656070180) (lf 6912532487) (lf 6912532487)) (lf 7969930299079227113608) (lf 17114718415) (lf 7822176175558769311768)))) (node (node (node (node (lf 1409359877) (lf 112160387203096) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 828755800662409258) (lf 57728186064937) (lf 57728186064937)) (lf 130305886871693) (lf 138554908639444)) (node (node (lf 10403029131) (lf 116561655005256) (lf 10403029131) (lf 10403029131)) (node (lf 16040468647) (lf 1153019372282200102) (lf 16040468647) (lf 16040468647)) (lf 9003002017000365523092) (lf 3350935)) (node (node (lf 6493974569610265067656) (lf 720654014831771656) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1531963) (lf 778319) (lf 3522881)) (node (node (lf 837756402512576650) (lf 8707628891700623392780) (lf 837756402512576650) (lf 837756402512576650)) (lf 141300197695665) (lf 16577781927) (lf 3441021))) (node (node (node (lf 13221666949) (lf 138549069316126) (lf 13221666949) (lf 13221666949)) (node (lf 101716705222793) (lf 1098975076840013872) (lf 101716705222793) (lf 101716705222793)) (lf 100948774286038799349235726) (lf 16980598971)) (node (node (lf 81000834017446539126980612) (lf 1835104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176731336846) (lf 7231952435987167510576) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 6510288981) (lf 3490073)) (node (node (lf 5704458261) (lf 7674584199774221926408) (lf 5704458261) (lf 5704458261)) (lf 16980074669) (lf 9445746397716005191840) (lf 3375445)) (node (node (lf 8191210140627843072142) (lf 792721504877281294) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1026937276696404100) (lf 16846266603) (lf 86871082516496))) (node (node (node (lf 22541666230281) (lf 116559507521576) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550758539) (lf 1044942876427747396) (lf 12550758539) (lf 12550758539)) (lf 53331750395921) (lf 16980549869)) (node (node (lf 9731956875) (lf 113262583201856) (lf 9731956875) (lf 9731956875)) (node (lf 106114751766673) (lf 1153055660595642472) (lf 106114751766673) (lf 106114751766673)) (lf 761883) (lf 3227941)) (node (node (lf 10268893319) (lf 7674701293364533772296) (lf 10268893319) (lf 10268893319)) (lf 69823216705567) (lf 1876069) (lf 3195235)) (node (node (lf 1351717) (lf 1153018271562596372) (lf 1351717) (lf 1351717)) (lf 99135164195684672269221896) (lf 139104127590605) (lf 7822320286348798918672))) (node (node (node (lf 110511187370117) (lf 105564659515436) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218155) (lf 8707628904894762926116) (lf 15906218155) (lf 15906218155)) (lf 696403) (lf 141304359002305)) (node (node (lf 44531361898505) (lf 116009886548010) (lf 44531361898505) (lf 44531361898505)) (lf 1396146674166186006) (lf 6510321741) (lf 3162419)) (node (node (lf 119309428007061) (lf 882793497290637324) (lf 119309428007061) (lf 119309428007061)) (lf 175926223028280) (lf 15906676901) (lf 3342703)) (node (node (lf 26940786663461) (lf 1071946882005975076) (lf 26940786663461) (lf 26940786663461)) (lf 8560262142083443753096) (lf 16577896691) (lf 9371720692151699734552))))) (node (node (node (node (node (lf 155659) (lf 113259898847256) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 801732003874881574) (lf 26940786663433) (lf 26940786663433)) (lf 13758980235) (lf 9224480056519836713138)) (node (node (lf 6198790635083801870468) (lf 109963645616186) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611185293) (lf 6789203550022498926628) (lf 11611185293) (lf 11611185293)) (lf 1744981) (lf 1157564759124213952)) (node (node (lf 10035389090457605750796) (lf 129756533358700) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 532537) (lf 761941) (lf 3408183)) (node (node (lf 7969822186296669536392) (lf 140748226920460) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12953575601) (lf 7449944167) (lf 3375481))) (node (node (node (lf 2483200005) (lf 92369580261406) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222823) (lf 1062942981286101034) (lf 101716705222823) (lf 101716705222823)) (lf 121509793800333) (lf 206715971502168)) (node (node (lf 13624270987) (lf 123158993305676) (lf 13624270987) (lf 13624270987)) (node (lf 11476983951) (lf 1153051258119880742) (lf 11476983951) (lf 11476983951)) (lf 1777875) (lf 3178765)) (node (node (lf 1204243) (lf 765699906710355976) (lf 1204243) (lf 1204243)) (lf 12819325107) (lf 2089183) (lf 3260741)) (node (node (lf 1279072873453092876) (lf 6789203536828359393292) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 46734412161093) (lf 128108541542600) (lf 3408255))) (node (node (node (lf 4764803079) (lf 9298059819944828796958) (lf 4764803079) (lf 4764803079)) (node (lf 8560081976655523119240) (lf 1062947379332612146) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8191291231262545068174) (lf 9372081034555501134010)) (node (node (lf 774698310208405636) (lf 139654889193596) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369129474381414440) (lf 1153025970023153712) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 6510288921) (lf 3473693)) (node (node (lf 83572884127876) (lf 7674593206973476683784) (lf 83572884127876) (lf 83572884127876)) (lf 138551351525548) (lf 876647) (lf 3424599)) (node (node (lf 106113677910161) (lf 738678309751390228) (lf 106113677910161) (lf 106113677910161)) (lf 15503794375) (lf 16040943787) (lf 6862963493724590800912))) (node (node (node (lf 79791760533807327459983364) (lf 112161460944936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926672416811) (lf 1062977066146562152) (lf 59926672416811) (lf 59926672416811)) (lf 123709085573321) (lf 1720444884832075870)) (node (node (lf 113810124972175) (lf 9372081006510169096264) (lf 113810124972175) (lf 113810124972175)) (lf 1378164162030886930) (lf 1007643) (lf 3211559)) (node (node (lf 10330428896601853558792) (lf 8781587002582412951560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12953575583) (lf 7852630117) (lf 3178857)) (node (node (lf 1315106069726666756) (lf 1153055654958497812) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 128106595147913) (lf 9298226494919463764140) (lf 138548129792016)))) (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1044926383753330726) (lf 57727112241161) (lf 57727112241161)) (lf 44535388872717) (lf 8389566549)) (node (node (lf 7379454317793767399558) (lf 138550948364346) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8707655931444491223180) (lf 1153025969217847332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 102762974726248130400632852) (lf 3219847)) (node (node (lf 97316510998665) (lf 140752455139384) (lf 97316510998665) (lf 97316510998665)) (lf 4362543129) (lf 15101305045) (lf 3440955)) (node (node (lf 253979) (lf 8707601870102859120652) (lf 253979) (lf 253979)) (lf 141300197744825) (lf 6912794663) (lf 3506553))) (node (node (node (lf 10000343173) (lf 102265185058846) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 801737501433020464) (lf 128105521160359) (lf 128105521160359)) (lf 8117504253868195217548) (lf 8523849851)) (node (node (lf 1155085) (lf 123159127523406) (lf 1155085) (lf 1155085)) (node (lf 16040419471) (lf 1153019372550635562) (lf 16040419471) (lf 16040419471)) (lf 2023635) (lf 3326223)) (node (node (lf 12013707411) (lf 1044923083607834632) (lf 12013707411) (lf 12013707411)) (lf 12550824091) (lf 12986944728738600517712) (lf 3391821)) (node (node (lf 10551960982613777399830) (lf 1153022669072302092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 11953940565911115702276) (lf 128108541313192) (lf 6862873421732043227152))) (node (node (node (lf 11208302727) (lf 138549069316126) (lf 11208302727) (lf 11208302727)) (node (lf 58827831861259) (lf 1044936279357980728) (lf 58827831861259) (lf 58827831861259)) (lf 1712209) (lf 1711436585663037532)) (node (node (lf 918828891648401540) (lf 9298086856935755857978) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686313) (lf 8707718987882426777656) (lf 11879686313) (lf 11879686313)) (lf 15101272277) (lf 3408159)) (node (node (lf 1237015) (lf 6789194527430081380360) (lf 1237015) (lf 1237015)) (lf 4362592315) (lf 1892581) (lf 3375457)) (node (node (lf 123705863905425) (lf 828750302298963988) (lf 123705863905425) (lf 123705863905425)) (lf 57729259987013) (lf 68726792233005) (lf 112159850332176))) (node (node (node (lf 79791760605869320014209028) (lf 102266124582956) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941055082509) (lf 140753327358060) (lf 26941055082509) (lf 26941055082509)) (lf 114912724066449) (lf 141304358953199)) (node (node (lf 10671480967) (lf 9372081008709192351820) (lf 10671480967) (lf 10671480967)) (lf 133053390676114) (lf 1810587) (lf 3162411)) (node (node (lf 10330573028832560971784) (lf 738678309214519308) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 17114325179) (lf 7852564517) (lf 3178861)) (node (node (lf 125355601207428) (lf 801730904363253796) (lf 125355601207428) (lf 125355601207428)) (lf 128107668971721) (lf 1648378493627318350) (lf 86871619387416)))) (node (node (node (node (lf 80273610948740) (lf 7822257240352062128152) (lf 80273610948740) (lf 80273610948740)) (node (lf 31338833158153) (lf 140748629737510) (lf 31338833158153) (lf 31338833158153)) (lf 114912724082829) (lf 138554908754148)) (node (node (lf 2885787659) (lf 1572928) (lf 2885787659) (lf 2885787659)) (node (lf 16040468651) (lf 6789194543922755797030) (lf 16040468651) (lf 16040468651)) (lf 8117540287063797563540) (lf 3285391)) (node (node (lf 114910844559501) (lf 7674476113383164837896) (lf 114910844559501) (lf 114910844559501)) (lf 12416516248) (lf 16980353237) (lf 3408193)) (node (node (lf 10671579275) (lf 8560036924712169029644) (lf 10671579275) (lf 10671579275)) (lf 12953460897) (lf 15638257831) (lf 3375485))) (node (node (node (lf 11074117765) (lf 116558836432926) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 936845490254381104) (lf 101716168319113) (lf 101716168319113)) (lf 8707854109071898083468) (lf 8523833403)) (node (node (lf 3020038157) (lf 123159530176596) (lf 3020038157) (lf 3020038157)) (node (lf 16040583311) (lf 6789203556619568693296) (lf 16040583311) (lf 16040583311)) (lf 2023575) (lf 3375385)) (node (node (lf 1677893651) (lf 6125057697579801018376) (lf 1677893651) (lf 1677893651)) (lf 9224227823600260169882) (lf 141302345375905) (lf 3457359)) (node (node (lf 8191075032088930599054) (lf 738678309348737038) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 125908377247941) (lf 7315742763) (lf 9297843639466133225488))) (node (node (node (lf 11208417415) (lf 94569274638376) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380184383498) (lf 936853186835775550) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 44535523123217) (lf 17249050869)) (node (node (lf 9961376916589078724614) (lf 139650460008506) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879653521) (lf 1153049060707205182) (lf 11879653521) (lf 11879653521)) (lf 15101272217) (lf 3522847)) (node (node (lf 188423) (lf 7674647250169005228040) (lf 188423) (lf 188423)) (lf 69823350956063) (lf 1990887) (lf 3514795)) (node (node (lf 1008894837821472912) (lf 1098966279941685268) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 44535120437257) (lf 110016824868412175078228012) (lf 139647641436176))) (node (node (node (lf 84122371432581) (lf 1409068) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686315) (lf 8560036937906308562980) (lf 11879686315) (lf 11879686315)) (lf 1008921229322190992) (lf 9445881518900173848766)) (node (node (lf 9346855575561) (lf 1004417075240370184) (lf 9346855575561) (lf 9346855575561)) (lf 4228325415) (lf 2056347) (lf 3178801)) (node (node (lf 88520954912905) (lf 801728703997820940) (lf 88520954912905) (lf 88520954912905)) (lf 1581121) (lf 15638241445) (lf 3162479)) (node (node (lf 1324114368224616454) (lf 936838893184614436) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 8560226109437932765320) (lf 1144045712696983758) (lf 94568200896536)))) (node (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 855777398426681386) (lf 57727649128457) (lf 57727649128457)) (lf 114912724033677) (lf 17114783987)) (node (node (lf 11476770955) (lf 123158724870216) (lf 11476770955) (lf 11476770955)) (node (lf 12819243151) (lf 8560118003799113007142) (lf 12819243151) (lf 12819243151)) (lf 729171) (lf 3547567)) (node (node (lf 7674638247921714299016) (lf 7674485120582419595272) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34638576115755) (lf 1040479) (lf 3547567)) (node (node (lf 156132396138508) (lf 6789194529629104635916) (lf 156132396138508) (lf 156132396138508)) (lf 141300197695649) (lf 15503777959) (lf 3506557))) (node (node (node (lf 13221798021) (lf 139648580960286) (lf 13221798021) (lf 13221798021)) (node (lf 128105521225897) (lf 140749300826160) (lf 128105521225897) (lf 128105521225897)) (lf 100949364644900102929465358) (lf 17114816755)) (node (node (lf 95117487743115) (lf 138553498501216) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 7674674293757002055728) (lf 1450033) (lf 1450033)) (lf 5973385289) (lf 3522841)) (node (node (lf 5704425477) (lf 8560027915313891016712) (lf 5704425477) (lf 5704425477)) (lf 16980123821) (lf 9445746397716005126304) (lf 3391829)) (node (node (lf 8191210140077751713934) (lf 828750301896310798) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1026937276964839556) (lf 15906726091) (lf 92368640737296))) (node (node (node (lf 40133852274697) (lf 123156577386536) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578930204810) (lf 1062957274937262148) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 53331750363153) (lf 16980549853)) (node (node (lf 87420906365063) (lf 112163608428616) (lf 87420906365063) (lf 87420906365063)) (lf 106114751733905) (lf 680011) (lf 3260709)) (node (node (lf 10671546515) (lf 1153025967338799112) (lf 10671546515) (lf 10671546515)) (lf 8523341855) (lf 7315726437) (lf 3228003)) (node (node (lf 1315075283132653572) (lf 7010591491709087449108) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 99135754527527676485877768) (lf 130307497500845) (lf 9371864802941729341456))) (node (node (node (lf 110512261111941) (lf 116559775957036) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739125901) (lf 6789194542823244169252) (lf 130303739125901) (lf 130303739125901)) (lf 942163) (lf 141304358772929)) (node (node (lf 26939175837705) (lf 122606956314666) (lf 26939175837705) (lf 26939175837705)) (lf 1396149973103722518) (lf 8389402717) (lf 3195187)) (node (node (lf 119309428007049) (lf 936836692819181580) (lf 119309428007049) (lf 119309428007049)) (lf 175926223028272) (lf 16443547845) (lf 3482023)) (node (node (lf 31338833174565) (lf 1098968479770247204) (lf 31338833174565) (lf 31338833174565)) (lf 1663051) (lf 16846332147) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p18848 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa244b185970db2008c49e802503ce077c2ae842583f616a21bac5730b510a2636c8023127a00942b281e303f6085410c8951050f25641c88312849f01640fc41f5856a247a011c431049e008c111895916c6253421281fb16462544144828712ca245c2db809704aa1bbc34686f7058e0b241bc80f9168e2572011c24f086207ec2128b63129a251c011823912c6162c0fa81b30d1a1dbc3b38289050e259448b855f16a616942ea8961079a102c599424f884a21da0facb63129a16cc2db89650afa07d44b586590bc109261ca896a83eb2d8c59f894c8047251c4ac843712b2251c5968023163906ce37286ef023f07dc00282548047008c5b18947129a109421881fb023e259c2dc81f503ee2c6c002891f04aa1bbc378868d0d1e1bdc3bc824906ee24b419381b306ea19942f6424988622c8c21281fb058e25420facb63129a259c2dc84250dce1a3c378824904a9047e5b1894d023e2ce40fa824f169107d65b1894d16da047e2188023128e07ec378868f0dce2c6c3ba402392b22d8c4a3894d0a8e16344b3811f05ea07d417b895712ba2d2437986930d220a1c3b28917024e04bc04b8009004624825a4cb63129a10945b84249812e2d2208fc9470b1a259c4ac8249006e047c15b8b2c849310c4591824896e3095404c8774849309245b7c57703e12db62128b3f04a92d9637986e916351d96144896508622d8c4a3894d084a0ba4176831d064e17e4300895d12d2159c3b2858b12c608e45b24b6b8b72259a5b4c68b00112d9e07c82c4823f245c2128b2312a2247c08f80f90f892d9617b895896ab0bdc024895d16aa07da5b1c42504f221da5afc11f01f21f4a5a2c1f705f201244ae82ab123d10962188b2312a2098421285510afa25941398267122e253404f825f168a0ca44ab895d16be25641118b6096bf2c8c4a884250afa2594133894d0aa209841398917013e097c5a28b5f12ad2d562c68b54884b0984212801903e12d7e17982f512ba0a944a3442584c22c8c4a8842512ca09cc5af442584c210945afc917167b00dc0f8456d8cc2195404e44458ada12241d7442584c22b844908b2312a209944a685c1084a25a432e81f1088a2cf412f895706522d7c4ae4b6185f2251a5afc34b125a0e4c5aec2f312b110961308b2312a209944a685c116ba07c220cc425083213e25aecb2312a209944a68261001a00fc59e825f12c2255c18e856d091217ec09482e70dfa1a3439080bb075d10c6218826103d610c459189510afa25941398b5b122d2d663c986fc8d3f1a7c35f4b55855a259a5a3c2b1123d1c9e02c84b88d2f04a439386970d6a0c340a0443196aa25a45a389610ada2d642be896516b6245c218841110e609e45a9894c96b700dc14381e896a716dc5a94b5996aa25a45a389610ada07ac0f78279050e0a2400c803b129a245c4b28921012e16dc208848904aa0ebc37787930e412d562c08b5504f207aa5abc7950df12d562c081eb129a0a244b285b7050e2d1c48b8961012e10442b48b5096a7025c2088b518baa1dbc5a7c68d0dde09525a6c9670eeb0adc48f469d8d3a1dd25a5c7930dc9095e597825696930a1c48b4b47807e160c0f746e98d261ba23b2cb410b6e1bd42ccc54d0d3a1d92222c26116462544006809f03e2245c2be827312c9015602a84450b320f2a5a2c26716870cb44a64b418b6e094a59fc5b7051225922dfc2f7128d16f62de85bf09f12ce61308b231672254259ec037122e0034591895104e6259459dc32d16612ce659c8253122e16dc14589649673025c1328250966f18042c081f1001e0bb2592c7950de12c8e591822105022c844b081eb164a07a259ac29112992cb617b895c8e071a5c3814b23928e0a045918959165a255c17b8b1d12b92cce01f858307750ef62c183bc9663170412f4b2f8f261bba596c28116460bd44ac4b2b8dce1bfe3ca86fe9653145c1a54113822624b221bc2f512ad10c621b84eb08611aa63a686a88e4b1e143924b278c020bba591c2311642258459181eb164b00ec4908037122e006400785530aba15dc2be858112c625944b4841109120ebc39087250d1a1a4c377875b0ee22c944a685b7012e09b412b85d7063a19241a44b25852e259c2da85870a9a17ec1768956964708c40f44b21807e160c0f64b1f8f0a1b722e5c56b004e079a055c5cb0156097a58ec32705d20bac007855303e117a628784cf0a750a3614685e58bca15442f44b1b809207da58cc7a50d992c5e2bd8662962b1294368878d0e8d2c4e300861a962301142c581f6961f1e2c3c687188b63148c26a84730a7516be2d8854f0b5d24fe2918481099e12e21f5c20903fa24fa1f1c3eb07c612e21fec197002d0fde1fe84a907ed2c36249857f077d170e2e285c309f12c2e26c818896131d44583c79b0e7d2c160d087410f1a1b12581c6c316031e6c3a844138802104a57fc9f5046228d257ec96f046225d257dc6430ce92be6291846d0a2214e257bc6cd0f4a1ada57ac66915e71b543ab87aa831706441914181831612b40c04af1866602a412f45ef8b0e16e42f74aef8ae6169a2ecc5d90bba156a576c521031e2b9a575c19903712ba6266830d0c512b9e1a98ae295cb146c25e84fb0a612b8e0aa81ae8a5b13f422e84128143131c296409d813a028427c4ae1807607c256fc12f05d9) (ReplayFast.packedGroup 6 0xde4011893d042205f408941f58b82027c13f825e82672d5c36d41318cba15e42f34113800a2564011893d019e25441088254815302a427c40cf819e0a0c08983870681044e19380cf826604c434989170506008c49e88f511ee0cb4198832f129a09ac4b2841d0226032e065800d019d04c60fa8283026200144ac887106062152098c95d000a256409885be84ab008c49e81e103be15bc1448968826307ec12a894d02660c74011893d0456258c2b2829d12ce16e4098825284ab0cb409941f5925a0e844b54133850604cc4b281f512d509462b88597045616a20fac3990cb20d1a099c133004624f42b585cd050600144ac81ff128e0a6c48f81f5052225342db809904aa1bcc3c286dd03ce172c00c802b12422584097825105de052c1a083490c0a12441cc866283eb008c49e826b166904ce2a18023127a15ac4ae800512b2078436c87930dde04cc4a685b705ee251c14d81f5123d04ce002813312b1150e011893d000a25641358133129910ae2bf86168833259c48f82878b7207d2141c287128e09dc4a6829905050a1e13b894d04c200144ac8023127a07fc141829f123e095e024828703ee150c2a381e104ae07d2143c6e50dce1e4c3ca86d90de207842a281f485070984142828312ca0a1c48b4251825e2c9a0fac09904a905ce287849882670a441498b2d128d00160b98023127a09444b2800504d62d0a002c023127a04cc20c89690ade05cc18e80050856245c01281f488570014141813302e60014011893d11ea23dc34580190056009c4b0892115be181419783910696052c28b841b89f2027420d80cc84af2cbc36c425182e6095c1978250883318041764257866205ca128c13302e60c740028023127a23d447b842b0816106420e8961122e00ac3478693065a0c9c1c8828505da0d2c4a685570ab2180c330865909f219cc128840301ea17dc05e89670d4e16e412b46b58e9a1ca2349c023127a09a45a1468f812e02544a68295123d10ae002828508550946011893d05c207ec11f896304a215943798b1f03c510ae09982ed0aa615642f1413382e6008c49e88f511ee005400781330d1e09841968331129a09a4135891712ca033420ec41d085613e2347c023127a04bc49080270d1705cc18e80050d1e07d619681f51299175e0fd831283eb008c49e81e70db21e4c377825304a216e404c89670546247a0b9c005004624f40fa82eb05d2154c2fc8601001e04bc4b489210ade009c0f386dd0dbe1e143bd87710f060e441a0834504ee0a14324894d12ca184c2db84870912175c0b98960850f16dc04b8b4f050d0f2620d84f883eb00141308391068105ce20583be81a70f2400b405989120eb2002c951004624f400281fd128e07ec10a89630b2e07e402b8059002623d447b82ed0aa6180c25c831709b216b2002c951004624f400280d3063a1d944a6826302e61a2c0fc822f0d1e258c35a85f90ece1b643c986ef0eb61a34349809903ea259a3b3c02303c224f235ac023127a098c56f86b51242259c01382b503c6247c36c80990f261bbc128468b804624f42ab859b0b2e259c4b185650d6905ce18e80530d16247c300817312d11d9619680d28d6b008c49e82630b72094c37987850dba078c0138adf12411a2e00982ec82e7008c49e856f04c6026412881318de61e1436e81e081a704c4069801305d104c62ab82ea81a725440028023127a23dc0fc822f12c615940b9894d04c60bac17485f9024e04cc098812f1242009c0ef86d90db61e4c3ca868b0dde1d6c37c869312ce0acc15a895d037e247c04c868d00120d3c16280d312d60e5441846938b72161c2a64173800a05cc1538951123e0bac2ac825f04f62d7c48b417d8db62d5c1634173802a0ba2002c951004624f447a88f7000a1e4c36c86910d1e078c00c802b004e00944b08921122e04bc0a3814b02fa05cc2488adf0aa61814301809d0972005c1e483bb083613e419782e88d1f008c49e856f12d218043474691804624f4130826f04c609c448b894d12ca027c59d468f804624f42ae856b12ca197430b4289804624f400c802b004e25844908493025e052a0d9c967028316342dc81b2800b251c4a88023127a05041748691063a2d0c37786e504a609442a3800503ed0506377894712a2008c49e8015001e049c098812f1242009c144868f05d6154c2ab85590bf2180c30089690ade079436e86df0f0a1dec3b887830d26050412f827d12ca1ad4309864912d60e541a246b5804624f42b78487091225841df840b0ba905064a681b30b16258c011893d004e15bc0f286df0ef61ad4011893d004e23d447b896b072a169c18a83e302c6258424481408d27008c49e826104c6097c4a6468f804624f4347869184c62d0a347c31d04a62d0a144c023127a1bbc372894712a2151c0fb80050092247c144831d16861a361318250851304c4099801512a20bac302860305122594011893d0b6623dc346894d0b72098c4b38251056e25741a7835906b61a3c1ca83930ce606e441f468f913219cc32c83448d1b09f412f42898b6e16d44a682af12cd0a1e14489470db20934011893d004a02bc4ae868d12ca0a3c2b581e303f607fc143468d8d1a25a42bc82f912ae180430b833d05d51a36011893d0ade078c0fe828512a110de2b885a8886300f4249814a8513)) (q (ReplayFast.packedGroup 6 0x174c571436386c62baa349c7a50f460c9a177c50105dd1a4607281da82e712040b9468f85de05443ac81af0e3e1b5a346c51108e214ea345c78d0e1117de28084c705de05ac2f4c7530baf1e3435d43478f4a0d1a2e9caf3060516fe31b85b884a309440d745b986aa0b2e1658326849309243d145b38a520db457541b386da06ca2cfc52706d606e427b86728b3b054c1ac859c86f30de4366459d898e146c0c98091035d164601a8147002a033224cc4810a2a12622c2c481093112561d884948acb02bc0d2455d890212522a5c7570ea9152619685308a8f054c0b545458322068a2a1c1a308530a2435c409195ee05aa047c08f00160242212c52706e619ca20ec5f10ab510662f885f30ab50a9609e847d05490e86318864a871b147c1ba43798f4a1d3a1a3c51f068d0dd6298874f0f4a0d1e3d186688687065c06d81b6865b0df43aa87570e350ca63d287a2864f147c1aa86688607147c1af866885df131c29842cb8f461e9438a837c85931e6c3cc42b78a420d440c981ae85671d0c3ab879f0c950ac623e84bd091e2c2457242ad8e7e1e6c35c42ab86de19ca152c48f0e821e3436281a285431644338429f8c9614c4580879885331d5c36a42939606068a144c79b0d850a1e3aa87570f1d094e1a98aed04a30df4127c6cd04931e9438a41f58c5e192a0d9c15b15d5050629185e88263065c0dc41138a2a0ec424b40cf861e13340b6402b8b3e167425c40058b3e093a001c00512ae008c49e88f511ee09444a8811300060984131827104de25344b289170b8207d404f8af1066a10740038921004e04a401580cf03ca1b643c986fd05ce17ec0988968819f23dc47a825112a2008c49e800304e22594131894d04c21704578826f122e07d419a841d0aba15bc0a085e6805709444a88023127a000c1388965042a258c13088f711ea098c4a685c115e209bc48b81f5066a10741434007806a0332001c11304a225440028957004624f400180f50366251c1248963042a159401586d90f261bbc37e875b019e0b9c00381290d1a24844a682a9054e259c48f858701f2153448b85b5013e00d44b2827d018d033e1288951004624f41248963042a00ac36d87950df21b643c987770dde06cc4a38113019e25742a5854904a6253415489670bda0d5416342858f1e1d5c35e4249819e2574002895716ba06cc4a3822f04920c4a141c25b0695000e1418003050a0a2412889510df60b22144c0cf12ba09444a8837912b20ddc2eb4285819e2574002895716c20a14001c78500050a1612889510df60b2a001c11304a225440028957004624f436e8701005608544b18597000600ac0fd8374800725a42b785fb03ce000c173411384a22544011893d050a08444ac8249004624f41288951050a07ec1088112850b09444a88285122e008c49e826f005609444a880cf12ba00144ab831f129a0a0c153891f050a245c07c8023127a09bc36d87950df20b22143c5710bc50a16067895d000a255c18f894d05060a9c18e825112a2008c49e81f504f6095c4b285b30ad609c414286db0dba1e543c286f90ee2174c2ea864908160a1c1638377068d0a1e4a88023127a09ec1088959068e0a24065428584a2033c4ae800512ae0c7c4a6831d04ae15542a8828705090a261c98122850f2544011893d042a10944b1428584a22544011893d019e25740028957063e253418e81f512ca09c40154283819e25740028b6112ad095e04f827b04bd0946067895d000a255c128831f050e2532128c00512ae095c4b485fb004624f42b78289129a06cc4a3829d05360a0c4b3891f0132096437987850dba1c043af82e70006079c2a6826b0b0e2594128896284af095c067895d000a255c5b0828385220a745b5894c84af033c4ae800512ae095c2c282f905e6251c4ac829d044e259c2c3837512c5095e141825712cd0a0e067895d000a255c14e8b6084af095c4b280cf12ba00144ab8023127a0a0c3ca86f1050a2534144c00512ae033c4ae828785222d82142c31f04d62d02141c96b0ef217b4332865704ff0e643424257850a19744b5825587320d2a0f0c10b018d06ce067895d000a0be44ab411386262562067c0cf03f6008c49e81130532251c0ff8959071a0c4a089c0cf03f6008c49e8951042225641c28312819f008c49e80cf128e0a6415282b3056225444a68967123e098c14386f30f0a1b7401540cf804624f4089894d019e259413581b2819f044c4a68023127a033c18e81b304c6254414f82a1123e259c04c85b90b1a2d9412c40cf819e06ce089894d004624f401582570db2247c3c982b70365033e089894d000a255c011893d04c2098c4a8829f05420e1c48f89670b72163458d86e70f2a1d7406789690ade17ec2a641418cba25a2089c00512ae008c49e8293055a25444b3858d168a1b943c986d9005609bc138891712ca0ca40fa40cf8cba0d0a015c023127a077c0f080190056009c012856b0ade2584490891712ca25a42148b0c800b008c49e800512b2033c4a8821104fe044c36c87930dca0a0c4a3825512ba05044a682ab16aa247a0a0c25512ba0a0c4a3827f02261b643c9800512b2008c49e80cf12a208440a0825716990a0e12a895d04fe044c36c87930dde0a9415982b10832253212ac25504ff033c348895084ab033c4a8800512b2) (ReplayFast.packedGroup 6 0x1b8a076c19701da06da5c1c3cb09712e060aa877a89d318c42744b7f891e2c1c4ac4b4f8d822c640b78b4f03592df604e80c696f715cc5778b798aae185a5bbc95d16eb2c0c298454b8a9614c25b9c5ff0c2d2dc6021800896db026c0634b6b8c8619e25b4c59515dd2d9620084e896c712ac25b818288770f0c21d4b139626123a5b0c0eb01de005a5afc62514a12d761bc852e96af02040c04b55810206225a9c583077d2d3e251843c969b0d640c981ae89cb13940d64b49878a11da5a3c04f04892d16259844c96871d4c2eb8ae782a62b9a35fc15101aa1afc0b54b4186ba255a2e1c77f04950f8625b81b887bb132c304849d074a0f842e183dc884b18e42124b3f81122cee009814690e30dcc3218672880b10142ad430396320ca418188708efb133c3be4b398f4e0b244b44b35833206fa57dc13d061a2bea3bbc015028d1cd636887350eed170e251862502d90dee304837a8887170c2218408965b0c34315442f880e10ba591c153061a05b258ecb1d0e792c16286813d160a1d92584c4fb0c1e2b94584848a963f1404298818f0e9e2c7658c81ac96272c1c3a8853096231d442974b0d861a05aa580c62f0cd118762bf83ba8c3318742a9861895f7130c57cc60f0a0a2bd6383848e95e70d340df478b8a1604f438483a70f152bae34c874695cf0c3438449698a1a0e820b4c4cd027a1d9415681688f4b171c12f479b807e1e562c181f08f2718e433946718c7219c221dc40108751e3e2808ae68f1b00f41dd478b855a12323bfc02f0066125a3bec50f0a491dde28e89688eeb134c3ba45f78a3617da158c4fb05611db6183878e8ec713141ba46f18a361bc21f5c20707d51d5e1078b108a6b146c29a443d8a3a10f2247c47d091d122e23e848a8a67146c29946698a3e19a20d8c521036106b629081ac8ccf147c33344418a3a110221dc51d087510fe28e843e8d931d5c36447238f2a1c8a36dc7950db51cc63bf8730894b1e3425247618f1a1e2a34dc79b0d351cbe3cd872e89d31e94274470b8f4a1c2a389c7130ef91d36389876c8e571c4c39546ad8e9a1ab2351c74d0d451d2e3c98b688e931e4c3bb46ab8f261aaa2a6c7610a991d1e3b1854c89d31d24274469b8e9613a2252c7470949002634d80088d2b1a54004477b8c6e064c3bd41af82aa14840d74ae7898e14be28d852e892b134428a84948cd7147c335493d8a422b9a150c52705411a36291868c826314a409846dd8a4e1b72372c5230dc9111601484448c0f1604589453f8a4e2bea241c4830c0d14f6291853e8a77148c29e45398a4614ea292c5230a711276240849c892f120424b449b8902126a223c525088d1506291854088931494224444b8a4a112a226c525089919e629386788ce3149c33846758a4e19d2011c023127906f629481bc836f14a40db41b98a5206e20ddc529037519ce29386728cef149c33b479f89aa1e7a571c4d515f125ae0ac8182837f14a40df4969835a139421e4967878a11a41fd40a1898e146c0b685e90141259601680868233046404749638aae16a2150c6210541258638686ce8eeb06140c4814300e10d0e29483428d9b1b343d287748f3f148c288846d0a75151628685448ba7063c2e947338e661e7a4aec18f03450bbe317850d0c950aae29386430555037e28d82ee81b7036c06f80168ecb133428687648dbf056c36f45318a3614c214fc631053d059e2a1816692b31e2431349578a4205440d7472d8a0e04f42a2437b826a1612124c24906f51c7e3c6872c8d971c7c3654951831e21c23c2c62b068e1e1a36bc5230dad1c063c287008f471e8c35b494d8a360bbc3a787a38f4a1e8c35ec6370d790e36280863703220d741c684a10edd251e05c897e924313142808374891b11f424647398a52144c26b81c50a791aee39c86ba923f0a2438b46b18e5a1e34358469980121d3434c48f78a02063c347c5210d1d23d60a8816a90e314841af8ae286170c2c31446c38ea21e6c36181a490ab168c185862a8f070c4c0c0474389b2020c09281230136033401c803507ea12d40c147398f1a1e0a399c7570e851ace38f86b282df1e94399416782de12840b346bf8d7e147421f871f0e7106ce29181c503651e6627384db0345125624084948227120408943df8b46132403083c308ae0f7a3c7c35506f91e0e38c83828e13130c3844771827a068a128c52104a10ade3b88798849f0d440a8837d049e0ada3bdc35d0edf147c3b74285899a0a123bcc4cd0a1a11f409e860f091e1c1e38386288ecb11f409e8764850b05ac14286288eeb1b040d247718f361e223b7caf5035d1cfe293867d0e7d1d9e23e87658c1e123a152c50d099a183c152475f81062c2a383cb070f1101c603b8071002d0a7e28d84c509fe0a7a191c2fb06461c1c386c79b0e191c163d287048ebb17c43aa475b86521e1a3a2c7a50e8a12923aac61f0c42156a181c4e706051d0630486288e3b1c7c38e47378efe1cda296c52d09ca069239fc6390ce51ca602f816c8e1304f40b545d38a420d7c2e946fd8172260a379c30704a51bc626285010a611af628f86bc86eb146c31b835b06e91bbe1a7837c8a930c1c1aa851f098a14042a446e58d021b5a36fc52906e22baa36ec67b0daf144c29e46d5813a005a35ec35b0cd11a9e2bb81ea86c714a41b145d38c5e))) (q (q (ReplayFast.packedGroup 6 0x11fc25684990726131c06f87530bae05b4023839501f5107601c841c81f7261c065803905b6032451f809b01f6270a23fc30100fe2f7c45e8393098e037c3a985d702a605b402f82870c1217dc09a83d30b0a13bc1c281b8883b026c06443d386c6140425584d1110e1d8c45283950b3d0f463a8872f05121404296439f81721404304849b074a14b2162c4c708be017c29a85e91645011e08a8047038e20ea03cc03b0939011e08a883b008e01fc1b58078816b00ec01f8496808f0b7c5ef88bd098e0c040fd80b5058a011c59185d70ea6037a162c1530bed011e07a801d02a6131c28d83010a020a1c06f81370ec61d3c3a987050ec218ac2b082c5094a162402383d317850b36352874d0b490b16180837708fe0b1416686fb0e021ba45e842c592020e7c48540b582a62f7c45e84c7022a146c03f830103f620fc0e38501050e17dc06f81370c1204d409d87510ea61cbc3b085d70c5605b405a84a512120e3c5ee40b580b6168407a83c1008e0f4c452806909a2044c4b386a109360fec45688b50e960e9422780b5082504565ef88bd120a0c444068bdf117a0f4427f8155072a131403f83010a621d3c3a98b190ec2175c5a6862902d6182409a8737069a0b1426f84ed093219d41ca807f17be22f4262815506020f4427f85310ea6175c0b6874f16321cdc1a68b4d058a137c276867309661d8402d862b0b4222a416a8115089e0f6c1fd88a0858b12ac33982478c86223208ac07f17be22f4262815506020f4427f85310ea6175c0b6874f16321c140b58737069a04d43b0862b0b4218a4305860d0c120e54188837709da19cc255861f0c42126c08a85830839045602d801d169a05540d581fb048e07cc17e812905ce2d6436c86f703ca063c5008a91150a06b40eb811501f60b1405d899087a3230c5ef88bd07a2241646286d382aa13141af8b9f0b3b2e4c29843d182aa2f7c45e84c500fe0f4427e86d30a6216743a94737831e255a369cbdf117a13f42628311067606bc3ff43d186220f44406459d8a2e0c0426f84ab15e90f465ef88bd00fe055418088a9067622342ce8359169a04d43688b190e9e0f445ec88a087a3131418085d702da146c1c98385120a12941e8878e89bf1d842eb8be08227134424a81130c1204d45c6443d8da61cdc368852101aa0f0c25284df087905ae266816a97c31334574837b02d52f7e03f84cf0a1e180a097c4cf0a1e04bc3008adf0afd2e762ae8bdf0b09180e1c98b9c85d70bac30286030ce515fe30b857f092d04be2c2855d025e2f7e01e814694b325ec4f9828b14b12f760e3807980f2036a5edc47908ee2f66268811297731684315407985be0d9c0728bb9037601e425684ef17af00d401c849681b72c4c06d83fd962606f40dd816107f901e65898bb901ca05840dd811d032e01e400b4bd58eaa19da070c0dd01c2005a145c03705152f4e339875d0ce90fbe22f83ee97a30b9c5e7c75705f92f36263853080ff0c4403f880c9797071c5dc4bc7833206ea03fcbc700fe22f25e4c4ad096a0fe2143cae9050e037a5e3c8b902a60c045cd4bc58ab2186a589c19502be06e227dc4fb16252e165c283aa8c9f057c1b142b78c520adc3274bc38b4a01a4351876a97831d4406f407f872601fa142c60905092efe2798674977b03940dd49d18a2227425ddc18f01210f8633f83e097730d9c5dbc0e503790f861f0853b095612b42cf43e189de13b41b583e1176b0dac3394bb386ce06f2383c60f0e0d2ebe26a84730a8101fe03f88b9175e0c44406813d13b12bd61c2873e93a311c429e47a38172142c0d2407f975e01fc45c46b981e606ea03fc4c10d0219fc1c7831106021e8c03f850515ea03ae09e880c80ff0c041888bb30a3e130423e888f101e054c283813d15ce274435b86b90d3e0d7c3a28b070f2220f41e0848d0c5606641b183a5079e16840dd84ad02c2057c45180eb00fe005a5d9c8110ef2231a383c70709152ec620484f8975f0c440a44bad8b9e19325d5c4ad0a752ea630788b6974f00ec5d2c58103e102460a8809112ad2e8e01e83be87df017c05043e587de0f9425c45958b2a164c25c4347868e14ba145c57d051607c25d0c3a7091907d639981f495eb183c57a4b9f89ba136c3b74b9d872a14ea57cc4c115f12e360a9828496eb135429d475b8eb61af23d1c9e3101e231c3d18ae693c7278c3c48b518c1e130431449e38592183c4b4495d832214340d248f78a0213145ba487f8a02257207bc0f710fd1fee2db856716a11f260c881a48ef70d7c47b40f78ff621f407b8b8c856705443bd41698eca18bc30782b281ef074c3e481cb105a03dc0b48882868f0d1c3a7414d827a278a0a4c14d001e05225cdc13d0bed2e5e2838b9715c92e363fd8b4311012c76307864a82d3072c582816903220cec4154b05831e05a609e85070a862b9a07bc151031e2c143b2816901ee2c723fecb8d0d8101fe03f83f880131cac00447f98ffa1af43fc4b4396862b925cccae50ea22c1c3b24b95827a141c5ca4b038a8a2c0c06f4b978ea20a244ae4b958526037a5c9c3030e9d25960278964835f06bc2984b9189f614ba5c7c3690bea19da5c6cb1916992e2e25b81be97132b940d7c35903261d3c58c81ae8e8f1d1c272c6b5075510fe06a84e5087d2e1e06a81ac9683064c5a04b858e56) (ReplayFast.packedGroup 6 0x2e8a3d9c7f500c21eca565c3290cd52afe01f8b52902f0e9c40b4ab98aa215542d44957807607ba3c3c6290f0e2c641948956956f2ccc4a44ab58bfa185c2a786228c3b133c0b9861d13212ac605584f88487092c121859715dd1d9e2608766955f15cc5bc85a8955b11ac2044aa994a227540b2893089d314842744aa38afa07c2071c0e30245163e2c081ee80df0bec17f82e70b1e01ba550c25b05752a762c18b3c952b092c5a3808887ef0fe45a483f688f7160430b43c5889211341e2847a87bb017c1ee4a938c1e22e2548c55117892a263bf818284a30d5c12884e70595255e33484e712ad250e1a8815112862bdc0674a87899a0c3c31547938cf61e4a542c0bf0186005a4b5c4d3028625aa21bc4370ae2178a207c99f081e2afa1fdc47f03d6160433143bf87f60fd42ba83be8a9b1a24155406f8e061532036c06d000201ba274c19309d101d60ae8075030529be1b68bc6884b1b5c2558424940f06ec0de84ef1755276e31c867317a612ac30a49c3837a06ec25684ef0a71112e07485f50895147e28f83290e8a138433444a988d614e425484ad088e13d40db49b18a062e824d6c4bd161126ae2668b2c9353133459149658452259229ac5110a6916ee0ad85ba8bd300c42f4444382b6110a4c8c4cf132114be26b852e87c3072c1f049a783a206a2221c1c306c5029e27c80a70885266e0cc85290c7a146427c43438382056c0c4834300e1265634081a892a70da40a64949899e143c2ae46e986d20e8a0f6c23303d90fae374895307d629dc109894892a71ba44a98a8104022a624c6c235131905ae187816a9323143c24b475b899a1d6c5964965821e25924c6c577006e07b24b3c5fb05cd250e0c98956847715dc11d803103d9178e2aa85e28b37166c0fc49398b2e07e249bc5970b51242e0c882a48bb7010c034413382662d9a2c6c0450b1a07da2adc5db0ab524260c785010341240622c8868915b12f45c846c38d8614ca43dc5a50e9b1d3437641e389ae14ea012c02503c50eee59983bb0066092a415c0690e561a923e3c3670f8d1a3626b81cf0d191f1e0e38bbc8e7f01340b8873e814704b4051801680ef134c03b814503051d76280832d0a610fb6019857507da0eea3aac5170a320efa374c6e9042a082410f89368dd31ba410d820312851ba637489388e7f00bc046470193de281c1018a448be31acc3ac45bb838606e229ac4630a4914be0e886e4862f16040f542eb806e07a215ac07f062d0aa60238316829b0ad41cb83930cfa0cec175833f0e7e12bc25b84ab0c7219d4293814d038607340e8853505522b1429787010b7626ac13782730be116ee17c87550eba266c1318267131a16ec4d6475584ca09bc13987550b762a322f8ca890b762b3a297c5f1135e20a43e288750322055426285010a5d17c641587c710f605540c784c50a0226bc297c0f9020206b65ae81ac85530bac48482a910de20a43e2887503222d3426285010d9e2c64144874f034a040429742a985d618e433a85f1055222b456682f5154922b617982f7153917c62cf82f3155e09944d445358196146404e80c7005a00d40c3414d829a0c7e186880c829b0ad41c9867d06761cfc31c8675063e1ffc2f8853502920534444475d8b8e095c15489948eab2ac41548aa08e03240455685c704ae1bec4d386610e0116ee2dd857d0ea91c061398aca863f0ad41c9867d063e2b42145cacf051626aa18fc8ad056a0e4c33e833b05d60cfc39f84af0c7219d41bb87010eba0c7c559475d895618e433e8377155a240407b86150eb92406131826704ca2a1c565828b134d1c0631c86750a4e171c12b86fb0552145c33080f70e022b2c13989a6915b0ad41cb83930cfa0cec17586390cea1cfc480890b156e2aec45682f905522a5a485c67d06760ad41cb82eb12132b1c1798ab892032404482c30d0ffd240631c86750ffe17c429a8149111204f44ed46158a2e185458b855c915b2adc55d831f155121ce1448b1085270a4c2984833950a26441398a92903b29bc1368a2c8e6f0c7c51646fb8156171c57884f88b3f2ad426ecac704c6099c1328a8f15b20a2c4d842b58cfa0ad402386fa856b182c26e873f06760cfc33e86390cea188425b85f10b3e0be44468359063e20ec09881bd04be0ad454a459f8b3e2a9414e81f905522b1c0058ab503d2098c547459f83e60bd43808391062e2b1c2cf873704c609bc55a825713611cde54782f914f11c0656882f9154501ce03d8073002d1bee16a83a28a6b145c31c87550c2a14d433146f784d62752374c20f14e5182e19f88768bd308cc0f4459f896e12ac0f480310076060a2c4c09d17ae031a29ac4ab0aba15ec3aa44dd8cfa0cec1758a4888ff15f40f543d3806a052a0d4c50f099e14ea0cfc19f09ba06a21cfc5930c450b6e3da845d1039045627f84c50a61011e18880471019044e27e852e81f70dac06d4047808e1f4c5ef88bd098e0c0406f87530bae054c0b6805f0bee04d41c9811500fe0a1c304811301f6126c25683d282270a1c26380df0ea6175c0a9816d00be17dc09a87510e5e0a2441984d102260e7c41a40fb97be22f414386090602054c2fb8135098e037c3a985d702da0e4c03f847f095a126407d80b7017203fc43982db0a5b0e5451f40fb97be22f4143860900fe0c040a985f7026a)) (q (ReplayFast.packedGroup 6 0x4962658728821b0d9c35c40e786d60532071c15b03120d0c0868195036d03860e881e281a711ac07340418106136428a83b117b211bc02083f50286034c060842e818b296c39b8a4881870f1c1fc40758672038418881ad01c6073404182dd018a136409280c3093e01d409a814b002611a414c8baf077e20e406d834d03dd0efe07081ad039a0b7404180c501c60494061849f062201d409a8299175e222c26c814b002611a41ac81ef870a07ba14cc301039a0e3c06d88bd010613640e6852f08e619fc09183bf01a20f0445c84c115f2223c41e8155118e14841ac829880eb020c26c807503060564542449f86222182234c1f90fea127a092c1ad05ba0734041812508e622f20d0c12d033903860d680e3039a020c16e80c5161606040ac815d026a2a1408e812508e6038401e8bc90b420cfc57a81a1116e13045bf41ad839a020c16e846902ba05645428125089e0474068815b029e06b441d449f800a07e42cb83f888d32f2c0e6808309b2060c2808135098a2ddc41d44138b522f221dac5a907d5038e19f81cd05ba020c062896b076a02bc5428075026a11a447085f11646038c0d0c50b0a1a23aa071c1cd01060b740628b23076a02bc4b58a8500ea04d407188e108d217c40c781a1093e069c36088af117e229c200833909d2222a0d0c1cd01060ed4057896b150a01d409a8469018602fc06988e10be20734591808305ba0314453818f0106073416e80e300ea04d40578b230a16068436086c50d8e2c643b08731169a104c19c88cc88270734057815d0ebe020c18084d908260e945dc83f891c3020c0e682dd12d60ed4061844f01c2048a234c083039a25ac1da8a8502ba2382071c46901c523865e5883a8be3140448482890ea214ca1dac1cd010625ac16e811d0be2238418880e1010613641da8077028a126c5578bc8835b063c26285010359238604181cd05ba04744b58181028a03822f8c083039a0b7408e896b0a2e010407045b1839216c2083c5f1020d219643288e08ec7218c42f85010ec501561b5814d1186199454780550956070c0ad836b0372028c02a8301008e0dac28681c302b606e40c681311626131429887510ea60a243b081a30c5604d45c98b6300ea01f400b405586d605344618665151e0154549829e80ab070c0ad836b037213dc33c84f109de04c4589852909a62a2425c80d300a92a3e45e83e11189028e0c48185009600bc05141ef958e2a94104820703fa2b5c4af8a8f006215dc0f747638ec62162517ca3305f228ba5d9c36707452e4e43085a311412d960ad81c317652a262698145151121ce0ad8bca8a13142405c887312b9029e0538b8a8b93172412f467788b219da5a2c4cd061e18a258ac50d05120b242a28a8b07412b2e36087970a8a25a4545c135172515fe26985150afe126253fc67f035126c653f8a8b041229d2470c9ed13e208744fc486590ca08541088a4e90cb28e410c8a308f5727fc4e3848913e913f60158b8289c313f422e85328953147427e8b64888f04b40a342a985520c52073c0e70952072427584ef088e12d40db429989c219a43d487ab094a0a6427181b089c3139c2708b1503611f060ad81c50379006e00d855f08221e2e1ec83aa8dfb29541cc8a3086f32d341bc81148b13032c37e443f82de2c6421f42b5856a0c52212c67b084912a60e484a8897f12fc4d8407589b201d226fc30d09bd115e2408588887b115c21e476f89861e2a33bc45f11c1125e5a2867688cb05543b743b786de2daa12ec7c100be21920f8cba5076e07c2074c5f501d102b612e80ac830f02140c34449861a20020c3c4d91792061a201cacb0e9d03a6074846508061122220c05b030d0ee61dc8496850b2f6424a8135050910fe06a843f094611025e8c36f17a52f1616b8b588dab12c40ae86d48b2b16542d44bc3896a0efc01e83f4977b161424e84d116652eb61dc849c975728040fe8a16975318241734b9f85962e7c1be42a1854205ac57786628e3709d451d454b8a961c6a40bc03b03d1205640b88149287018c4a14ba3926a28041008a16808313640a280409743136c1654b9f8e2e0a243cc479386de1b742558792972718240b945438a0e1c2409e8542818b11bc0624b918c3229c22bcc57b0af21572169c2d302392e36379889691eb151421488f496f30c3452a468f86b21a3a5aec5c115e12d66070811c96a7183c14f468f89fe1a3a4b0c961064921562648854969f0dfc48fc91f03492d2600f81e4968f11c40a04b2d8a1602ec0d243b7876e1272595c2c306fd1b4605b81a488a3033c3684041876a1dfc5eb80b500810ade260860f056d10ee228843a8ecf14143b348df8a0a0e8229cc8df0b46219a062c0c50249118e2318538964711cc0a04b17876e2522556c47115592c461bb83448857125c215858496130c1c1c14af7947e24d41098a008a0703542008b4f03490a3e12d828e891712dc2a643a7874e1304281848a95eb2ea445f4ae98a122eb2233c4d508ce149248dc455082505ce2678172922f2a4c4614787899e2f5c30e45fb862a29522b8c30f099a0d5c3c34537922e246c29b891085cf0c1c314416b8ae2169a067c30f0ec2175c34589ab15d205ac06782fb05fe17ec09482e716561d5a37fc6e70dfe0b9a56cc54f16f12b3e01581f8959b183c45d47f58a9e) (q (ReplayFast.packedGroup 6 0x9d44b98271143215ac2e681dd04c2007c032843700ae15f410b806d1396079451181e108dd079601a81170196031c20580150296121c1d781e18d6a1b840f2405784e209ac50c85cd07220774032843704ea25cc1308057047e0b840f0811707ae288a0f0c01f0ad60b8407a810b022e089c4dd8a23040211bc2068a030e4a0a7439d84611451015e2e681dd00ca10dc00f826b04ea25cc1388a190ad607b410d83d903c217a411383190816015a18cc3d90436007c2b583ab0d6a1b84211422781ea042c08b89bb1446010c415846e83c309c41358a1907220984248406584c21734138826b03c201940b18a19079209540b28a1d072212442f483bf0db22d2c18c823f044e07b43ab8a028b0304a44b344918b020d2a1e4c2610b9a179c138826b04ea25cc0f0806502c6286447f81dd07920c342be43c980720e441a583410292111c2c8863d09220f220f0c1fb043608045128a030aea24da032c26b04ea25cc1388a190ad600e400f826103ca1b8435181e100ca03d401c80cb16da107c4dd80fd1445078602189bb0137026c0f0406d83ba1a82035c06b00da010c07a8b6d13751f3e31281ec8f07102c1fa46a18afa059409a805b030220322c0c657145910de21b89f48afb27c41358a1c859b195c500401b84c20c5c5d38581174a2cf40fd8019007e00c416687dd0afa19a411082310036289c4ea89391552284404b804500d61a843a58129166e291a00dc26d139628845128a1d14060f6400d8165008a1bde39586a500d50b360fd826112da1f344c1897d122219a411082310ad226044b8897907b2162c0228165059a01aa2f4ca2b04d629b22f3c8fd04d6241a21bca5f04d6288212ac6f7139507b6512826b14cd015e02b826103da09ac13080cb13061f3c4c341ed819625ca02bc26100ae10dc134825480af015c1b0826103da17a42bec93104da249a0f6c05706c209842be81ed0f9e24d20f6c03103d910de4f5826104da179a02bc26100ae10dc13682690bcf27ec3e78a00886f015c13089eb04ab09d451387cf1459015e13083610bce10dc2be8255157e23343c18a6114ba015c3128a4c8f0709841b085e70afa095457082610f06206a21bc235086d206e4ec87cf8cb217923c1c57d00b6229c02b818114a605943c147b196961d5a3c1c0bb016e1ec22f3c36104aa179c02d82610cd2206c3e7823107221e0c18d45e78c32195c40e425586c209842f388cd103a195c12a48cd8b020984466493994ce0f6452f45e786c2179c40dc261127200ec57085770afa07a4118881a927300ec130826d14562b842bb81e9144a08c448445e786c209845de85170bce095440e47cf903609b43e78a2a9213189450e481b94da2d7c53345e78bce2ef23faca7114d6189452a45e78a2e17921b0c81b115e246c484803106c2099449380ff0bcd1f3e4758a1c8bcf02ec3e74361903622bc48d87f50afa09841b088cd13090d8640d88af1236242401f897d04c21fd42be8ae112da122445c86090afa003c03c84ed09de19841a583490bce15641b082ed12ed0d861718361066d246e48d897304c625ba48dc26f04ca27aa484c26115461fd2475c625144922be40d87f504c2286445786610bc923863128a30915f25d413489ed0afa098445788cd8cba185c2ac85e6915f09842be8ae1139a2a8c51e8079007e28d4453c489016e1f8240dc26101951fd613087dd01961f32302c3310c0a0bc23eec7dd04e609b450c47dd944e099451d47cd92ea260c13389728f8302dc4d747b38de21d4c2eb84cd05b91e2e1be86c38e32175c16e44df82a6137a25fc501032202dc361416f82de12fa03cc03f00f106c60aa835f0361061e0c387cc89f7140405b82c3020d123609e848c8807100c06f443b8c1e13ea0b7c73d02de10ea08ec0e501b62f5c3bf811c8ecf2cb42738ae8892f2efc24b475f83961b9239bc50b0172246a281c15b06da2cd2083c1070a6511560c780b908aa140a2e2c5f50ce910262e284088e67039453740a382b6028a2cac5770b291cc62c0895687cf12e41f381888ac7158c3c543b18a2a0ec421644f386e603cc33c84f309ee113425a81be8e5319ec4ed4085810a2c2a054c0ab0b8202a412f432d865a037a37ac13502e506c621e81b08dab1b5441e46ed8e561a9403346d58c1e20da35cc6b913d91b361368a7a8d73286413489748adf1ae43f044238ade2d22146c42305191b1e0ac86d48d73183c3ea43e38b260f8c2d746a78c1e25a439987668d23254405b86cc8cd308d4353436586ca0532117c22f1271015e118805685030a042f445f18ad609d401244638a22118a0d7c501035d062e318818a8b7316e42f88387070a2b122f8c5b915a20e4456345b9872a0e2c1cc8aba8b2f1c343d386688a8f18bc2a0c3070b71127e317849e8147071426b80a30f8113a638e84ca8147028c0dc44cb860e1bba254c1531619127e18285b888a72e2c33c425d8a1e1dfc30e411388a6044c254874e80c706e434881be80bb127c12e806300ba1f7224fc7b3103511be20683d7075511a626b854088c310e4230442f895a00121fac1170195015e14081ea800b00140fc805709710f1e008800d0115021e008800d010d0efe2b7802703c9047e37686f5023d0d0e18286ee85bb0c142a3429983922eba0f7c47309aa14920d6c1cf03c5) (ReplayFast.packedGroup 6 0x20243fa849d07322ca2024c00704da173413080490cd21f32024c261044d00a6008800704da099c1308029009224a4488898d125d0126130823b050228e2014c01f1246007c00889f904c2001c13389ed04da25bc120810f003701e41704011874a001c13685b704ce007c1308029079a0f641ea80110036012402b8b5b03d200c44884057846208dc494404993da25bc4918059047a00b402b401180d223e447d89ed12de248c4fb8059006a032c0638b6d0842004400a8093078e26dc04481fb03da01240bd858b03ee1b9c5928259063a022c0328348811715740a5406980762e9c0348975125228dc08880cb018e108400880150112052c0bd855c80d32e9c01d8281122224b402c80cb018e108400a814b028e134c2ae401b803e006c2be8069003e001c13389ed074a0b3430c8a0113220e6434440698c4a27fa00dc02907b2001c13385cd003601a4470806905021894495406b893a14540654069947a0a044994059821e045c4964029800e09b4133801f00d200a44f68b5b12e900a6034802916b6001c03480290ad209b42e68261003607a414081eb130a002c01d89110a9e25b402c872116961d5c0fc89708053001c136801f04c225bc03589e90052022c14e89fd021210341fa89f6821315a408483aa81170084491810f019500a600f8069000e09b44b7806b13d223ec47c856908160a744fe81090756006401080291246271c087804f12ca022c0b884d9159d04262c385b70e421ad43a487730bda174450086650c9209fa043c31d04b101e61cc8a0080d7007c03c8923041e01aa03cc0790b16007c003826d12de01a42d085690b6e0984087802d021227c40f289b70196031c2058087025205e44e34129809202640f98747075617e43908b4b0e962c6c093812905da1c02084c26d12de00b42c58261041a042458d8b6d136d01e62c5801f000e09b44b780690ad2098400c80210052248c4e3810f0196031c5b6840b002a021c4db81790afa083410d40698ad2001c136801f04c207ec0348019004200a403c81ed0b1607c44b78923138e043c06580c716da102c00a89b704372c6c37387230752121c0a541f180f209841188233174a24ac312893280f3099c13089ed12522e9411b822880d3001c1368267003e0984034858b044601a42c5800704da09840f8801f00d2162c2c3821a80d3001c1368267003e09840348079044601a403c800704da09840f8801f00d201e44db8225853627a2034c1fb021215a4003826d003e098458d82350ed21dac39186a30756102c11281ed008601a407a82390442032c4b74239819625c2112c1fb000e099c00f89ed140a22bc11280f50bb624a211ac1fb0ad21692111c9ed12ea281401b8223174a08a651886251479086e4f4829d13f907c61188221141225c43128037174a28520f6c1ed124a088449141ed845208cc4f441098ad221ea03cc1fb00d6001c1368267003e098403c8109046625bc4db81e5805a043c5b6410984c227b44ba89bd0062042203cc261124624a4488891d006e026a035c58b07b215a400ec87b0ead001e0f28a1d00f228842b4806b003e27ac2e68261003607b411b82310472249c3ee8a25003a1f34003821a83db28ac0f48b5b03d6002c01d803112e6153c2bb89cb124e1044512848903da083c0fc8a0283db216c24a885c83cb007c4f585cd04c2079400d866911d628aa003c769139600dc00341e5803e27ac2e682610fba1f3401b8ba514562cf42bb88ea80b300a402c4079803e27ac01fc03f04c21e52035c06b003e27ac03c8235144a08c42e68a1d0036189451540078e46001a03cc06b003e27ac13080790cd2289203cc01f13d6098440b81e5124e007c4f58261164228841ec89cb05d625cc20881e9062e28ac244889d1136145403c406b803e27ac2e682610fba1f3401b81e904c2007c4f585cd0fba1f3401b8ba51456159c0f2892700d62b842bb8583144a288400386b50ed6086c484400780420f641d68563090e102c0a58015000d01ae130801f13d617343ee87cd006e079449389cb003a288459983bd084e07c200ec01d03f6098400f89eb0b9a1f743e68037174a28ac2b381ed0d6a1cac3b586a5043628740b2806b07b22894113c5771679086e0fd82230472280c512858b07b216920f6c01d04c2007c4f585cd0fba1f3401b8ba51456159c02c83d916de28920f2c01f13d60984018823b144a2e9451581e5046e2422084c10916d9079613081e1806207a202bc3c7018d007e130827104d609d450c8973003e249c087805700db0e4411e82e080cb194c32f8b7c80af07742be85cd04d609c450c827512e6007c493805700da043c01688ff0bce098406580c703c2109c04e80650ca228b20f0c26b04ea25cc13082711432007c493810f019600b406384070b9a10b428c806480db0954013810f005a23fc2f381dd04c201b42f480cb018e102c20f8421002a027421b8489088a1a5c3028a1a80db043c01688ff0bce098406580c708420274329834b06920e1c1988a1f05e6286a02bc27104d6286413a8973003e249c087802d11fe17342f382610196031c00a814b028e1454269809d00ae107c2ae865300cb0d2c1cc8a2c80af09ac13a8973003e249c016826104e2286408785cd018e032c28a8407085a0ec424983c70bd209043e7401f84d6))))) (q (q (q (ReplayFast.packedGroup 6 0x5f40c181bd052a0ed20c1c367036a0af41cc81831412256c1008a8c8307060c0ff82171295060e53c820b128105f629484f9096206e20b0c519069104ce16d881e814b003405283fc81f32a4412f407f83d607a42a8800d04bd00960008367004a0a54430834900fe0534462888d124222f203fc3490d020e8c0d4807e81af116425f409582b6009c2d64039830a12e41ca8bd30c45009e26c807d030500961b38b13000202ac29481bb037a13bc27884f7032e2d7457884b502c21bec2a88555089a005c15e82d907320b545038025019600e4016842d082611e2012c0ab096a113401284770f8621ac4338901128d0096219847900370ecc21a40018002006c19c827906ce2c4c163401b800204cc19c817d055e09dc13e827b04c20d9c5b28b1305d2006c4bb82f912f5006e0de84ad037613bc58982e906ee00941ca8603008e006c01381fd145d009e42f88590fe625344314025804a07fc01386db0df2025417b89c0812b2d9c51740259462294401289be800304cc0be827704fa09e413d8261140a27a41578971142200041c58a16800326e407c80950356172c36c86e10d56000406b84110086282c492803307f904ce0be827704fa09e413d826113920abc4e6837712da27544e389b5004b15ac0fe81330049009e01381de82fb09dc13e833904f209ec130821306ce2c4c0be8a3305ee14b4518417d86ee0b1c0fe821512da27540be85f0858f27cc17c82e913dd08560fe802702fa077a109c377142628144e4897113d228442e585b50ad61b8c36d869d0df21754163840b082208541098a0b141e0fb449242cd8aa6258a15cc5f509e50a861b985f501e6125c279866d08a50a760e48471138505760a5801702ba1dd203cc4c108fa14741e1807885030c3c3b7427f895619c2136c1530e890086188802084b3074c5d74255860a1aec16e4241826a110211fc751179908f602f85368477074c0d4423983a6274211bc5010ee106be26281ae846326444a481350c1208c2115c1c102b608aa11ac8df0f3a1d8417342338e2e132a118c50d0a8a1b2c3d083a084570dcc5db410f821e1bc2114c1c9168d089e4c88ba71291089632582c912b1088e16c86e884430d9c2dd421b899a1b0c26541f9827a0b720fbc4c5087507c65eb8b6c83db145c2ae41e58a22149205ec5130a49000635486ad017a000406b41cf9602183c59c41b7897a0d1a0d8c1c701ca1ccc3e382d905720af40cb87a482f70724212417983921cca0b8c36f0e5105960678718825318e4150412783fe2b0208bc3710332122c031410f89d21d62085c3070c5504260ad81c10b6503f6591879f09ae11cc5d7874301060e740c48bc3030103660ad80e5036d026e31b854081270c3c3bc408b81aa06c2043c43d094a138c5c340798e8a1cf41d3406d8a220382008c46b002101ae05a8ba480d31c9c27e406781ea1622032ca0f043227a202cc94f128a07f449d4057805e2cfa024c30d149500fe182815300531cb42148708804307345aa401f953e085454b401b837a06ec25b84f7176900560ad8b6515122d82008c1cf08d100262858454800f098400f800704ce00544f6800900f20d2a004c01f000e005413389ed00f2007c003826d002a25bc00489f5002215f413088fb11f20d0431e801b0042196c50040218072106a00dc32f065627bc17989f2802b0044004800704da099c01f8a3512fa29341308037174a29844c6862514b90046004800704da099c00f8261002200544be8afd1641005659e8b5b0b062bfa008c01113da25bc4fa801b002a27dc20f80ca802b006c00a806d124500760bf8ace802b157c1ed8015136e008414d89e9003a0a8c4fe401d8b0e0072010c20f0449005602d80d10132010c07e80148037157c07a810f0216045c49189b713ee02640218015802a27f421c85ef0036036200ac923136e0f6c00a829d13d100562c5820f0b4a1d3458d4011802225bc4fc801513e9006e38986ae802b27b447d88f9002a08fc1c8857500720d041a5863d0eaa16a436383e2802b08fc1c8831a8023006c51a8a9d12e90026003826d04ce007c13080110052002400a801b12ea089c51c401b846219a45ad8980802b00842b485b713da25bc4fc8391047e00544fb846f0e422cbc170810b136e026412c831d0681005608b82e0801300a402d8011000e09b4133801f04c201244f6896f0afa27e400489c70302059400a89e904560a6c4db805713ee045c00d4057808600842b483d708de03f43764015938e0594136896f04ce27b40108569074a0114105801513ee0f5c37b846e802b271c0b288fb11f2098408b82f513de00543d5806b101100562b980cb0c02105c21086170ca6019427c800f065e2c9a004c01f0092001c136896f04ce27b40148261006a026c4db8043001223ec0108569074a16dc02b81630296121c26980150e421cac59786a500b2145c2ae865308ae03d408b806707ae27da02cc9b70132021c1a44015804215a423783af0f0627da004c0210ad2005409380c70216045c4db89f70132010c004846e80af00d401081490b22051c243840b002a049c1d780c70e56042c4db809916e101260148011000e09b41338261009228e44c08a4f00ae2b842a98b5b0442283c56f82f51489015e1308037174a29a4527805b074a274c0c081650912) (ReplayFast.packedGroup 6 0x2a655d826704ca0a2a007c33f10ee0844462800f032202a41cb8389073618dc2cf824d0b2e0c92007c00f0676031e18687ff0a5e070c44586d3105d02a619d8211118a003c1ad835f105e070c482409d848e027413a86cc813b262c1358998801f08441c4839b06760cfc007821510de0d6c43c40898a021b4202fc18f0d21003e1cb839307360cec19f890d151a2b144878263001e2acc3308655015100be0bb802f028d01360c989611699003e56a827115190036297833b0d02144c00684d515c62dd40f784670ebe0844044804c801b14bc19d800d0dca1d7c108800e809b1eb43e587bb05661f5a007c80d111a20ec15988c4801b14bc19d84cf001a203444687d3114222e40d585070322017c18f8166801b129c006833b0d02144c29181d3001e013419d82610caa02a448d400f8a261a040e9853d13a212b4253800d0676148c1308111013a19540f3856d02d6033414f800f033a16f204ec33b009b198c31d820c801b0cec34085130a460984329865d057a013411d800d094e133c5488205032e027401680c704720332006c65d0a5e0cec340851304c20afc3728603017a074c08c8a95001a00b43bf80f9032d08ee340851304c22b8c0f780cb04ad022645488b1001220ea026c52f0d02013426a83f1017901362b98aef16d215542ab85930c3608ec044804d127d0af632e865306761a04289852304c20afc15e8a91058e1b945ba853d094e12b41028197053e16bc0238242853f148c04e8261057e0b5c14f8471155a033427c800f033b2f2c0ce42d7808e092a163c33f10ee197434082bf03a60e4c12b80cb15c6090c14fc29f0fa50af619f88770cba144c32986810a46133c11d845700d6095a14fc2c110c1095e15f883304e209bc4d9420d841a27ec131826f144e095c4c1429786b6073a106c00704ae006a044c77d0a1e133c24085230efe0224236846707d22644101c219088e2ec20ffc5f30c420eda032c1ff00ca28220ffc203149e07fc4fc4203840608344f8427f84fe1b5a13ec57307f109ee17480c480870a1c18689ab026e26a402186950d321c0c3758581179d09e62c58aea80e70c44039818084ef14043688b2b09f606340688af284d3074c5a3425d8c860cda123c19715062aac13489a2829b0e1c0a6421187120532102caf11561029e25780a683fb25243c6817283d728dc49680ff12fd079e2a785e281c3038412381fd03ce08440f581fd03ce038410888090c1e091c31c8619040a0da433f83e115b60d643f6421183fa091c10280e103ce05240d58210842718fc320841917a9084612e82131606084212ec6a71011084e1b4867f07c2242c4f28359106d079e10280e1048e07f431f863909da079c10984cd117a0f840f4883b026a0c7c47a421383ce081407081fd048e202c1f08acb163209720f3c0e1101a07f412381e7042620ea108c80b121622da0f3c20507c20dac07081fd048e064428684ed101a22f406f87510ea60a24164871f0bae068c1d08135035618240f3821109a2071c45087d308be0f72139c4cf173909765a687ec843b1b142eb81268017002c59d41eb90162d4c40440e183fa091c10284ed01c222f40c8863903d6245c14f41e783ce2f0210cc00d0eed085e23d8ab683d707ac378411f8b32047a10ac39315a1084e0c9868e842313dc27681b9162612b45ce40e18cfe0382105c5750ae61572102c6390c860d12100c4c7060a0d3c3ae41fd8c72230a0fdc30f101d078e0e281e283d71d4426981e683d3133c21541e78a1a18b427682890592068c1bd864a83bf07bc0ea41b581020b5c12541b18c1e23a200fc245003e215a0d5c13d1171065e0cb826f04e6099453e4197832e263c131899c832f099c1388988830b2ccc398855c830722a4450845b0fa505fe48d86b882fb12dc21741618c862f4207dc1c701f504ce22e850880ef141403b4127899a12a204fc4c309190256267825c80df128c037407789821c1a02cc50f0f0d00e601d81468067063c368402582b601dc06d401b84e209cc4b740198a2a0ee2000c001004a07ec00d8391070a029404f825f0aa2155403f8019005a0ed200cc00100360e14052839104be171c15e80f30b8215642aa85510362027c2e48395004a00e400c89e9154e2a6c138821280330e5400c839103f6280410081fd147615ac4d289dd12aa09d4019808f0b962b241e686e10822139201cc00b070a0e440fd852902b616ec04a802709e20fac1e5817f0071006e000801b06ce06c200dc127004a04cc00f801b03f600045d9838b014a027c12f85510aaa170404a80cb00b227a450282111411016602c89ed040a27c202cc019003e07ec10081fd03fe0164561899f0066023c2b58275157a0f341f881e7081e2e12099c1270036009400080ab07320e1c14b8b13014a097c0d882950ab22d9450382f1078a285c23b816102660c2452582f91481058656981ff13ed049e01281fb000201fa00dc00102c2006a00fc01f024e26c4102820d1501007e0be801f0422086454c417d94ea29cc10e8a76824f07f410181268037006c1b3809f9626029400b80ef07f9006e04f802503f60004055800d0b92097c1b385510aaa17042e3817d086a006c5908033030606f414a85ab07d5027e000802503f602ac04f82570b9215442aa85c706ce06c4063802d006e)) (q (ReplayFast.packedGroup 6 0x40e120810282cf21dc1618166830b053c5cd417d827a04ac214816082ef0d3c448416f827a09520b5c13d0f5903e607c87b682cf0d5443b837f014e1c54273869281bb0d5406e416180a221da0aec03f104505660fa848e824b23bc412812511cd04ae26181f8824b054c14040dd827a130c06e406383320db403141238bbe156a090c1c50dbd044633d81110546041204fc5070e120ab404f411986e60ae407984b7037904461b8853e820b21c41b884b7166903f65028a39041e24a2009c01302b22e0a071c0e30fe103e601f87d881e3233c464816f119503b623881e481c700fc42140dd860a1e2a06bc0ed01e2005a066c7c9051208ca063c30f063a054c1aa816506f9025e1728561012d03160ef8b74805718f4289867b005605842ee8662804b063c1828153127a0d4c01240978c261ec43c0404582a6143418781910c621bbc1a7821b06461c5438b8719027604dc17287050e160a2416487610bae0bfc192895d12d219344d589a9008a025c30685b704f103061b7846b0bea112c2598b6a817f0da42e2407580ea03f2056c1350bed02ae16482890ecd02a6072829c814f02dc1618b4e80ab0dac02a81bc814b0304203819b01ba02b2046c2c31611021e22684b516690206295868280430d5418284c7004101a631982070dfe1632028c0b7033d0086010838109b6152a023c643005500f6043873480570664294837110e2029c29f4025849e1142010c327060a0922002c1d31646133c2878269004a02a416c850f099e00843bf80048043074c59182690c3a00ac012802114fe2654002873f011a014455a893e800b074c591802b004a29fc4ca85af099e12042918ad9156a00141f588608057133c287826903a62c8c0fe85790aa615442ae8173007a00840a0846b14fe265424085230406191c19c88770b220cd4044402583a62c8c13484cf0a1e011c16f8995018a02d430e802114fe050423584810a4600941228081005604ac0a3402b80d200ac3114081899e143c05a861d0902148c2a9855903fa2dcc101402583a605045918269099e143c02382df132a031405a861d004211ac2408523166602ac10b40218042074c26781a9028229fc5918995004a020418088c510c2230c41d88a10b4618bc264835f0f0902060e98b23099e143c13480a9132a031443082d910c9008616c81d316462654134850f018a133c0108311010205640da80b5178a029459980bf044d02d605a85c2818b143c2678b7b041607f2055c9490ab217fc10140a9816a06142c78bbc814b0084188809d02b205140ae4025804a0e3c071402d824600b4090409d839a0c445ab408f902a204a03fc07f0412081c48c407f9226087c4cb405f922a264c10789a080932eac51f401b8a5e2032000c05f000201ac00d880d0a5e0122035c95311890176007833b067e196c340867d0cb20e541cc805d00d6230400d881111ee14040c7887f034a2cb409a80af016e1f7400680ab0f3601fc21a8b570fbd01ae02e867d000220fa030cb6107f90176000805f0d02012645e838d1075006e02f81910002003c00d838b0cfa0e6446280491075001e003806100ba28ea00dc1630552006a030c007144d017613189fa809318dc5a0835d0d9e28cc386832504ca099c1318a588037003c5bc400d801a006c4fd826f130500364f6871b12e900061b380010a260cfc052800f0d020e8c023875f095a06e427b83fb0a7a113c50380f301ca03445ba806b0092011c26781490d02003c2898b75001a023c4e68929027a0172024c8030f5a201c3f980b7058201841ef86b102090006035880d00d6039c02f800f00022304154835b0091000602f8191014a039c007833b067e140406f8751051208dc0d181a5026a02a4000809d054e196c32b81bd095a16144a688ba8153003c19f80af0fba05fc32c847f008e0e8a052c05f0732003c589833b05d2029450382950189029619d800f072202a416a80e7067e1d8c06380a500fe097c55c8064818f0cec0078b1305d20e6406240a98732003c589833b052209ea04ec2a70a520e8c05281bb037a011c12f84f10aaa05f2044c197013901ae1b3815b001e06e40c684ef037a04c4589852f01ce017c19d806b11822f2c5b080150d7a1f4445b87a70f5202dc28382890ec2069c09a8073004e1d8c42a889e80d7056c00781bd01ce017c4908bcb01e61f5c06b88b480bf0cec446400f86760cfc108806b001e070c0e680a901122244444882f0f96141c02f4089801e070c41d8191067e0cec108800f038602a40e6852f169a1b3c1448b81118202243eb40a990f221bc5c08828809b0d6c1af882e801f01ac19d833f06ee03dc06380cd001e0d6c1af8889105e04f40e387cb016e08740cf400f819a031c0358149067e0ddc07b800f072e0e4c1c4833b01f2277c054813d111218dc0c8804d064a20dc38881c703961b243f08089116d03e618680cd818e0cfc1bb806b01ee0e5c1c4839b06761ffc404863706b6141c26e8191009a0c943f68711038e1b2436887ac818f0844462406b8422231419f800f06760e5c1c9838900d61344269879b044e03343ff888711161dec0a98501018e20bc1f781c70f950336066863703220d6c490880b113e054c18680a9009a0c9441c870f038e175c09287d080d7145c3cd806b03d90336437892110e9) (ReplayFast.packedGroup 6 0x344079809109b2238a04ac80d0126025404fc10f1119025604a806906ee00a42a6861f0956140c08481990de21d6438e87530ec213140e08adf013e0c1c31486090ade126c2bf841d0f8a0ddc1b68383057e1a240ce857b0369027e1bb80290a9a187c0cc81c115be027c37887530ec2131448b82e6813f0ddc014854d0c3e15fc25586f10ea61d8426282e70c12126c04dc3a5028622a204ac095067a21e204ac109013602543eb409b8de21d4c3b084c505ce2b3446340958a061bc43a98761098a134c09b8ba90932126c47683a50285024e01488bc812302dc081819e811f032c28a84568113043c448406f8052220202cc5151759011e1bb83070bf500ae283850b11d100a6379802b10761994014830702ed00a60d98047012205e4014804780b2037445c40298cca00a402383070401011e02c806f117100a63da8161005100ae01580470052144c06281ac808f20ec014802b008e05ec02c815d1171011e01581c90052109446b8179005700ac023802901da016445c888d007e1fbc014867b06e60aa4183834f15a1011e02380ed0051011e02c88b90056057446b402b805203b4014863d0a2601642918377011e19ec1b781ff0f260aac33a81d5095612bc30f802b033204440238105067a02f427c82af04ba176443b84170c0e0222047c08f10ee024c16187e88127023c04a8093098205bc3dc409382fa208a047c33d00531bcc0478029109d01be18385bf06aa141c260876d0a822e7c38a87170e32139c31a8633027e04e4382832905121d8433581a50c5218ac2c380b10c222bac03781570a3d00a618380590052023c04981b306ee199404d85070252027c014808f01260ddc33280d90fcd027e2df88cb0eda04bc2a0409b81362342049c0591172023c0148167101e0d540a9816503cd023e2a3802880ef1304307815880531bcc014807706ee024c427822b01b100a6379808f00ee0254071809f018e023c03b809501a607241b980e5015206ec0de89c309ee053c25b84730cf217ac410813d061e00a4078409f811e01dc06680f90129023e3798077011e06cc427408f8de6023c03b809508fa024c0bc80c10fe20c1c42581530256147404f86b70d3e0e940d5879107820f0c54388470b42135423983f2812701dc06687e6811f0ddc3428077019a02543f5885303920a644e8812480ef1bcc04a80cd0236023c30785070982024c346822b060e079417380770f120a24164864b09ce141c42484110349024e3de860f0982048411a87ca811f046c04a8093019a01643da87ef06e607240bc80e50152270c239808e81b3036434284ef0359023e183807713c6023a066c6f3019a230a0b3c03f101d033604a80cd02ce20ec1bb81210689059e049880c819b0ddc063811b10a6033405c88ed0253144434281e2819b025428381b3019a236208dc0c7012a01641bb860f0d0a21440e28b90818f025447980931021025645c805980b2025404d888c80b31bcc063805901db031439c883a818b19ec462409586ee2e3441d81b300b1024604d881880b3031c1bb850f00b20254062867b101a20ec462830f01210256406830f018e025407688a90a16143c02c85b10fa6031c0b988c5067a059a02cc80d099a0c3c07680c7099e143c1bb88a100b220ec04888c50cf618e436e81290a4a18540ea811b02e222341a889431776218409a899105520eea02cc80d061e031c02c809583be05da02cc0ed101a05e445088a900b202543e98183017208f20b9c67b008d058619e81f481db0c1c1bb84cf018e05840768173118a024441d417386ee133c063816101da1fb40b9881082c308a40b087d282ef08144624161818e133c1bb8307034e03b4406817702c2031a0d3c377062a0c1c06381ef040620340d38177840a05da101c4cf0a1e1494063848113360cf420b87c110ed05de101871902ee0df2101c4cf0a1e137a0f7c307040607bc102c5bf111907be063867b040620340f788908407031c4068161867a21dc161816084031ee42df87ae81930df45878b44812b015c04a4059899e143c5eb80c9043201620fec67b04fd05162698144819f054c067401583860052033c40b00cd07ee26c83e683cb141415b41ab899a09b2019c50d006501d60e9807481171324045412f817206aa063cb1106ee031c0d48685025e07920fcc0cb12f1058618783830e2e1c64144876102c22a2c5a2417386ae09445cf817306f907d61aa83071742059a048c4cd031e15c41ab86090dea02420f3c1fb06f905ce09a8719094205cc3b08740818f1bcc06381c51075031e06381f51042079c40c41f5818e07d446a81ef8a1e133c0f741f5818e011444641ef83de0d0a0f3cb150465031e0f381f51042031c47941f5901a127c46241ef89be1c620f6c79b044d079e1bb81e7025e07520f3c1c903cb1bcc41d412f8366066409741df8cf6069a097c12f03830dbc141825c8373082c2d341b58b060a3a076c6dd0cf603b40ea41ab89ce247a0d3c37313b506761098bd282bf018c0af84b7095a045c15585170cae2e72038c07116b105160a2801882db174c460414381720f442704137828605145b04069867a21da010c0df0ea6175c3a783290e0a131c1aa830502a600843d982ff064e100c17d816d026e01a206cc1c101b1066e4088197840222420c9c5bd0bc1))) (q (q (ReplayFast.packedGroup 6 0x133c240800707c214445718523003e038433986750c42187c0dc81e90432002c02b806f0672068427c806108f6090c034406f83da092c034c59b07d621a200fc069005200e403381a90712003c1cb83930efa113c2678481000e0f842888ae30a46038433986750c42187c0dc81e9026a08640058057003e0ce40d084f9082a018423d82430b360fac1188858803f17ac0f6824b0b360fac00f80b7033e1b0421f882680d300a401c80670352003c47880290072019c0d48389001e0e5c1c9877d089e133c24084cd000e0f842888ae30a46038433986750c42187c2f5830d037207a409a821900ae01a419c81a109f20ffc35f884e80d3133c291887703da023c05b824b133e0b0443640678052001c0338001867e000443b406791720f8457d804f960a20f2026c637064900fe186880e800f14ac00340398042225c295867f000d00760a8818f0a85006e07282d28033013c0ba801c802b17f423d4007802a001c0008028800f005400388b90a0e006c09e8019007e09841a588b9027a058c0a486190072279c033804d0da9019e45c813d02c605240e589d88033006c00a8007003100fe4608077117d00e657d88c6803309841a58395073622e409e816302920c344e74007800e005400d88bd04c20d241a581a9072606a40e58005099e143c41d8019007e01a4267850f0a4609840f4864508ae00e201fc5d30fa900e605b830d135d006646387d709be1b140194007802a006401f826106960e6c1cc83490a46143c267800503da0504033808f051a0cd40034019802a006c037826106960e6c1a48363095a0e2c5e3864f072a058c1868039026a1ccc5b087d1003202dc0fc406f84c20d2c1cd834906c612b41c58bc70a520e64287800503da07c4033c48104c205fc00683330af2064a01cc6fd139e00e40a389f1006a09bc4bc406384c200041a4401b803622f201fc0631071006e46280150052006c044880d011601bc45c802b00ce01d401f88c280cf230c0e882610bca22a43e985cf00cd022e0e884d708c61e7c346818f11421f4c04588b080df07441308005134e07b406585e500dd0226000880d04c220ec221834880df0e640064069826a0132031c16d117d01360c7804d06061b043cc4015802a21dc19f8028809b0d7c232404780421f6a00ac015118900fe31780770982183c09a8225013a2e4a00ac8c30ba60134305804d002a008443e88950042226401f889300422b9c35b8329067a011a01fc4cf0042144c19e803e80c32c5c202404d802a00a402688bf118218bc28688750672222c0c8835b0d7a1e9c38682c903160c94177864d05ca159c2db86bd0f521a2c1ad8153061a1d6c17f85b90b16082408f404d9076013444188c702c60aa418681cb06ce0ce4525835b111d0136026806115f622e2030c4d5118a058c031850f00c1018e0e5850f04e60d9c58940618c120bbc26f879c809b231443b850d009a05a445c404d82c613341b381cb0a1e133c31782a90a1a2c4c139860916f608945c982d1016a0182023c6bd1109011609e830d13c100fe44286bd09be1ea200ac015007e011419f8874808b0054022803f90ee00fc2978028807f0cfc0124015802a21d400a87f7105a06cc1a44015807e011c0228839101608842778195002a22e446088bf052e222a023c03f067201160108894807f00fc022804700d2018c417883d009a1af40e78329159622e2034c83f00c7135c110836709de180c05140478fda2044407850d0c5e018c45c80471639018e0e583671626143c139860905de011e3cb83290d7a1ffa022c345007f00fc19c80210366211201fc339004900a60108896804b2004010c6f30126008441d809f00d20c3c0b1802906ee057c031818511710086049802100d20c3c1968355032d00860498069063a0094010883e804b1bc43a98761004a01a4187816300520ddc031814f17362d1445c860916520222012c025021e00fc0228024807f19240128069099a0c3c0a9803f09960d3c06487150e321c143b085d705f60bfc0858097135101160348029008a22fa012c025067a2232012c06f00d20c3c0a980250de22e6c3a787530eb222e438280cf0e3a0d34588806902a60c3c0b1802906ee045c2a681d90956137c27781c1008e0b8c1c1866f05fa0afc0f98aa0804b01a4012802911a601a40b1802906ee045c41c408980d20c3c256814f015a1612037c06f00d20224010833d11210226014833d111501be034816300de00840cd806f04b601a418781530de21d3c38287530bae1d843d9813b0042009401483770d0e058c18a8047107e2acc0ed80e5138a0264021406f805222fc0348029093e2302034c06f0de21d3c58c8aed00d220ea037c02900d20c1c129884c80d302242a48089101a01bc183835500d200a416584e709b6029c3f1406980d201be18380290b7e0424469406980d200a418385bf111501a61aa8029060e0db4332837706fa0b2c38a871709ce136c3178329051219ac0d285eb00d201bc19e825b059e023434387e505762b4407f822d12bd02361b6833d059e1a1c56340698cca00a41bb831315a201a43434089901a02540498089011a08ac3e9408d8de21d6438e808c8113024404481090fad024637887590d661c743a882890a02056c13b82c30da22cac22c845f070606341a68301037e) (ReplayFast.packedGroup 6 0x70c0ad805506ce001c2dd818d0386056c0988b1300060c440428009001601ec006813500e5003600381c30b7606340ad81bd162614040d182890ea214cc06b86768017001c0ad85010312060425d81350525000e1b3800d0722001c006800303862c4c0ad81bd0a5216ec278801908860ba400480f50a56002c079890116c201f423c8a43141a0be452b400b800e003400181c31626056c09881bd0096009429485bb09e200641ca804880070d9c003800d0386056c29485bb037a13c4001839d0536006c50b8ba3126a083c0088a6a8007001c221800d03862c4c17485bb09ee13d427884ef02b604c40de800901ea14a429580f301de005c54488b90006240400a800b006e00ec0f5802708f1002e48080f50a56007423c847709b2009c1d983f9018604d401a84b30562002c21a860910ae120c091401d872a299200ac5af059a0e7c1f28027006a07aa001c0070386056c2dd81bd01e62c4c09880ef002e0024006800309e214a4295801501ea07740088037007603f400e802701fe040423c8022802b0e5457b40118b5e13642ca4003800e16ec27881c302b606f407a85290a56014c079822f159e136433b847914c628dc001821f10c100361b380070386056c294852b0b762c4c0de813109e20044025800d002a0a6c00d8065004b00c400b401b857e0344004850105a2215c07980b71202041a00ac3a30d06017419f885703c22192006c00d0b5d004600381c302b606f406881311626002422185010a5606240c08b0b09a616bc0a583d30076004415f829b00ca0b4442b80f3016e19dc08340118746002c4328683067e215a004c0090fa50036166839f03f50026439800780520024006880d01be1d4c2eb87610ea21cbc008819901ce001c295801b002a054c4d58ae713520c342d088b900b60a1426883f711560e9439b82a11165006e004880d01be1d4c2eb87610ea22c1c003852b0eca22e418f8153058a26ac4d488a10b42016c14284d101360fda008c80d001a039c00387d31686004445c4015858a228a008c4c7118622340998153058a0c7c45482851141003e255861f08550036007833b0019003e2808007101a131c00a80df0ea6175c0068011001e006a008c0df0ea6175c1628ae700222292007c501001e203200dc2c515ce221c008c01111710036461800d001214ac34188c506ce0ce40cc880d01be1d44144874f06521d4c003862f0cce17ac00d80f3021a2cd40438025095a13ac26f401b8552037c3a985d70a562e6445c88b108b20c7c0938ad3026a2f6a006c80d001a131c280888f06ea231a00ac7cb06ea1f5a006c8c50012018c006888c80131f4c003c029038e1ccc00481c70232001c0e3800906d62c4c174880d01be1d4415484c701ce22c400a888d11520c7c0c886311206044a00ac2a90a02146c44788ab007e06442008a411496240c190869a800f002440680df0ea6175c3a88b0701ce230c3b28287024e001c07d40098052071c00d800906ce2f2c3e382d9162612b4277818d05520e8c32b8b95173a22e2004c01b038e0d9c39980e505b20054227800911720ad445683a30e9e0cfc02e83290ff1006e0e387330102071c280802b06ce03945e587c705b20e8c00a814f031a0d24180844f0f1e02843a8805b0512159400d402b85b2204428081c706ce039400a844f0ffe00241ad8637036e22e2012c021117203dc09e80508013071c1b38bcb00121f1a00cc3110031007e021812680271214009401d80fe017a00ac02d01b5004628b84d109bd003e2638374801b0644286835b0c5e1af43d382890e1a0b243d1895d009a0bbc32680b10ff5002e130817f16620032004c4ef095a0472003c1350c12016445c40058052001c4a980390016001c0148009001e001445c825907c2007c0088015122e213c472801d11e100560048029000a186400a401f800e00a400480050c3222e41f08015009e203a00ac029000a22e40e9860f0029003e0028619117209641f0801f001e16bc29c88ab03622b72007c1d30622088a004c0070052002c01c85230012144c31c833b067e003c0a6860b0a7607f425386fb06c100260128029007200244d3861903a2002c015802f007a15bc00a403d80520ce400383e1017220ec0c781a50ffa2232017c025005200e400489a703a2002c06588770176186448b8984804b00a401c800903a2269c0058619115606c45384009800e00a400580390a4600243be81a9099e143c1c480e10ce619d4259861f03d202fc10c848108ea102427c812d173a00bc218827d0c2d0026003802907c2002c01c88b901c2007c01280bf0011009615a81490c321b5402287ee801300943d68009100d007e41a801f100900960c782a5009d007e0c782a5115500760aa8078802b00e4538400b803a008428880390016135c292844f0a6a01b40d68ae3008e236c46e80d5002900760108039001614440f1806d108900561e184c90a42055401e400b802a00e400589d103a6009200ac039001627440e481d308e21df445c802108920074418400b807200a4005853509562e3c003400b901a00a4003851100722b8c2918067090206a42678393072e003c1c4801f01c219cc33a86210c3e06e40f4800b00ae01a401d8015088e018427c40698496166c1f587be803f00a401c806703520e2400783970726)) (q (ReplayFast.packedGroup 4 0x4ec0d280b3003d00060108897001a21dc00887d30002073446184ff000e063c26985d3118a149c08a875105b207fc14480ab10fe06944548135015e029402080e9028a1454007801300e10046014800d10ee005446184ff00660a2411f8010802b0d94462877b0023203400888c30042225c1b28443118a1b4c41d4011901a00a4221883b001a21dc08a8751051200ca006c33f000a22f419c800b8016000c42781af11aa002e00483791119001e0038953117212f428085310e9e002418188c4800f230c45c84bd0a02002c00385310ea20a240048033067221da003c8b9097a000c28085310e9e2c64003888f169a20f2003c88d001a22e425e85010a621d441648003000e1b544b4400d971222e2005c00b001a00541b280110da61f5a00ac8b9001a15bc30c8011002a12f423e851b0faa26b408a81f7074a1d3c3a981350ec2055418587450c4e18a43df85a1079e0c040c34015800614ac0a481d702d6275a008c0030f75003645c8009001612f4280800d06ca1674462400d917200245728751051221fc00888b915ca1d4c3b0800d06022d44461400d826a07340c080830019004645c8009172e03ac45c400d839a186409a809d122e16bc5c98a688017223445c8b890013000c41d40079082000e0148003000e110c4464003800e) (q (ReplayFast.packedGroup 1 0xa400480030002002a001c00310761b4c03540018042225c280818f000220342638151001a21dc18e8bcd163e1d3c3a887530e0a0a243b085d7024e) (ReplayFast.packedGroup 0 0x400288bc8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18848 : (runProg 6 (evenMask 217) (s18848,get4 s18848 0) p18848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h56 h60 h64 h78 h87 h90 h91 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u17 := (R (R (R (R Z4453 u26 26) u56 56) u90 90) u120 120)
  have u81 := (R (R (R (R Z4454 u26 26) u56 56) u90 90) u120 120)
  have u33 := (R (R (R (R Z4455 u26 26) u56 56) u90 90) u120 120)
  have u97 := (R (R (R (R Z4456 u26 26) u56 56) u90 90) u120 120)
  have u14 := (R (R (R (R (R Z5123 u26 26) u56 56) u78 78) u90 90) u120 120)
  have good : Claims4 f s18848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4981 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R (R Z7306 u16 16) u64 64),Z992,Z992⟩,(R u45 Z1892 45),(R u113 Z2928 113)⟩,⟨⟨Z184,(R (R Z5499 u56 56) u120 120),Z184,Z184⟩,⟨(R u94 Z1132 94),Z7429,(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u109 (R u107 Z2129 107) 109),Z3306⟩,⟨⟨Z369,(R Z6245 u16 16),Z369,Z369⟩,Z1413,(R u45 (R u14 Z2333 14) 45),Z3557⟩,⟨⟨Z612,(R Z6927 u16 16),Z612,Z612⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2557 113),Z3842⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5052 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,(R Z7325 u16 16),Z1016,Z1016⟩,Z1984,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5621 u26 26) u56 56) u90 90) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1183 87),Z7527,(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u43 Z2214 43),Z3351⟩,⟨⟨Z403,Z6758,Z403,Z403⟩,Z1479,(R u45 (R u43 Z2395 43) 45),Z3632⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z6977,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1671,Z2628,Z3879⟩⟩,⟨⟨⟨Z87,(R (R Z5264 u56 56) u120 120),Z87,Z87⟩,⟨Z1034,(R Z7343 u16 16),Z1034,Z1034⟩,Z2021,(R u109 Z3145 109)⟩,⟨⟨Z277,(R (R Z5646 u26 26) u90 90),Z277,Z277⟩,⟨Z1213,Z7647,Z1213,Z1213⟩,(R u60 (R u43 Z2245 43) 60),Z3451⟩,⟨⟨(R Z483 u26 26),(R Z6792 u64 64),(R Z483 u26 26),(R Z483 u26 26)⟩,(R u94 (R (R Z1566 u78 78) u90 90) 94),Z2486,Z3710⟩,⟨⟨Z808,(R Z7060 u16 16),Z808,Z808⟩,Z1784,(R u113 Z2714 113),Z4793⟩⟩,⟨⟨⟨Z160,(R (R (R (R Z5348 u26 26) u56 56) u90 90) u120 120),Z160,Z160⟩,⟨Z1095,(R Z7381 u16 16),Z1095,Z1095⟩,(R Z2072 u56 56),(R u94 Z3204 94)⟩,⟨⟨(R u87 Z332 87),(R (R Z5798 u56 56) u120 120),(R u87 Z332 87),(R u87 Z332 87)⟩,(R Z1253 u120 120),(R u45 Z2307 45),Z3495⟩,⟨⟨(R u107 Z556 107),Z6863,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u87 Z1600 87),(R u49 Z2524 49),Z3771⟩,⟨⟨(R (R Z905 u17 17) u26 26),Z7255,(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,Z1863,(R Z2782 u120 120),(R (R Z4890 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4985 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z996,(R Z7310 u16 16),Z996,Z996⟩,(R Z1939 u97 97),Z2946⟩,⟨⟨Z189,(R (R Z5602 u26 26) u90 90),Z189,Z189⟩,⟨(R u94 Z1139 94),Z7445,(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z2175,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z380,(R (R Z6289 u16 16) u64 64),Z380,Z380⟩,(R u27 Z1421 27),(R u45 Z2337 45),Z3575⟩,⟨⟨Z616,Z6933,Z616,Z616⟩,(R u94 Z1654 94),(R u49 Z2578 49),Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5209 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1021,(R Z7329 u16 16),Z1021,Z1021⟩,Z1988,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5628 u26 26) u56 56) u90 90) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1187 87),Z7568,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2228 107),Z3378⟩,⟨⟨(R u1 Z414 1),(R Z6767 u16 16),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u94 Z1494 94),(R u109 (R u107 Z2421 107) 109),Z3639⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z6991 u64 64),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,(R Z1752 u33 33),(R (R Z2676 u120 120) u124 124),Z3883⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5288 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1040,(R (R Z7352 u16 16) u64 64),Z1040,Z1040⟩,Z2046,Z3158⟩,⟨⟨(R Z295 u78 78),Z5723,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z7672 u64 64),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,(R u60 (R u43 Z2250 43) 60),Z3456⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z6801,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u49 Z2496 49),Z3733⟩,⟨⟨Z812,(R Z7174 u16 16),Z812,Z812⟩,(R u107 Z1819 107),(R u113 Z2725 113),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z5399 u56 56) u120 120),Z164,Z164⟩,⟨Z1101,(R Z7390 u16 16),Z1101,Z1101⟩,Z2082,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u87 Z336 87),(R (R Z5824 u56 56) u120 120),(R u87 Z336 87),(R u87 Z336 87)⟩,(R (R (R Z1301 u81 81) u90 90) u91 91),(R u45 Z2312 45),Z3501⟩,⟨⟨(R Z587 u16 16),Z6872,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u87 Z1607 87),(R u49 Z2528 49),Z3794⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z7293 u16 16),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,Z1876,(R Z2786 u120 120),(R (R Z4900 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4990 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,(R Z7316 u16 16),Z1000,Z1000⟩,Z1962,(R u60 Z2960 60)⟩,⟨⟨Z193,(R (R Z5607 u26 26) u90 90),Z193,Z193⟩,⟨(R u87 Z1175 87),(R Z7478 u64 64),(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2199,Z3321⟩,⟨⟨Z392,(R Z6715 u16 16),Z392,Z392⟩,Z1456,(R u109 Z2357 109),Z3595⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z6945 u64 64),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,(R u94 Z1662 94),(R u113 Z2602 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5237 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1026,(R Z7333 u16 16),Z1026,Z1026⟩,Z1992,(R u45 Z3115 45)⟩,⟨⟨(R u14 Z249 14),(R (R (R (R Z5634 u26 26) u56 56) u90 90) u120 120),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u87 Z1191 87),Z7593,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2234 107),Z3394⟩,⟨⟨(R u65 Z446 65),(R Z6775 u16 16),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u94 Z1499 94),(R (R Z2458 u16 16) u64 64),Z3675⟩,⟨⟨Z750,(R Z7015 u64 64),Z750,Z750⟩,Z1768,(R (R Z2680 u120 120) u124 124),Z4743⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5309 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1063 u17 17) u23 23),(R Z7358 u16 16),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,Z2050,(R u94 Z3188 94)⟩,⟨⟨Z300,Z5741,Z300,Z300⟩,⟨(R u87 Z1229 87),(R Z7747 u64 64),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u107 Z2270 107),Z3463⟩,⟨⟨(R u43 Z519 43),Z6823,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1575,(R u113 Z2507 113),Z3759⟩,⟨⟨Z822,(R Z7180 u16 16),Z822,Z822⟩,Z1844,(R Z2755 u56 56),(R (R Z4833 u26 26) u90 90)⟩⟩,⟨⟨⟨Z172,(R (R Z5433 u26 26) u90 90),Z172,Z172⟩,⟨Z1108,(R (R Z7397 u16 16) u64 64),Z1108,Z1108⟩,Z2090,Z3258⟩,⟨⟨Z344,(R (R Z5848 u56 56) u120 120),Z344,Z344⟩,(R (R Z1306 u81 81) u91 91),(R u109 Z2324 109),Z3519⟩,⟨⟨Z593,(R Z6918 u16 16),Z593,Z593⟩,Z1614,(R u113 Z2549 113),Z3813⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R Z7297 u16 16),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,Z1882,(R u87 Z2828 87),Z4935⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5008 u56 56) u120 120),Z35,Z35⟩,⟨Z1004,(R Z7320 u16 16),Z1004,Z1004⟩,Z1975,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨(R u1 Z206 1),(R (R Z5616 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1179 87),Z7507,(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2204,Z3325⟩,⟨⟨Z397,Z6726,Z397,Z397⟩,(R (R Z1464 u91 91) u124 124),(R u109 Z2363 109),Z3616⟩,⟨⟨(R u109 Z660 109),Z6959,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u94 Z1666 94),(R u113 Z2613 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5242 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,(R Z7338 u16 16),Z1030,Z1030⟩,Z2006,(R u109 Z3134 109)⟩,⟨⟨(R u14 Z262 14),(R (R (R (R Z5639 u26 26) u56 56) u90 90) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u87 Z1195 87),(R Z7642 u64 64),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u107 Z2241 107),Z3433⟩,⟨⟨(R u14 Z466 14),Z6781,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u94 Z1547 94),Z2482,Z3688⟩,⟨⟨Z773,(R Z7054 u16 16),Z773,Z773⟩,Z1775,(R u49 Z2694 49),Z4750⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5341 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1068 u17 17) u23 23),(R Z7373 u16 16),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,Z2058,(R u94 Z3199 94)⟩,⟨⟨(R Z323 u23 23),Z5752,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1235 87),(R Z7814 u64 64),(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u107 Z2277 107),Z3488⟩,⟨⟨(R u107 Z542 107),Z6842,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u27 Z1584 27),(R u113 Z2515 113),Z3764⟩,⟨⟨(R Z826 u78 78),(R (R Z7187 u16 16) u64 64),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1853,Z2768,Z4857⟩⟩,⟨⟨⟨Z179,(R (R Z5442 u26 26) u90 90),Z179,Z179⟩,⟨(R u94 Z1126 94),(R Z7410 u64 64),(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R Z2100 u120 120),Z3263⟩,⟨⟨Z356,(R Z6234 u16 16),Z356,Z356⟩,(R u27 Z1371 27),(R u109 Z2328 109),Z3546⟩,⟨⟨Z605,(R Z6922 u16 16),Z605,Z605⟩,Z1630,(R u113 Z2553 113),Z3820⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R Z7302 u16 16),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z1887,Z2893,Z4955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4982 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z993,(R Z7307 u16 16),Z993,Z993⟩,(R u109 Z1918 109),(R u113 Z2934 113)⟩,⟨⟨Z185,(R (R Z5504 u56 56) u120 120),Z185,Z185⟩,⟨(R u94 Z1135 94),Z7430,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u109 (R u107 Z2140 107) 109),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R Z374 u16 16),(R Z6253 u16 16),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u27 Z1418 27),(R u45 Z2334 45),Z3559⟩,⟨⟨Z613,(R Z6928 u16 16),Z613,Z613⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2558 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5053 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,(R Z7326 u16 16),Z1017,Z1017⟩,Z1985,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u65 Z231 65),(R (R Z5623 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1184 87),(R Z7530 u64 64),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u43 Z2223 43),Z3357⟩,⟨⟨Z404,(R Z6764 u16 16),Z404,Z404⟩,(R Z1489 u30 30),(R u109 (R u107 Z2409 107) 109),Z3633⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z6978,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,Z1676,(R u60 Z2648 60),Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5266,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1036,(R Z7347 u16 16),Z1036,Z1036⟩,Z2038,(R u109 Z3147 109)⟩,⟨⟨Z285,(R (R (R (R Z5648 u26 26) u56 56) u90 90) u120 120),Z285,Z285⟩,⟨Z1215,Z7648,Z1215,Z1215⟩,(R u43 Z2246 43),Z3452⟩,⟨⟨Z489,Z6794,Z489,Z489⟩,(R u94 (R Z1567 u90 90) 94),(R u49 Z2490 49),Z3713⟩,⟨⟨Z809,(R (R Z7067 u16 16) u64 64),Z809,Z809⟩,(R u43 Z1789 43),(R u113 Z2718 113),(R (R Z4795 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R Z5351 u26 26) u90 90),Z161,Z161⟩,⟨Z1096,(R Z7383 u16 16),Z1096,Z1096⟩,Z2077,Z3205⟩,⟨⟨Z333,Z5801,Z333,Z333⟩,Z1254,(R u45 Z2308 45),Z3496⟩,⟨⟨Z565,Z6869,Z565,Z565⟩,Z1601,(R u49 Z2525 49),Z3773⟩,⟨⟨(R Z906 u17 17),(R Z7256 u64 64),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1866,(R Z2783 u120 120),(R (R Z4894 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4986 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,(R Z7313 u16 16),Z997,Z997⟩,Z1943,(R u60 Z2947 60)⟩,⟨⟨Z190,(R (R Z5603 u26 26) u90 90),Z190,Z190⟩,⟨Z1140,Z7448,Z1140,Z1140⟩,Z2176,Z3317⟩,⟨⟨Z382,(R Z6489 u64 64),Z382,Z382⟩,(R u60 (R u27 Z1422 27) 60),(R u45 (R u14 Z2338 14) 45),Z3589⟩,⟨⟨Z617,Z6934,Z617,Z617⟩,(R u94 Z1655 94),(R u49 Z2579 49),Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5211,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1022,(R Z7330 u16 16),Z1022,Z1022⟩,Z1989,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z5630 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1188 87),Z7574,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2229 107),Z3382⟩,⟨⟨(R u65 Z434 65),(R Z6769 u16 16),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u94 Z1495 94),Z2435,Z3641⟩,⟨⟨Z724,Z6993,Z724,Z724⟩,(R Z1754 u33 33),(R Z2677 u120 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5296,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1041,(R Z7354 u16 16),Z1041,Z1041⟩,Z2047,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z297 u78 78),Z5730,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1225 u23 23) u56 56),Z7693,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,(R u43 Z2251 43),Z3458⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z6805 u64 64),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u49 Z2499 49),Z3735⟩,⟨⟨Z813,(R Z7175 u16 16),Z813,Z813⟩,(R Z1833 u97 97),(R u113 Z2726 113),(R (R Z4827 u26 26) u90 90)⟩⟩,⟨⟨⟨Z165,(R (R Z5408 u56 56) u120 120),Z165,Z165⟩,⟨Z1102,(R (R Z7391 u16 16) u64 64),Z1102,Z1102⟩,Z2084,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u87 Z340 87),Z5830,(R u87 Z340 87),(R u87 Z340 87)⟩,(R (R (R Z1302 u81 81) u90 90) u91 91),(R u109 Z2315 109),Z3505⟩,⟨⟨(R Z588 u16 16),(R Z6873 u64 64),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1608,(R u49 Z2529 49),Z3799⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z7294 u16 16),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,Z1877,Z2787,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5003,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,(R Z7317 u16 16),Z1001,Z1001⟩,Z1965,(R Z2971 u26 26)⟩,⟨⟨Z194,(R (R Z5611 u26 26) u90 90),Z194,Z194⟩,⟨(R u87 Z1176 87),(R Z7485 u64 64),(R u87 Z1176 87),(R u87 Z1176 87)⟩,Z2201,Z3322⟩,⟨⟨Z393,Z6717,Z393,Z393⟩,(R (R (R Z1461 u90 90) u91 91) u124 124),(R u109 Z2358 109),Z3613⟩,⟨⟨(R u45 Z634 45),Z6947,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u94 Z1663 94),(R u113 Z2603 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5238 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R Z7335 u16 16),Z1027,Z1027⟩,Z1993,(R u45 Z3117 45)⟩,⟨⟨(R u14 Z255 14),(R (R Z5636 u26 26) u90 90),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u87 Z1192 87),(R Z7596 u64 64),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2238 107),Z3399⟩,⟨⟨(R u65 Z449 65),(R Z6777 u16 16),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 Z1500 94),(R (R Z2459 u16 16) u64 64),Z3680⟩,⟨⟨Z758,(R Z7033 u64 64),Z758,Z758⟩,Z1770,Z2681,Z4745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5312,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1064 u17 17) u23 23),(R Z7360 u16 16),(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,Z2051,(R u94 Z3191 94)⟩,⟨⟨Z305,(R (R Z5743 u56 56) u120 120),Z305,Z305⟩,⟨(R u87 Z1230 87),(R Z7758 u64 64),(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u107 Z2272 107),Z3464⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z6824,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,(R u27 Z1578 27),(R u113 Z2508 113),Z3760⟩,⟨⟨Z823,(R Z7183 u16 16),Z823,Z823⟩,Z1847,(R Z2756 u56 56),(R (R (R (R Z4834 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z175,(R (R Z5435 u26 26) u90 90),Z175,Z175⟩,⟨Z1111,Z7399,Z1111,Z1111⟩,Z2093,Z3260⟩,⟨⟨(R u87 Z346 87),(R (R Z5871 u56 56) u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u27 Z1361 27),(R u109 Z2325 109),Z3521⟩,⟨⟨Z594,(R Z6919 u16 16),Z594,Z594⟩,(R u87 Z1618 87),(R u113 Z2550 113),Z3816⟩,⟨⟨Z936,(R Z7299 u16 16),Z936,Z936⟩,Z1884,(R u87 Z2831 87),(R (R Z4939 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5023,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z7321 u16 16),Z1005,Z1005⟩,Z1976,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z5617 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1180 87),(R Z7511 u64 64),(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2205,Z3327⟩,⟨⟨Z399,(R Z6730 u64 64),Z399,Z399⟩,(R (R Z1465 u90 90) u124 124),(R u45 (R u43 Z2383 43) 45),Z3618⟩,⟨⟨(R u109 Z664 109),Z6961,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u94 Z1667 94),(R u113 Z2614 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5243 u26 26) u56 56) u90 90) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,(R Z7339 u16 16),Z1031,Z1031⟩,Z2017,(R u109 Z3139 109)⟩,⟨⟨(R u14 Z267 14),(R (R Z5642 u26 26) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u87 Z1196 87),Z7644,(R u87 Z1196 87),(R u87 Z1196 87)⟩,Z2242,Z3434⟩,⟨⟨(R u14 Z470 14),Z6783,(R u14 Z470 14),(R u14 Z470 14)⟩,(R u94 Z1549 94),Z2483,Z3691⟩,⟨⟨Z774,(R Z7055 u16 16),Z774,Z774⟩,(R Z1780 u97 97),(R u113 Z2708 113),(R (R Z4771 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5344 u26 26) u90 90),Z141,Z141⟩,⟨(R u87 Z1070 87),(R (R Z7376 u16 16) u64 64),(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2062,(R u94 Z3200 94)⟩,⟨⟨Z328,(R (R Z5757 u56 56) u120 120),Z328,Z328⟩,⟨Z1238,(R Z7817 u64 64),Z1238,Z1238⟩,(R u45 Z2300 45),Z3489⟩,⟨⟨(R u107 Z545 107),(R Z6847 u64 64),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u27 Z1585 27),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3765⟩,⟨⟨(R Z829 u78 78),Z7228,(R Z829 u78 78),(R Z829 u78 78)⟩,Z1856,Z2770,(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨Z181,Z5459,Z181,Z181⟩,⟨(R u94 Z1129 94),Z7411,(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R Z2101 u120 120),Z3293⟩,⟨⟨Z359,(R Z6236 u16 16),Z359,Z359⟩,(R (R u27 Z1383 27) u59 59),(R u45 Z2330 45),Z3547⟩,⟨⟨Z606,(R Z6924 u16 16),Z606,Z606⟩,(R (R Z1647 u30 30) u64 64),(R u113 Z2554 113),Z3823⟩,⟨⟨Z989,(R Z7303 u16 16),Z989,Z989⟩,Z1888,(R u49 Z2902 49),(R (R Z4962 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4983 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z994,(R Z7308 u16 16),Z994,Z994⟩,(R u109 Z1924 109),(R u113 Z2937 113)⟩,⟨⟨Z187,(R (R Z5598 u26 26) u90 90),Z187,Z187⟩,⟨(R u94 Z1136 94),(R Z7433 u64 64),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u109 (R u107 Z2141 107) 109),(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z376,(R Z6261 u16 16),Z376,Z376⟩,(R u27 Z1419 27),(R u45 Z2335 45),Z3572⟩,⟨⟨Z614,(R Z6930 u16 16),Z614,Z614⟩,(R u94 Z1652 94),Z2575,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,(R Z7327 u16 16),Z1018,Z1018⟩,Z1986,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z232 65),(R (R Z5624 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1185 87),(R Z7545 u64 64),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R (R u43 Z2225 43) u59 59),Z3359⟩,⟨⟨Z405,(R Z6765 u16 16),Z405,Z405⟩,(R Z1490 u30 30),(R u109 (R u107 Z2419 107) 109),Z3635⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z6981 u64 64),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,Z1731,(R Z2651 u56 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5273 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1037,(R Z7348 u16 16),Z1037,Z1037⟩,Z2041,(R u109 Z3150 109)⟩,⟨⟨Z289,(R (R (R (R Z5649 u26 26) u56 56) u90 90) u120 120),Z289,Z289⟩,⟨(R Z1222 u23 23),(R Z7651 u64 64),(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u60 (R u43 Z2248 43) 60),Z3454⟩,⟨⟨Z500,Z6796,Z500,Z500⟩,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u49 Z2491 49),Z3716⟩,⟨⟨Z810,(R Z7136 u64 64),Z810,Z810⟩,(R u107 Z1815 107),(R u113 Z2719 113),(R (R Z4800 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,Z5384,Z162,Z162⟩,⟨Z1098,(R (R Z7387 u16 16) u64 64),Z1098,Z1098⟩,Z2079,Z3211⟩,⟨⟨(R u87 Z334 87),(R (R Z5812 u56 56) u120 120),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u27 Z1267 27),(R u45 Z2310 45),Z3498⟩,⟨⟨Z579,Z6870,Z579,Z579⟩,Z1602,(R u49 Z2526 49),Z3774⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R Z7271 u64 64),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,Z1869,(R Z2784 u120 120),Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4987 u26 26) u56 56) u90 90) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,(R Z7314 u16 16),Z998,Z998⟩,Z1955,(R u60 Z2957 60)⟩,⟨⟨Z191,(R (R (R (R Z5604 u26 26) u56 56) u90 90) u120 120),Z191,Z191⟩,⟨(R u94 Z1141 94),(R Z7452 u64 64),(R u94 Z1141 94),(R u94 Z1141 94)⟩,Z2177,Z3318⟩,⟨⟨Z386,(R Z6566 u64 64),Z386,Z386⟩,(R u60 (R u27 Z1423 27) 60),(R u45 (R u14 Z2339 14) 45),Z3591⟩,⟨⟨Z618,Z6936,Z618,Z618⟩,Z1656,(R u49 Z2588 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5218 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z7331 u16 16) u64 64),Z1023,Z1023⟩,Z1990,Z3105⟩,⟨⟨Z244,(R (R Z5631 u26 26) u90 90),Z244,Z244⟩,⟨(R u87 Z1189 87),Z7578,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2230 107),Z3388⟩,⟨⟨(R u65 Z437 65),(R Z6773 u16 16),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1497 94),(R Z2456 u64 64),Z3654⟩,⟨⟨(R Z746 u16 16),Z6997,(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1755 u33 33),(R Z2678 u124 124),(R (R Z4738 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5303 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R Z7355 u16 16),Z1042,Z1042⟩,Z2048,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z298 u78 78),Z5733,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z7711 u64 64),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,(R u60 (R u43 Z2252 43) 60),Z3460⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z6812,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,Z1572,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3756⟩,⟨⟨Z820,(R Z7176 u16 16),Z820,Z820⟩,Z1837,Z2734,(R (R Z4829 u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z5413 u56 56) u120 120),Z166,Z166⟩,⟨Z1105,(R Z7393 u16 16),Z1105,Z1105⟩,Z2086,Z3238⟩,⟨⟨Z341,(R (R Z5834 u56 56) u120 120),Z341,Z341⟩,(R (R (R Z1304 u81 81) u90 90) u91 91),(R u109 Z2316 109),Z3506⟩,⟨⟨(R Z590 u16 16),(R Z6901 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u87 Z1612 87),(R u49 Z2530 49),Z3800⟩,⟨⟨(R Z932 u81 81),(R Z7295 u16 16),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1879,(R (R Z2809 u23 23) u56 56),(R (R Z4924 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5004,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,(R Z7318 u16 16),Z1002,Z1002⟩,Z1970,Z2989⟩,⟨⟨(R u1 Z195 1),(R (R Z5612 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1177 87),(R Z7500 u64 64),(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2202,Z3323⟩,⟨⟨Z394,Z6719,Z394,Z394⟩,(R (R (R Z1462 u90 90) u91 91) u124 124),(R u109 Z2360 109),Z3614⟩,⟨⟨(R u109 Z657 109),Z6949,(R u109 Z657 109),(R u109 Z657 109)⟩,(R u94 Z1664 94),(R u113 Z2604 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5239 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1028,(R Z7336 u16 16),Z1028,Z1028⟩,Z1994,(R u45 Z3119 45)⟩,⟨⟨(R u14 Z256 14),(R (R Z5637 u26 26) u90 90),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u87 Z1193 87),(R Z7611 u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2239 107),Z3417⟩,⟨⟨Z459,(R (R Z6778 u16 16) u64 64),Z459,Z459⟩,(R u94 Z1501 94),(R (R Z2460 u16 16) u64 64),Z3683⟩,⟨⟨Z761,(R Z7037 u16 16),Z761,Z761⟩,Z1772,(R u49 Z2682 49),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5314 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z7361 u16 16) u64 64),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,Z2053,(R u94 Z3193 94)⟩,⟨⟨Z309,(R (R Z5748 u56 56) u120 120),Z309,Z309⟩,⟨(R u87 Z1232 87),(R Z7765 u64 64),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u107 Z2273 107),Z3465⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z6828 u64 64),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,(R u27 Z1579 27),(R u113 Z2511 113),Z3762⟩,⟨⟨(R Z824 u78 78),(R Z7184 u16 16),(R Z824 u78 78),(R Z824 u78 78)⟩,Z1849,(R Z2757 u56 56),(R (R Z4836 u26 26) u90 90)⟩⟩,⟨⟨⟨Z176,(R (R Z5438 u26 26) u90 90),Z176,Z176⟩,⟨Z1114,Z7401,Z1114,Z1114⟩,(R Z2098 u120 120),Z3261⟩,⟨⟨Z353,Z6006,Z353,Z353⟩,(R u27 Z1362 27),(R u109 Z2326 109),Z3525⟩,⟨⟨Z599,(R Z6920 u16 16),Z599,Z599⟩,(R Z1621 u91 91),(R u113 Z2551 113),Z3817⟩,⟨⟨(R u27 Z956 27),(R Z7300 u16 16),(R u27 Z956 27),(R u27 Z956 27)⟩,Z1885,(R u87 Z2833 87),Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5032 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1007,(R Z7322 u16 16),Z1007,Z1007⟩,Z1979,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R u65 Z225 65),(R (R Z5619 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1181 87),(R Z7521 u64 64),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2206,Z3328⟩,⟨⟨Z400,(R Z6732 u16 16),Z400,Z400⟩,Z1466,(R u45 (R u43 Z2393 43) 45),Z3619⟩,⟨⟨(R Z665 u78 78),Z6967,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1669,(R u113 Z2616 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5245 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z7341 u16 16),Z1032,Z1032⟩,Z2018,(R u109 Z3141 109)⟩,⟨⟨Z270,(R (R (R (R Z5643 u26 26) u56 56) u90 90) u120 120),Z270,Z270⟩,⟨(R u87 Z1199 87),Z7645,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u43 Z2243 43),Z3437⟩,⟨⟨(R u14 Z472 14),Z6787,(R u14 Z472 14),(R u14 Z472 14)⟩,(R u94 Z1554 94),Z2484,Z3707⟩,⟨⟨Z775,(R Z7056 u16 16),Z775,Z775⟩,(R Z1781 u97 97),(R u113 Z2712 113),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨Z158,(R (R Z5346 u26 26) u90 90),Z158,Z158⟩,⟨(R u87 Z1082 87),(R Z7378 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2064,(R u94 Z3202 94)⟩,⟨⟨(R u87 Z329 87),(R (R Z5770 u56 56) u120 120),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1241,(R Z7848 u64 64),Z1241,Z1241⟩,(R u45 Z2301 45),Z3491⟩,⟨⟨(R u107 Z547 107),Z6857,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1588,Z2522,Z3767⟩,⟨⟨Z883,(R Z7237 u64 64),Z883,Z883⟩,Z1859,Z2777,Z4870⟩⟩,⟨⟨⟨Z182,(R (R Z5469 u56 56) u120 120),Z182,Z182⟩,⟨(R u94 Z1130 94),Z7419,(R u94 Z1130 94),(R u94 Z1130 94)⟩,(R u45 (R u43 Z2103 43) 45),Z3294⟩,⟨⟨Z360,(R Z6242 u16 16),Z360,Z360⟩,(R (R u27 Z1384 27) u59 59),(R u45 Z2331 45),Z3553⟩,⟨⟨Z607,(R Z6925 u16 16),Z607,Z607⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2555 113),Z3825⟩,⟨⟨Z990,(R Z7304 u16 16),Z990,Z990⟩,Z1889,(R u113 Z2921 113),Z4965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4984 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z995,(R Z7309 u16 16),Z995,Z995⟩,(R u109 Z1925 109),Z2942⟩,⟨⟨Z188,(R (R Z5599 u26 26) u90 90),Z188,Z188⟩,⟨(R u94 Z1138 94),Z7434,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z2155,(R Z3313 u124 124)⟩,⟨⟨(R Z377 u16 16),(R Z6278 u16 16),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u60 (R u27 Z1420 27) 60),(R u45 (R u14 Z2336 14) 45),Z3574⟩,⟨⟨Z615,(R (R Z6931 u16 16) u64 64),Z615,Z615⟩,(R u94 Z1653 94),(R u49 Z2576 49),Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5204 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1020,(R Z7328 u16 16),Z1020,Z1020⟩,Z1987,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z5627 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1186 87),(R Z7563 u64 64),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2226 107),Z3372⟩,⟨⟨Z406,(R Z6766 u16 16),Z406,Z406⟩,(R u94 Z1493 94),(R u109 (R u107 Z2420 107) 109),Z3637⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z6982,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,Z1742,(R (R Z2675 u120 120) u124 124),Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5283,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1038,(R Z7349 u16 16),Z1038,Z1038⟩,Z2044,Z3153⟩,⟨⟨(R Z294 u78 78),(R (R Z5652 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z7666 u64 64),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,(R u43 Z2249 43),Z3455⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z6800,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R u94 (R Z1569 u78 78) 94),(R u49 Z2495 49),Z3719⟩,⟨⟨Z811,(R Z7173 u16 16),Z811,Z811⟩,(R u107 Z1818 107),(R u113 Z2720 113),Z4802⟩⟩,⟨⟨⟨Z163,(R (R Z5393 u56 56) u120 120),Z163,Z163⟩,⟨Z1099,(R Z7388 u16 16),Z1099,Z1099⟩,Z2080,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z335,Z5816,Z335,Z335⟩,(R (R Z1279 u17 17) u26 26),(R u45 Z2311 45),Z3500⟩,⟨⟨(R Z586 u16 16),Z6871,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u87 Z1606 87),(R u49 Z2527 49),Z3793⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R Z7292 u64 64),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,Z1873,Z2785,(R (R Z4899 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4989 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R Z7315 u16 16),Z999,Z999⟩,Z1956,(R u60 Z2958 60)⟩,⟨⟨Z192,(R (R Z5606 u26 26) u90 90),Z192,Z192⟩,⟨Z1144,(R Z7467 u64 64),Z1144,Z1144⟩,Z2178,Z3320⟩,⟨⟨Z391,(R Z6568 u64 64),Z391,Z391⟩,(R u60 Z1432 60),(R u109 Z2356 109),Z3593⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z6942,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1658,(R u49 Z2591 49),Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5236 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,(R Z7332 u16 16),Z1024,Z1024⟩,Z1991,(R u45 Z3108 45)⟩,⟨⟨Z247,(R (R Z5633 u26 26) u90 90),Z247,Z247⟩,⟨(R u87 Z1190 87),(R Z7587 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2233 107),Z3390⟩,⟨⟨(R u65 Z440 65),(R Z6774 u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 Z1498 94),(R Z2457 u16 16),Z3672⟩,⟨⟨(R Z747 u16 16),(R Z7000 u64 64),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1756 u33 33),(R (R Z2679 u120 120) u124 124),Z4740⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5308 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1062,(R Z7357 u16 16),Z1062,Z1062⟩,Z2049,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z299 u78 78),Z5736,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1228 87),Z7744,(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u107 Z2269 107),Z3462⟩,⟨⟨Z512,Z6819,Z512,Z512⟩,(R u27 Z1573 27),(R u113 Z2506 113),Z3758⟩,⟨⟨Z821,(R Z7178 u16 16),Z821,Z821⟩,Z1840,Z2754,(R (R Z4830 u26 26) u90 90)⟩⟩,⟨⟨⟨Z167,(R (R Z5432 u26 26) u90 90),Z167,Z167⟩,⟨Z1107,(R (R Z7394 u16 16) u64 64),Z1107,Z1107⟩,Z2088,Z3242⟩,⟨⟨(R u87 Z343 87),Z5837,(R u87 Z343 87),(R u87 Z343 87)⟩,(R (R Z1305 u81 81) u90 90),(R u109 Z2317 109),Z3517⟩,⟨⟨(R Z591 u16 16),(R Z6917 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u87 Z1613 87),(R u49 Z2531 49),Z3810⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z7296 u16 16),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,Z1880,(R (R Z2810 u23 23) u56 56),(R (R Z4933 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5006,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1003,(R (R Z7319 u16 16) u64 64),Z1003,Z1003⟩,Z1973,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z5613 u26 26) u56 56) u90 90) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1178 87),Z7502,(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2203,Z3324⟩,⟨⟨Z395,Z6725,Z395,Z395⟩,(R (R (R Z1463 u90 90) u91 91) u124 124),(R u109 Z2361 109),Z3615⟩,⟨⟨(R u109 Z659 109),Z6954,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u94 Z1665 94),(R u113 Z2605 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5241 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,(R Z7337 u16 16),Z1029,Z1029⟩,Z1995,(R u45 Z3121 45)⟩,⟨⟨(R u14 Z261 14),(R (R Z5638 u26 26) u90 90),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u87 Z1194 87),Z7633,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2240 107),Z3432⟩,⟨⟨(R u14 Z460 14),Z6779,(R u14 Z460 14),(R u14 Z460 14)⟩,Z1518,Z2481,Z3684⟩,⟨⟨Z772,(R Z7053 u16 16),Z772,Z772⟩,Z1774,(R u49 Z2688 49),Z4749⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5323 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1067 u17 17),(R Z7371 u16 16),(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z2056,(R u94 Z3197 94)⟩,⟨⟨(R Z321 u23 23),(R (R Z5749 u56 56) u120 120),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1233 87),(R Z7811 u64 64),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u107 Z2275 107),Z3467⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z6833,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,Z1582,(R u113 Z2512 113),Z3763⟩,⟨⟨(R Z825 u78 78),(R Z7186 u16 16),(R Z825 u78 78),(R Z825 u78 78)⟩,Z1850,Z2759,(R (R Z4837 u26 26) u90 90)⟩⟩,⟨⟨⟨Z178,(R (R (R (R Z5439 u26 26) u56 56) u90 90) u120 120),Z178,Z178⟩,⟨(R u94 Z1123 94),Z7406,(R u94 Z1123 94),(R u94 Z1123 94)⟩,(R Z2099 u120 120),Z3262⟩,⟨⟨Z354,Z6008,Z354,Z354⟩,(R u27 Z1365 27),(R u109 Z2327 109),Z3545⟩,⟨⟨Z602,(R Z6921 u16 16),Z602,Z602⟩,Z1625,(R u113 Z2552 113),Z3818⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R Z7301 u16 16),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,Z1886,(R Z2834 u120 120),(R (R Z4953 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5047 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R Z7324 u16 16),Z1008,Z1008⟩,Z1982,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z226 65),(R (R Z5620 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1182 87),Z7526,(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u43 Z2210 43),Z3339⟩,⟨⟨Z402,Z6742,Z402,Z402⟩,Z1477,(R u45 (R u43 Z2394 43) 45),Z3620⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z6972,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,Z1670,(R u113 Z2617 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5246 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1033,(R (R Z7342 u16 16) u64 64),Z1033,Z1033⟩,Z2020,(R u109 Z3143 109)⟩,⟨⟨Z276,(R (R Z5645 u26 26) u90 90),Z276,Z276⟩,⟨Z1201,Z7646,Z1201,Z1201⟩,(R u43 Z2244 43),Z3439⟩,⟨⟨(R u14 Z477 14),Z6788,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u94 Z1560 94),Z2485,Z3708⟩,⟨⟨Z776,(R Z7058 u16 16),Z776,Z776⟩,(R Z1782 u97 97),(R u113 Z2713 113),(R (R Z4786 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,(R (R Z5347 u26 26) u90 90),Z159,Z159⟩,⟨(R Z1093 u81 81),(R Z7379 u16 16),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2067,(R u94 Z3203 94)⟩,⟨⟨Z331,(R (R Z5792 u56 56) u120 120),Z331,Z331⟩,Z1244,(R u45 Z2306 45),Z3493⟩,⟨⟨(R u107 Z551 107),(R Z6862 u64 64),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u27 Z1591 27),(R u49 Z2523 49),Z3769⟩,⟨⟨(R (R Z904 u17 17) u26 26),Z7249,(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,Z1862,Z2779,Z4882⟩⟩,⟨⟨⟨Z183,(R (R Z5495 u56 56) u120 120),Z183,Z183⟩,⟨Z1131,Z7424,Z1131,Z1131⟩,(R u45 (R u43 Z2114 43) 45),Z3300⟩,⟨⟨Z365,(R Z6244 u16 16),Z365,Z365⟩,(R (R u27 Z1385 27) u59 59),(R u45 Z2332 45),Z3555⟩,⟨⟨Z611,(R Z6926 u16 16),Z611,Z611⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2556 113),Z3830⟩,⟨⟨Z991,(R Z7305 u16 16),Z991,Z991⟩,Z1890,(R u113 Z2924 113),(R (R Z4980 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18848 ok18848)
