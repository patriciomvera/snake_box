import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 7600842263873569800208) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 13825409102) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 8560226089090658467876) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 3391803) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 100066161770526) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504266) (lf 950363986388828202) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873101) (lf 1153051258388316202) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7600842271574581174406) (lf 3162479) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 32439284424723) (lf 11543150636) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135043605) (lf 747672308961034248) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 1071986461069115452) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877001) (lf 11544059948) (lf 14563877001) (lf 14563877001)) (node (lf 68723570860077) (lf 16107044916) (lf 68723570860077) (lf 68723570860077)) (node (lf 1728667) (lf 765693304540315668) (lf 1728667) (lf 1728667)) (lf 8523849851))) (node (node (node (lf 1335443) (lf 3522841) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 116557896908816) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 950352988990685192) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 936839987327270950) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454317793767399556) (lf 3408201) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637770711055) (lf 927828392710619166) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 127557509644336) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 1071961172301299760) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14026940553) (lf 3408249) (lf 14026940553) (lf 14026940553)) (node (lf 64325524299797) (lf 116559775957036) (lf 64325524299797) (lf 64325524299797)) (node (lf 974937) (lf 9002812823478508863496) (lf 974937) (lf 974937)) (lf 1153054011731804368)) (node (node (lf 105014031999119) (lf 12214255651) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211743) (lf 12214796342) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 7674701299961603538964) (lf 778271) (lf 778271)) (lf 14020088513050675347548))) (node (node (node (lf 1613957) (lf 3326245) (lf 1613957) (lf 1613957)) (node (lf 32438613270539) (lf 95667712540696) (lf 32438613270539) (lf 32438613270539)) (node (lf 128106595147973) (lf 1062965520469164052) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 140748628918310) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758734469) (lf 3342673) (lf 13758734469) (lf 13758734469)) (node (lf 1071952929991475342) (lf 8855220874082240544808) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523155985) (lf 134155384815676) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735787) (lf 855781789896507442) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577388711) (lf 7527136368864564609070) (lf 16577388711) (lf 16577388711)) (node (lf 1826967) (lf 8707908112678497615880) (lf 1826967) (lf 1826967)) (lf 68727597867061)) (node (node (lf 1335331) (lf 14227767331) (lf 1335331) (lf 1335331)) (node (lf 106115691372703) (lf 1144046255204073530) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 765702100633337892) (lf 1892515) (lf 1892515)) (lf 1153060609606910172))) (node (node (node (lf 13355835527) (lf 3178801) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350187) (lf 131951596797976) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262138234951729288) (lf 1099000915631702052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 1153019372550635562) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431691) (lf 3318163) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605713) (lf 112161460944936) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724066449) (lf 1099008065611399276) (lf 114912724066449) (lf 114912724066449)) (node (lf 8855513644349823500462) (lf 1062953972912341052) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 33539064487979) (lf 109955995090996) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 1044913185855340558) (lf 1007709) (lf 1007709)) (lf 8121147447)) (node (node (lf 1026915284316102818) (lf 6198817656675055681552) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4362592305) (lf 1135012667536113728) (lf 4362592305) (lf 4362592305)) (node (lf 6778560549) (lf 140748494602276) (lf 6778560549) (lf 6778560549)) (lf 140204578824383)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 1134986279256490000) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747289221) (lf 14228062292) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 1153049058962374692) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060971) (lf 10603675678) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027432133) (lf 1062965521945559082) (lf 14027432133) (lf 14027432133)) (node (lf 139104396091621) (lf 1062947375842476080) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854089) (lf 3309935) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053122240674) (lf 100067101294636) (lf 133053122240674) (lf 133053122240674)) (node (lf 134704738771141) (lf 1153012773199069192) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363565) (lf 140753863868476) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 483355) (lf 107213927415852) (lf 483355) (lf 483355)) (node (lf 4362575917) (lf 131949449314356) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 855765297221992468) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523833459))) (node (node (node (lf 1409359877) (lf 3473693) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 138548129792016) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 140752454746120) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 140748628820006) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1400971) (lf 3375437) (lf 1400971) (lf 1400971)) (node (lf 105015105904807) (lf 131951999451166) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300615) (lf 130856849883184) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856897103) (lf 1044949469739221040) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 139649520484396) (lf 1499191) (lf 1499191)) (node (lf 974919) (lf 936823494652952584) (lf 974919) (lf 974919)) (lf 16846332147)) (node (node (lf 999903581552427150) (lf 475171) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956063) (lf 1080969471201902650) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 1153025968144105492) (lf 843877) (lf 843877)) (lf 114852565098911132447113276))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 819738703118647320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 1004393987374891044) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110232232) (lf 9002947947960004640806) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112161729937546) (lf 3473749) (lf 112161729937546) (lf 112161729937546)) (node (lf 35737416622125) (lf 11274715176) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418185) (lf 17181696060) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 1062947375842558002) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 116558434312338) (lf 3539327) (lf 116558434312338) (lf 116558434312338)) (node (lf 9076653868811560468630) (lf 9371810776238875213870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002143725928598) (lf 747675607495917582) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 112434676543674628493180980)) (node (node (lf 1351843) (lf 16107462768) (lf 1351843) (lf 1351843)) (node (lf 140200686117023) (lf 113262583201856) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990851) (lf 8707628904894762926116) (lf 1990851) (lf 1990851)) (lf 14093884496544902529118))) (node (node (node (lf 1122313) (lf 3326257) (lf 1122313) (lf 1122313)) (node (lf 59927477723179) (lf 756691602306826270) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302231115) (lf 122606686961702) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 1044928579018129450) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938927759) (lf 3260771) (lf 96217938927759) (lf 96217938927759)) (node (lf 62126769446953) (lf 9371873823335123632168) (lf 62126769446953) (lf 62126769446953)) (node (lf 941365585509941392) (lf 666607515668217864) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1974385) (lf 936856480001851452) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 13087522846) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 954868679756480564) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1007691) (lf 8560226076996030562318) (lf 1007691) (lf 1007691)) (lf 16577880247)) (node (node (lf 1368103) (lf 6420223621556246741008) (lf 1368103) (lf 1368103)) (node (lf 17181450430) (lf 131954818023496) (lf 17181450430) (lf 17181450430)) (node (lf 15638241445) (lf 1153019372147982372) (lf 15638241445) (lf 15638241445)) (lf 9445881521099197104318)))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 9664151568) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 138554572243056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 1153055656032239652) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 3473729) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637904994319) (lf 105563719991326) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480325) (lf 140751649718314) (lf 15906480325) (lf 15906480325)) (node (lf 132507057627309) (lf 114354578489392) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44533509398543) (lf 3441009) (lf 44533509398543) (lf 44533509398543)) (node (lf 33538661834789) (lf 11543199788) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 7231889363602151653384) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363537) (lf 8560226106682844512324) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 86871821664394) (lf 13087653934) (lf 86871821664394) (lf 86871821664394)) (node (lf 8389107765) (lf 1144014369366425654) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 7010564470111323176980) (lf 8389369933) (lf 8389369933)) (lf 17114833147))) (node (node (node (lf 4630683653) (lf 3408159) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 711652307900809240) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 78070896099342) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205353373736) (lf 1153019372282200102) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476885643) (lf 3539277) (lf 11476885643) (lf 11476885643)) (node (lf 131404458746027) (lf 1080950780041494558) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125297862) (lf 122607492366386) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 1062977062656868400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 95661404356654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777875) (lf 1098953083654209544) (lf 1777875) (lf 1777875)) (lf 9224480056519836713138)) (node (node (lf 532511) (lf 12885426211) (lf 532511) (lf 532511)) (node (lf 34638576082975) (lf 1080973869248479290) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 747687701318516772) (lf 1892581) (lf 1892581)) (lf 139105067245805))) (node (node (node (lf 4764852231) (lf 3244331) (lf 4764852231) (lf 4764852231)) (node (lf 129204227498123) (lf 109961363914776) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595131529) (lf 122606552743972) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 855777391849898026) (lf 7315742763) (lf 7315742763))) (node (node (lf 43433863553039) (lf 3408215) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189333009) (lf 900812289283145768) (lf 26941189333009) (lf 26941189333009)) (node (lf 12396716465226405969936) (lf 1044951125180874820) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507191861423) (lf 8707718984583891894322) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1237015) (lf 9663963152) (lf 1237015) (lf 1237015)) (node (lf 12953395353) (lf 116559910174766) (lf 12953395353) (lf 12953395353)) (node (lf 5973385241) (lf 78069352497166) (lf 5973385241) (lf 5973385241)) (lf 138554908754148)) (node (node (lf 1351717) (lf 1335416) (lf 1351717) (lf 1351717)) (node (lf 140200551768223) (lf 116561118134336) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315726437) (lf 90163980402724) (lf 7315726437) (lf 7315726437)) (lf 115457101795695841518534718))) (node (node (node (lf 40134926082057) (lf 3506485) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723173) (lf 783713200473751582) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980235) (lf 1098994318696153126) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 140748897353770) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124955787) (lf 3211625) (lf 113810124955787) (lf 113810124955787)) (node (lf 91882494649641645491191848) (lf 138549740404776) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1728595) (lf 6567779555349635563528) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 140750642249788) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 864783498371137576) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 13422362676) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810643) (lf 738671705970737172) (lf 1810643) (lf 1810643)) (lf 1144050111280365750)) (node (node (lf 88859811120685952419553314) (lf 92368640737296) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 113263388508236) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1044925280483246116) (lf 16443547845) (lf 16443547845)) (lf 141304359002305)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 8855301925681393827856) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899528711) (lf 139654889193596) (lf 4899528711) (lf 4899528711)) (node (lf 9076870068535266164902) (lf 8560054953404329705510) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379382255801213173892) (lf 3195205) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841409253391) (lf 109961766567966) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806795) (lf 14965768240) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298240007368016167116) (lf 134148203708464) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5436219409) (lf 3359091) (lf 5436219409) (lf 5436219409)) (node (lf 64324987412517) (lf 109962706092076) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1044909887320358920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314385) (lf 8781713142954398154832) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4228112407) (lf 426019) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244527) (lf 112162400469046) (lf 35738356244527) (lf 35738356244527)) (node (lf 16980353237) (lf 1044916484390223892) (lf 16980353237) (lf 16980353237)) (lf 17114816747))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (node (lf 15637749897) (lf 756688303771942936) (lf 15637749897) (lf 15637749897)) (node (lf 99135754527527676485877828) (lf 950352989795991572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 1044926379994873894) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758734475) (lf 3457359) (lf 13758734475) (lf 13758734475)) (node (lf 131403384938639) (lf 774711502937882664) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 127557509644348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361578709332567834670) (lf 1071986461069115440) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388647) (lf 864786790262194222) (lf 12282388647) (lf 12282388647)) (node (lf 1777815) (lf 8781505937789120135176) (lf 1777815) (lf 1777815)) (lf 66528306159669)) (node (node (lf 204817) (lf 13423370312) (lf 204817) (lf 204817)) (node (lf 69823216672815) (lf 16107044922) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876131) (lf 9002758795676143108132) (lf 1876131) (lf 1876131)) (lf 139104664527069))) (node (node (node (lf 10134560903) (lf 3457325) (lf 10134560903) (lf 10134560903)) (node (lf 1053936882281627786) (lf 116558433779736) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668906121) (lf 1004407181514620964) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 1071950177184907306) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370723245044590043146) (lf 3359067) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 62125695688721) (lf 7822320299542938452008) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595529) (lf 1062977069569114216) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452463) (lf 1153051258925187122) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691175955) (lf 10200834072) (lf 3691175955) (lf 3691175955)) (node (lf 105565331456152) (lf 139649654702126) (lf 105565331456152) (lf 105565331456152)) (node (lf 14564368585) (lf 8781451897892126474254) (lf 14564368585) (lf 14564368585)) (lf 138554908639444)) (node (node (lf 88255274414891845003001860) (lf 16913031292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019871287591070) (lf 12885884992) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7315693637) (lf 1044925280483147812) (lf 7315693637) (lf 7315693637)) (lf 141304358953199))) (node (node (node (lf 79791760605869320014209030) (lf 3424567) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130303739125925) (lf 10603626526) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 122606955397162) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 8560226092389193351210) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6420178585566483398790) (lf 3178861) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91882494649641645356941328) (lf 95669054717996) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728707) (lf 9002749773083725561864) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 140751447654460) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893333) (lf 107213926858796) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 13690830900) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056415) (lf 9002749779680795328532) (lf 2056415) (lf 2056415)) (lf 13872496543863466164312)) (node (node (lf 96218610196615) (lf 6715398548333900709904) (lf 96218610196615) (lf 96218610196615)) (node (lf 55531042054213) (lf 138552156323916) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 140748494700580) (lf 1892455) (lf 1892455)) (lf 1157564759124345024))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 95667175669776) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 138552290541646) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 8707800041680603316260) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001325703) (lf 3440955) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189349415) (lf 9371765731446508404766) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980293) (lf 950367284923760682) (lf 13758980293) (lf 13758980293)) (node (lf 132507057873069) (lf 97860561813552) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7600842271574514024582) (lf 3211631) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 63225878470707) (lf 1080958476085526572) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632900) (lf 7010510420318724866056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 1099008059235991612) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 972861642219094152) (lf 11543273516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107771) (lf 983092) (lf 8389107771) (lf 8389107771)) (node (lf 2056395) (lf 8707628896098669903892) (lf 2056395) (lf 2056395)) (lf 8389615731))) (node (node (node (lf 1597587) (lf 3375389) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 954842293893496848) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 122604673695752) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 1044926379994775590) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885804043) (lf 3424585) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 116558836432926) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 127558314950704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007367613317292) (lf 1098982770468175920) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114358941237384) (lf 3424633) (lf 114358941237384) (lf 114358941237384)) (node (lf 64324987297813) (lf 131952938975276) (lf 64324987297813) (lf 64324987297813)) (node (lf 729111) (lf 1153019370268934152) (lf 729111) (lf 729111)) (lf 1153054011597586640)) (node (node (lf 999886538786652302) (lf 12215148598) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956087) (lf 138550679928886) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 8707718968091217477652) (lf 1827023) (lf 1827023)) (lf 14020088513050675347516))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 10200973336) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514274869385) (lf 1098959680724164628) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461608) (lf 8560145025396877279270) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 94567664795780) (lf 3375445) (lf 94567664795780) (lf 94567664795780)) (node (lf 1071961176664260750) (lf 9371729708147047514152) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434569) (lf 17180549180) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090831) (lf 882803388063383602) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108257235077) (lf 3441023) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841255) (lf 7600923345159537033262) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 1153049057083326472) (lf 2023623) (lf 2023623)) (lf 66528306044981)) (node (node (lf 303139) (lf 14227767363) (lf 303139) (lf 303139)) (node (lf 140200686117047) (lf 109964048269376) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990891) (lf 7010528450110397169700) (lf 1990891) (lf 1990891)) (lf 1139548161054703836))) (node (node (node (lf 11208417415) (lf 3211569) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416811) (lf 10201530392) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 140752454975524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 855777391849996330) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365063) (lf 3514795) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446957) (lf 8855355982071061905448) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579089) (lf 140753461166163) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762365821102) (lf 1071961172301299772) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893319) (lf 10603487262) (lf 10268893319) (lf 10268893319)) (node (lf 34638576115755) (lf 475188) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 1062927584633257998) (lf 761883) (lf 761883)) (lf 7986896951)) (node (node (lf 8412490009117514285188) (lf 6420178585559972954128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575921) (lf 112163608428616) (lf 4362575921) (lf 4362575921)) (node (lf 15906709733) (lf 801730897652367396) (lf 15906709733) (lf 15906709733)) (lf 140204310388927)))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 100065222246416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 138552693194836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 8781713118765142343716) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 3375425) (lf 92918464454789) (lf 92918464454789)) (node (lf 34637904994343) (lf 1080950779504181278) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832771277) (lf 1071972721200316458) (lf 14832771277) (lf 14832771277)) (node (lf 132507057823917) (lf 140749434142768) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898505) (lf 3342703) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089971177395601554) (lf 900814488306401324) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311307415701) (lf 765686706665242632) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 8707908142365311565886) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959676955) (lf 1135014320024813612) (lf 3959676955) (lf 3959676955)) (node (lf 8389140541) (lf 864791188308705334) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1062930883168043028) (lf 6241820749) (lf 6241820749)) (lf 8523833403))) (node (node (node (lf 2483101701) (lf 3490077) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 139647641436176) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 950352989393338382) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 801731997163995174) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1663115) (lf 3391821) (lf 1663115) (lf 1663115)) (node (lf 96218744414351) (lf 10604183582) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 134154579509296) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 1062963868517138480) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 1080958476622889004) (lf 34638307680279) (lf 34638307680279)) (node (lf 581655) (lf 1044909887320457224) (lf 581655) (lf 581655)) (lf 16443662515)) (node (node (lf 8191210140077751713934) (lf 1335354) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148527) (lf 1135012667535654970) (lf 34638576148527) (lf 34638576148527)) (node (lf 876645) (lf 1153052356423565332) (lf 876645) (lf 876645)) (lf 14020088509751603462204))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1006706695) (lf 1006706695)) (node (lf 90068884532267569981440010) (lf 954846689523875864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035269) (lf 950352990869733412) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992018976014504) (lf 1153049059096592422) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112161729888388) (lf 3490133) (lf 112161729888388) (lf 112161729888388)) (node (lf 26941189365777) (lf 1080956277062271016) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843418129) (lf 1044957721847988286) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058031) (lf 1071954575231516722) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954846693886673028) (lf 1597475) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953510057) (lf 109962840309806) (lf 12953510057) (lf 12953510057)) (node (lf 1777753) (lf 1153012773601722382) (lf 1777753) (lf 1777753)) (lf 139104664576213)) (node (node (lf 1368227) (lf 16107044931) (lf 1368227) (lf 1368227)) (node (lf 105015642808479) (lf 8855365002464456196160) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990819) (lf 8781415881189735350308) (lf 1990819) (lf 1990819)) (lf 14093884496544902398014))) (node (node (node (lf 40134925950983) (lf 3375413) (lf 40134925950983) (lf 40134925950983)) (node (lf 33538393350181) (lf 7084306415907579953182) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214667) (lf 116009617293350) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 1062942977796046890) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124972175) (lf 3309923) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695639569) (lf 116559507521576) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080978823360118928) (lf 6125057697579801018376) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856946281) (lf 1044942872669356092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 92362466721827) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 12885426228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007643) (lf 8781713106670514438158) (lf 1007643) (lf 1007643)) (lf 17114783975)) (node (node (lf 30239724216359) (lf 756683905725431824) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 13422755912) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 855774093315112996) (lf 16443613413) (lf 16443613413)) (lf 9445881518900173848766)))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 7379562399781945344016) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 139654083887216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 765703199339659302) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261177481) (lf 3522881) (lf 110512261177481) (lf 110512261177481)) (node (lf 61027123601455) (lf 8855301933377975222302) (lf 61027123601455) (lf 61027123601455)) (node (lf 15906611405) (lf 140752455024682) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 127550328635440) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288473609) (lf 3457393) (lf 3288473609) (lf 3288473609)) (node (lf 33538661834773) (lf 94566053527596) (lf 33538661834773) (lf 33538661834773)) (node (lf 8117540287063797563540) (lf 8707628889501600137224) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347177) (lf 1153049061109858372) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 499733) (lf 100066497314868) (lf 499733) (lf 499733)) (node (lf 8389107757) (lf 105565330604086) (lf 8389107757) (lf 8389107757)) (node (lf 761933) (lf 9002812830075578630164) (lf 761933) (lf 761933)) (lf 16980599027))) (node (node (node (lf 4630814725) (lf 3440927) (lf 4630814725) (lf 4630814725)) (node (lf 11342749833) (lf 7822131139562495524888) (lf 11342749833) (lf 11342749833)) (node (lf 57730333745221) (lf 1071979316391034894) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 855775192826740774) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624500363) (lf 3359055) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 9372026940224896368670) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 1099000916571226162) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 1071984262045827120) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5704425491) (lf 3416479) (lf 5704425491) (lf 5704425491)) (node (lf 11437512780695877238806) (lf 11677368366) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827033) (lf 140746615652360) (lf 1827033) (lf 1827033)) (lf 2007157)) (node (node (lf 2080579601) (lf 12886237248) (lf 2080579601) (lf 2080579601)) (node (lf 69823216705583) (lf 13690830906) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925349) (lf 747687702123823140) (lf 1925349) (lf 1925349)) (lf 141304224719085))) (node (node (node (lf 2617434119) (lf 3309867) (lf 2617434119) (lf 2617434119)) (node (lf 783720904639398026) (lf 112160387203096) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 128107668971721) (lf 1004400584444756004) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 936842186350526506) (lf 7449960491) (lf 7449960491))) (node (node (lf 43433863667727) (lf 3424599) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688745) (lf 11274764328) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858317001) (lf 1062965523690389572) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 1153025970157371442) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080579607) (lf 10939924496) (lf 2080579607) (lf 2080579607)) (node (lf 12886393000) (lf 131953073193006) (lf 12886393000) (lf 12886393000)) (node (lf 8120901705) (lf 855761998687109134) (lf 8120901705) (lf 8120901705)) (lf 138554908754132)) (node (node (lf 29140078370853) (lf 983107) (lf 29140078370853) (lf 29140078370853)) (node (lf 864796144030826654) (lf 954868682172563520) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852597349) (lf 855774093315014692) (lf 7852597349) (lf 7852597349)) (lf 141304358985975))) (node (node (node (lf 79790579942186610048679940) (lf 3522869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532865974057410602) (lf 7084333437505344225310) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 15772278987) (lf 140748629106726) (lf 15772278987) (lf 15772278987)) (node (lf 62129722466349) (lf 7674701312056231444522) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 3228009) (lf 96217938911367) (lf 96217938911367)) (node (lf 91882494582086001678942224) (lf 139649252048936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 696403) (lf 738665109706276872) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 1044949469739221052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13745439023113) (lf 11275624488) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026797) (lf 1080973869248479284) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 6567779561946705330196) (lf 1810635) (lf 1810635)) (lf 13872496543863466164312)) (node (node (lf 88859811084653856798556166) (lf 8855193839290336739344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 116561923440716) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1062939679261163556) (lf 16443547813) (lf 16443547813)) (lf 141304358904001)))) (node (node (node (node (lf 1204363) (lf 3326223) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 109960827043856) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 116009886015530) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 1153014974235623462) (lf 1908841) (lf 1908841))) (node (node (lf 7379454313395251101828) (lf 3227973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049810471) (lf 112160789856286) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 116011227922480) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167084) (lf 17180360752) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956873) (lf 3277173) (lf 9731956873) (lf 9731956873)) (node (lf 64324987412501) (lf 8855337969871575646252) (lf 64324987412501) (lf 64324987412501)) (node (lf 729171) (lf 1062924286098276360) (lf 729171) (lf 729171)) (node (lf 1153054011731837160) (lf 8781713156148537688168) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 4228112399) (lf 1335348) (lf 4228112399) (lf 4228112399)) (node (lf 35738356244511) (lf 113261912113206) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353229) (lf 1062930883168141332) (lf 16980353229) (lf 16980353229)) (lf 1144052860663513322))) (node (node (node (lf 13221568645) (lf 3195173) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 7822176175558769311768) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527523827993837576) (lf 116008409235476) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789388457) (lf 1062940778772791334) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11611021445) (lf 3490127) (lf 11611021445) (lf 11611021445)) (node (lf 131404458745999) (lf 7084333443002902364200) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 129749620514876) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 1099008059235991600) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3556941829) (lf 3539325) (lf 3556941829) (lf 3556941829)) (node (lf 12819292327) (lf 11677417518) (lf 12819292327) (lf 12819292327)) (node (lf 1728711) (lf 1153025967338799112) (lf 1728711) (lf 1728711)) (lf 64329148440629)) (node (node (lf 532505) (lf 13691805772) (lf 532505) (lf 532505)) (node (lf 69823216672799) (lf 983098) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925351) (lf 1153012775078117412) (lf 1925351) (lf 1925351)) (lf 9445872513900345131228))) (node (node (node (lf 11208302727) (lf 3506477) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981793255562) (lf 8855392002071987912728) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8560262142083443769540) (lf 1044957720103157796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 140748897255466) (lf 16846266603) (lf 16846266603))) (node (node (lf 81605370723245044590043142) (lf 3391835) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 35737416605737) (lf 109962437656616) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858284177) (lf 1062977070374420584) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773255855) (lf 1153052358436831282) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3691241495) (lf 10939990040) (lf 3691241495) (lf 3691241495)) (node (lf 12886278296) (lf 100059450884148) (lf 12886278296) (lf 12886278296)) (node (lf 14564368537) (lf 1153019370671587342) (lf 14564368537) (lf 14564368537)) (lf 2023543)) (node (node (lf 95119098552453) (lf 17046986878) (lf 95119098552453) (lf 95119098552453)) (node (lf 1144019320927797406) (lf 138551351017536) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7315693605) (lf 1062939679261065252) (lf 7315693605) (lf 7315693605)) (lf 141304358953151))) (node (node (node (lf 79791760605869320014209028) (lf 3506487) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15906218155) (lf 86869472083998) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162629) (lf 950357389318963242) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630434348) (lf 8707800044979138199594) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7600770206283894702214) (lf 3195245) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 94561892728876) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 1153011673687425032) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 1062977062656868412) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893321) (lf 94568939208748) (lf 10268893321) (lf 10268893321)) (node (lf 4094124085) (lf 13825065012) (lf 4094124085) (lf 4094124085)) (node (lf 1826971) (lf 1153011674492731412) (lf 1826971) (lf 1826971)) (lf 1693419988264484952)) (node (node (lf 127005338443943) (lf 783705503892357136) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 139651667968076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 8707718976887310499876) (lf 7449944167) (lf 7449944167)) (lf 141304291885248))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 127005338427527) (lf 9664102416) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111478853765) (lf 139651802185806) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 1153035864822644772) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370119) (lf 3506491) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637904994347) (lf 864777994169171998) (lf 34637904994347) (lf 34637904994347)) (node (lf 15906480331) (lf 950373881993625642) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639757) (lf 855781789896425520) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 3244399) (lf 1187857) (lf 1187857)) (node (lf 133602945163411) (lf 94566053478444) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762089264516544363790356) (lf 8560036922513145774088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 140753326932028) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269787) (lf 13087637548) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 16912449588) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 9002776801278559600660) (lf 1663131) (lf 1663131)) (lf 8389615723))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 131951059927056) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503777927) (lf 116007604027400) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 1062940778772693030) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171595) (lf 3457353) (lf 1171595) (lf 1171595)) (node (lf 91277957943850287122169870) (lf 954849990474891294) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929432590) (lf 129756532932656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1062957271447273520) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950764785684) (lf 11543707692) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 680007) (lf 855758700152324104) (lf 680007) (lf 680007)) (lf 111830139851395719213236274)) (node (node (lf 999903581552459926) (lf 12214362166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356146207) (lf 139650191573046) (lf 35738356146207) (lf 35738356146207)) (node (lf 2089183) (lf 8781505944386189901844) (lf 2089183) (lf 2089183)) (lf 14020088513050675216444))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (node (lf 32438747488267) (lf 7822239225953552613400) (lf 32438747488267) (lf 32438747488267)) (node (lf 128107132035271) (lf 1098994317488193556) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 1153025969352065062) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112159850840196) (lf 3391829) (lf 112159850840196) (lf 112159850840196)) (node (lf 1071961176664227982) (lf 900812289283096616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523123217) (lf 17181597756) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192090799) (lf 936846584397135922) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83572884127876) (lf 3473791) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802505322675) (lf 105564793733166) (lf 135802505322675) (lf 135802505322675)) (node (lf 1630359) (lf 738668407435853838) (lf 1630359) (lf 1630359)) (lf 66528305913909)) (node (node (lf 319523) (lf 14228676692) (lf 319523) (lf 319523)) (node (lf 106115691307167) (lf 8855337980866691924032) (lf 106115691307167) (lf 106115691307167)) (node (lf 1925315) (lf 7674611236765148987428) (lf 1925315) (lf 1925315)) (lf 1153060609204256988))) (node (node (node (lf 13356032135) (lf 3244337) (lf 13356032135) (lf 13356032135)) (node (lf 33538124898341) (lf 138548666662936) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 950352991003951142) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 882798990016872490) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387271) (lf 3162467) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695672337) (lf 113260972589096) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178546321) (lf 140753462091886) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762097385646) (lf 1098982770468175932) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282175639) (lf 10940039198) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 8053538868) (lf 67623924949035) (lf 67623924949035)) (node (lf 680011) (lf 1071934784022216718) (lf 680011) (lf 680011)) (lf 8523800631)) (node (node (lf 1026913085091496068) (lf 7084261372214724771856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047702576) (lf 113263120072776) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 8707664933691781955620) (lf 16443580645) (lf 16443580645)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 864770297587777552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 139652204838996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 9003074047650059616292) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370117) (lf 3408193) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189316623) (lf 1144001175226892318) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906513101) (lf 1071979318270083114) (lf 15906513101) (lf 15906513101)) (node (lf 139104396091597) (lf 104457765879856) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3288473615) (lf 3375473) (lf 3288473615) (lf 3288473615)) (node (lf 133052920774802) (lf 927836086473277484) (lf 133052920774802) (lf 133052920774802)) (node (lf 134704738771093) (lf 765686707470549000) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363561) (lf 8781695118660283990078) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671579283) (lf 95668450787374) (lf 10671579283) (lf 10671579283)) (node (lf 4094074925) (lf 12214288438) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 140747420860436) (lf 8389369941) (lf 8389369941)) (lf 8255332411))) (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 1134986279257047056) (lf 11342766217) (lf 11342766217)) (node (lf 40136939708425) (lf 1004396184921784334) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 7010564480006927826982) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 3457357) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 138549069316126) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 17181696048) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574767) (lf 1071971067906097200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 1144008871808794668) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974871) (lf 1062924286098374664) (lf 974871) (lf 974871)) (lf 16577880243)) (node (node (lf 253977) (lf 548922) (lf 253977) (lf 253977)) (node (lf 34638576148511) (lf 1144019866924613690) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 1153055654958497812) (lf 876647) (lf 876647)) (lf 141304224768245))) (node (node (node (lf 2617319431) (lf 3162411) (lf 2617319431) (lf 2617319431)) (node (lf 96218878664843) (lf 10201022488) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455598217) (lf 1004396186398179364) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 801734195516145706) (lf 1925227) (lf 1925227))) (node (node (lf 112161729937540) (lf 3539285) (lf 112161729937540) (lf 112161729937540)) (node (lf 62125695688749) (lf 92367030222888) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843385361) (lf 1062953972912513086) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735759) (lf 1098976173398392882) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 116558232961156) (lf 1335363) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953510041) (lf 112161863598126) (lf 12953510041) (lf 12953510041)) (node (lf 5973385289) (lf 765690005200125966) (lf 5973385289) (lf 5973385289)) (lf 139104664461525)) (node (node (lf 1400995) (lf 16107724912) (lf 1400995) (lf 1400995)) (node (lf 140200551833775) (lf 927847084408291392) (lf 140200551833775) (lf 140200551833775)) (node (lf 8929278100447367282850) (lf 1153014974101405732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 14093884496544365527102))) (node (node (node (lf 22541666230281) (lf 3391797) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926672416805) (lf 92369580261406) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893214411) (lf 1044957720237375526) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 1071950177185005610) (lf 1941613) (lf 1941613))) (node (node (lf 113811198713999) (lf 3342691) (lf 113811198713999) (lf 113811198713999)) (node (lf 62126769446929) (lf 131952670539816) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080978823360086160) (lf 6272631650169745866760) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856946257) (lf 1062957271447273532) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282224791) (lf 92369915904040) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550600218) (lf 105561169854516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608356753915930) (lf 1153052356020912142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114783927)) (node (node (lf 56628540203047) (lf 7084306408210998558736) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 138551887888456) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 882795691481989156) (lf 15906676933) (lf 15906676933)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 7600923328666862616592) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 16912449656) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 765703200144965670) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060943) (lf 9298023791147809767454) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 5570527280) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 129749620326448) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957257) (lf 3482023) (lf 5435957257) (lf 5435957257)) (node (lf 64325524299827) (lf 1144008871808286764) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406036) (lf 74770817613832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 8707908152260916215888) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1279072875734843412) (lf 10939220020) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 1564735) (lf 9371810780636921724982) (lf 1564735) (lf 1564735)) (node (lf 1024093) (lf 1153019371074240532) (lf 1024093) (lf 1024093)) (lf 16980599019))) (node (node (node (lf 1122437) (lf 3473695) (lf 1122437) (lf 1122437)) (node (lf 15637749925) (lf 86871619387416) (lf 15637749925) (lf 15637749925)) (node (lf 57729259970569) (lf 1098994317085540366) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 882796790993616934) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11611021451) (lf 3408207) (lf 11611021451) (lf 11611021451)) (node (lf 105015105872015) (lf 1134993975838441502) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 122608297689148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 1099005860212703280) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3556974613) (lf 3441021) (lf 3556974613) (lf 3556974613)) (node (lf 11437512784544503480342) (lf 100067235512366) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777863) (lf 8560145008904202862600) (lf 1777863) (lf 1777863)) (lf 68727597867123)) (node (node (lf 4362330137) (lf 12885450816) (lf 4362330137) (lf 4362330137)) (node (lf 69823216705567) (lf 13825065018) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 7674593222366639472676) (lf 1990885) (lf 1990885)) (lf 141304224719069))) (node (node (node (lf 4765048839) (lf 3326251) (lf 4765048839) (lf 4765048839)) (node (lf 1053937981860438178) (lf 113259898847256) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 119311039013001) (lf 116009483075620) (lf 119311039013001) (lf 119311039013001)) (node (lf 8255266859) (lf 1044928579018031146) (lf 8255266859) (lf 8255266859))) (node (node (lf 81604190059559036492267526) (lf 3473751) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416622097) (lf 105564391079976) (lf 35737416622097) (lf 35737416622097)) (node (lf 132505178595533) (lf 140752455237700) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485231) (lf 1153029268692303922) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677910023) (lf 9664225296) (lf 1677910023) (lf 1677910023)) (node (lf 12886392984) (lf 11677925422) (lf 12886392984) (lf 12886392984)) (node (lf 5973286937) (lf 140747018207246) (lf 5973286937) (lf 5973286937)) (lf 134706416615636)) (node (node (lf 88255274414894044227608610) (lf 1597560) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1144019871287656622) (lf 9298113881832055013440) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047258181) (lf 882795691481890852) (lf 7047258181) (lf 7047258181)) (lf 141304358985967))) (node (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865974057410596) (lf 95668115193886) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13893197963) (lf 140752454991910) (lf 13893197963) (lf 13893197963)) (node (lf 68726792233005) (lf 8707718980185845383210) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955783) (lf 3309929) (lf 113810124955783) (lf 113810124955783)) (node (lf 91882494649641645491191824) (lf 9372026945722454507560) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 942163) (lf 8560027915313891016712) (lf 942163) (lf 942163)) (node (lf 62129856716849) (lf 1062963868517138492) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677893641) (lf 13087604776) (lf 1677893641) (lf 1677893641)) (node (lf 4362575931) (lf 109959216431156) (lf 4362575931) (lf 4362575931)) (node (lf 2056413) (lf 738671706776043540) (lf 2056413) (lf 2056413)) (lf 1693419988264583272)) (node (node (lf 88859811120682653817520134) (lf 94567664025616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 131955086458956) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1071946878650122276) (lf 15369543845) (lf 15369543845)) (lf 141304224686273)))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 113259361976336) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 1004392885984198664) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642343) (lf 91263492030502) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7379454317793297612932) (lf 3293509) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637770743823) (lf 918821193455861790) (lf 34637770743823) (lf 34637770743823)) (node (lf 43435743043599) (lf 122608297689136) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855504637150434525356) (lf 1044939574134423600) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026940559) (lf 3252619) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 900814491527741484) (lf 33538661720085) (lf 33538661720085)) (node (lf 778329) (lf 140746615554056) (lf 778329) (lf 778329)) (node (lf 1085498367919587536) (lf 1153052362060709992) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86441664369572064459407374) (lf 548916) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956091) (lf 116560447045686) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 1098959680723976212) (lf 778319) (lf 778319)) (lf 2072701))) (node (node (node (lf 1220741) (lf 3227941) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 936830091924209684) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 1071947978161750054) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13758505093) (lf 3539279) (lf 13758505093) (lf 13758505093)) (node (lf 855780147877691534) (lf 7600842277067709333544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523156041) (lf 129756532932668) (lf 44535523156041) (lf 44535523156041)) (node (lf 110621361578709332567638062) (lf 140753326932016) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5704425477) (lf 3359103) (lf 5704425477) (lf 5704425477)) (node (lf 16577454263) (lf 95665565155374) (lf 16577454263) (lf 16577454263)) (node (lf 1728663) (lf 8707745983091911983112) (lf 1728663) (lf 1728663)) (lf 68727597867109)) (node (node (lf 532497) (lf 13825761358) (lf 532497) (lf 532497)) (node (lf 69823216607263) (lf 16912449594) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990887) (lf 765702099828031524) (lf 1990887) (lf 1990887)) (lf 1153060609606975724))) (node (node (node (lf 13355786375) (lf 3359023) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 954846691940007960) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 1062965521542905892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 801734196187250730) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 3440987) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055115281) (lf 8855337967672552390696) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178595473) (lf 1099005866588143720) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 1153055656971763762) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691175943) (lf 10201096216) (lf 3691175943) (lf 3691175943)) (node (lf 34638710399027) (lf 12214255668) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 882783596854083598) (lf 14564270233) (lf 14564270233)) (lf 8121147507)) (node (node (lf 125905692598437) (lf 17047249022) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 139650862661696) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1071946878650023972) (lf 7852564549) (lf 7852564549)) (lf 141304358887615))) (node (node (node (lf 84122371432583) (lf 3522871) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906218149) (lf 819741997492781086) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947140) (lf 116009885728810) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623227781164) (lf 1153035865225297962) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 900814488306352172) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728659) (lf 6272640657369000624136) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 1071984262045827132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876937) (lf 107213926907948) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860085) (lf 14227767348) (lf 68723570860085) (lf 68723570860085)) (node (lf 1728715) (lf 747678906030800916) (lf 1728715) (lf 1728715)) (lf 1693419988130267224)) (node (node (lf 100616656707719) (lf 7084333429808762830864) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 116562057658446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 1153025969217847332) (lf 7986815079) (lf 7986815079)) (lf 141304291786944))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 79172890689552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377247941) (lf 131955623329876) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 8707908128071660404772) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261111943) (lf 3522875) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189349391) (lf 954849988058759198) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 1044951123436044330) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 936846584397054000) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973577) (lf 3285391) (lf 1140973577) (lf 1140973577)) (node (lf 100067571941522) (lf 1144008871808237612) (lf 100067571941522) (lf 100067571941522)) (node (lf 102762974726248130400632852) (lf 9002758780282980319240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 140753461166140) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253979) (lf 1080971124496269356) (lf 253979) (lf 253979)) (node (lf 68723839311925) (lf 17046683700) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056347) (lf 81367887380500) (lf 2056347) (lf 2056347)) (lf 8389615675))) (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 11342766245) (lf 9664659472) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 1044957718224109576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 1098969576328527910) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1269899) (lf 3490121) (lf 1269899) (lf 1269899)) (node (lf 91277957943850287122137102) (lf 9298113863140357341214) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644899552838074382) (lf 129757338239024) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856929871) (lf 140750642249776) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (node (lf 11363716799950764670996) (lf 138550008840236) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 974931) (lf 882780298319200264) (lf 974931) (lf 974931)) (lf 16577896691)) (node (node (lf 999903581552459918) (lf 13087719478) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956079) (lf 12885426234) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826975) (lf 9002866873271107174420) (lf 1826975) (lf 1826975)) (lf 14020088513050138345532))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 100065759117336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 1098959680724262932) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 8560226090190170095654) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891648376964) (lf 3424597) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 26941189365801) (lf 954855485616848936) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434513) (lf 17180647484) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735783) (lf 1044932977064640562) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954846693886673028) (lf 3506559) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322663) (lf 8855301942174068244526) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 738668408241160206) (lf 2023575) (lf 2023575)) (lf 68727329169461)) (node (node (lf 352291) (lf 16107044899) (lf 352291) (lf 352291)) (node (lf 140200686117039) (lf 112163071557696) (lf 140200686117039) (lf 140200686117039)) (node (lf 1925283) (lf 8560054952304818077732) (lf 1925283) (lf 1925283)) (lf 2089087))) (node (node (node (lf 7305658333200028598407) (lf 3309873) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 139648178307096) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 1004396186532397094) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 936842186350624810) (lf 16846250155) (lf 16846250155))) (node (node (lf 113809185431687) (lf 3195235) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416572945) (lf 8855364989270316662824) (lf 35737416572945) (lf 35737416572945)) (node (lf 1080978823360118984) (lf 639585917903945736) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372022478413690945710) (lf 140750239547452) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546515) (lf 10603749406) (lf 10671546515) (lf 10671546515)) (node (lf 94902964506261946789871642) (lf 900825483422728244) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007699) (lf 140747018305550) (lf 1007699) (lf 1007699)) (lf 17114783987)) (node (node (lf 1026915284114751620) (lf 86871082516496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17248559295) (lf 116561655005256) (lf 17248559295) (lf 17248559295)) (node (lf 15638241477) (lf 9002812838871671652388) (lf 15638241477) (lf 15638241477)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 900799095143612432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 16107110512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 1153051257985663012) (lf 16577847527) (lf 16577847527))) (node (node (lf 92919001391241) (lf 3440961) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060967) (lf 7527136360068471586846) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832738501) (lf 1098994318964588586) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091565) (lf 107756703416368) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5435957263) (lf 3408241) (lf 5435957263) (lf 5435957263)) (node (lf 1089971177395601554) (lf 954857684640153644) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 7010528434717234380808) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 8781713133058793504830) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579275) (lf 11678277678) (lf 10671579275) (lf 10671579275)) (node (lf 68723570810925) (lf 100063611666486) (lf 68723570810925) (lf 68723570810925)) (node (lf 761941) (lf 801722101559345172) (lf 761941) (lf 761941)) (lf 8255266875))) (node (node (node (lf 2483200005) (lf 3359007) (lf 2483200005) (lf 2483200005)) (node (lf 15637749927) (lf 6715326495137909162008) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874309) (lf 122605076348942) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487591464) (lf 8560090982201348735014) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624270987) (lf 3490125) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 139648580960286) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 97862105399346) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856700463) (lf 140751447654448) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 819750793317351470) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038938879508502) (lf 1071931485487333384) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846315699)) (node (node (lf 253969) (lf 1597498) (lf 253969) (lf 253969)) (node (lf 69823216705591) (lf 13422362682) (lf 69823216705591) (lf 69823216705591)) (node (lf 106994141370981130044981282) (lf 6272640672762163413028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224768237))) (node (node (node (lf 2617368583) (lf 3195179) (lf 2617368583) (lf 2617368583)) (node (lf 129204361732267) (lf 105563317338136) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107668906181) (lf 116009482977316) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 93462515286058) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 100066832859176) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396716465226540187664) (lf 140751649882174) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140203907735727) (lf 140749434224690) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116558434312324) (lf 864780748316999696) (lf 116558434312324) (lf 116558434312324)) (node (lf 12282306713) (lf 113261375242286) (lf 12282306713) (lf 12282306713)) (node (lf 8120901717) (lf 765690006005432334) (lf 8120901717) (lf 8120901717)) (lf 1135041812513980628)) (node (node (lf 1466531) (lf 983075) (lf 1466531) (lf 1466531)) (node (lf 140200551833759) (lf 9371873836529263165504) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 801730896981262372) (lf 1876069) (lf 1876069)) (lf 14093884494345342271550))) (node (node (node (lf 40134926016521) (lf 3424565) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477755949) (lf 94568603549726) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772262603) (lf 1062965521677123622) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 1098971775351881770) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911371) (lf 3178857) (lf 96217938911371) (lf 96217938911371)) (node (lf 91880723694654925561987088) (lf 11275272232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080978823225868432) (lf 738665108900970504) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129856946225) (lf 1071964470836232252) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159239) (lf 92369915953192) (lf 12282159239) (lf 12282159239)) (node (lf 94905178115550791936065562) (lf 1135012667535654964) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1827037) (lf 6272631656766815633428) (lf 1827037) (lf 1827037)) (lf 16577781943)) (node (node (lf 88858040197222780681601030) (lf 7600815242275805528080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 139651399532616) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 936838887815741476) (lf 15906676901) (lf 15906676901)) (lf 141304359002353)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 105562780467216) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 17046683768) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 7010528451209908797478) (lf 15503777959) (lf 15503777959))) (node (node (lf 6198790635083801870468) (lf 3178821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637770743847) (lf 9371810767442782191646) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 14160461872) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 130849266171952) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398537) (lf 3506545) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 105564659515436) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 855758700152225800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347153) (lf 8781695128555888640080) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302559) (lf 105564055535668) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 109963377180726) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 855765297222090772) (lf 14832804045) (lf 14832804045)) (lf 17114816755))) (node (node (node (lf 10000343173) (lf 3490079) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 6420223625954293252120) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 140752454795278) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 936839987327369254) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13758505099) (lf 3440975) (lf 13758505099) (lf 13758505099)) (node (lf 131404458746023) (lf 94569274638376) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125265038) (lf 114354779979836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361578709332567834702) (lf 140753058463792) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5704458261) (lf 3473789) (lf 5704458261) (lf 5704458261)) (node (lf 12819292339) (lf 819750797746552878) (lf 12819292339) (lf 12819292339)) (node (lf 2023641) (lf 8707718961494147710984) (lf 2023641) (lf 2023641)) (lf 66528306159701)) (node (node (lf 4362330129) (lf 13087801408) (lf 4362330129) (lf 4362330129)) (node (lf 34638307647519) (lf 14227767354) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876163) (lf 8560036937906308562980) (lf 1876163) (lf 1876163)) (lf 141304224653533))) (node (node (node (lf 9597689991) (lf 3375405) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 8855364980474223640600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 122606552842276) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 1062942977795948586) (lf 7181262891) (lf 7181262891))) (node (node (lf 81605370723237347941498886) (lf 3490135) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62126769446959) (lf 8855301938875533361192) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912858316945) (lf 140752455336016) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773452495) (lf 1153049059901898802) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691192343) (lf 13087408144) (lf 3691192343) (lf 3691192343)) (node (lf 12215189656) (lf 138550143057966) (lf 12215189656) (lf 12215189656)) (node (lf 8120901657) (lf 801718803024461838) (lf 8120901657) (lf 8120901657)) (lf 1135041812513980628)) (node (node (lf 88255274378863047984037892) (lf 16912769148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019871287656606) (lf 131954281152576) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7047258149) (lf 936838887815643172) (lf 7047258149) (lf 7047258149)) (lf 141304358985919))) (node (node (node (lf 79791760605869319544422404) (lf 3408183) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234469) (lf 9371729702649489375262) (lf 11611234469) (lf 11611234469)) (node (lf 8634004080183119200394) (lf 116009885630506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630956) (lf 1153029268155433002) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 113811198828687) (lf 3342697) (lf 113811198828687) (lf 113811198828687)) (node (lf 91882494649641645491159056) (lf 783720897055146028) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1745107) (lf 8707601867903835865096) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 1071971067906097212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573011789929414664) (lf 94568939159596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723839311931) (lf 1135017065582231604) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810587) (lf 8707601874500905631764) (lf 1810587) (lf 1810587)) (lf 1693419988264583256)) (node (node (lf 100617059377319) (lf 8855211853688846254096) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 13691191372) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 1098968476816998436) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304291885296)))) (node (node (node (node (lf 1597579) (lf 3490073) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 8855364976076177129488) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 1004393985495842824) (lf 13490512007) (lf 13490512007)) (node (lf 66527500755017) (lf 855775192826642470) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7379454317793767399558) (lf 3342661) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049810447) (lf 113260301500446) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 116011630624816) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368015970476) (lf 1062953972912341040) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114908697059465) (lf 3375481) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524299813) (lf 112161729380396) (lf 64325524299813) (lf 64325524299813)) (node (lf 729159) (lf 801715504489578504) (lf 729159) (lf 729159)) (node (lf 1153054011731837136) (lf 1153055660595642472) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 105014032031887) (lf 1597492) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356211759) (lf 131953610063926) (lf 35738356211759) (lf 35738356211759)) (node (lf 1040479) (lf 140747420958740) (lf 1040479) (lf 1040479)) (lf 68727329366077))) (node (node (node (lf 1351813) (lf 3309861) (lf 1351813) (lf 1351813)) (node (lf 32438747504683) (lf 94568200896536) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614661) (lf 1044951121959649300) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789159081) (lf 1098969576328626214) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13758734481) (lf 3293521) (lf 13758734481) (lf 13758734481)) (node (lf 1071961176664260774) (lf 95668786282536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434573) (lf 129757338239036) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361578709332299202606) (lf 140753461166128) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5704687637) (lf 3383707) (lf 5704687637) (lf 5704687637)) (node (lf 12282290327) (lf 1144009971319914542) (lf 12282290327) (lf 12282290327)) (node (lf 1827015) (lf 8560226073697495678984) (lf 1827015) (lf 1827015)) (lf 68727597867093)) (node (node (lf 4362280977) (lf 13826023502) (lf 4362280977) (lf 4362280977)) (node (lf 106115691372719) (lf 17046683706) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892547) (lf 6567806592340562624548) (lf 1892547) (lf 1892547)) (lf 1153060609606975708))) (node (node (node (lf 11208351879) (lf 3457327) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 9371900836136794882072) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 1062972118612672548) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 8707664936990316838954) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387275) (lf 3490139) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695672361) (lf 9371846801737359360040) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579145) (lf 140753059438696) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 1044939574134423612) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893331) (lf 13087473688) (lf 10268893331) (lf 10268893331)) (node (lf 34638710399019) (lf 1080963973643681844) (lf 34638710399019) (lf 34638710399019)) (node (lf 761939) (lf 936826793187835918) (lf 761939) (lf 761939)) (lf 8523817079)) (node (node (lf 774711505958748292) (lf 83572547584016) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356260913) (lf 9372026958916594040896) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852564517) (lf 1098968476816900132) (lf 7852564517) (lf 7852564517)) (lf 140204578889919))) (node (node (node (lf 92918464454791) (lf 3359035) (lf 92918464454791) (lf 92918464454791)) (node (lf 129753983303844) (lf 7084369466302363254814) (lf 129753983303844) (lf 129753983303844)) (node (lf 12249052440094493458500) (lf 122606955495466) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139104396091627) (lf 8707908131370195288106) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7600842271574581174410) (lf 3342701) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 63225610018867) (lf 954857684640104492) (lf 63225610018867) (lf 63225610018867)) (node (lf 1744981) (lf 747672308155727880) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 140753058463804) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563877013) (lf 11543085091) (lf 14563877013) (lf 14563877013)) (node (lf 4094124077) (lf 1135023662652096564) (lf 4094124077) (lf 4094124077)) (node (lf 2056403) (lf 765693303735009300) (lf 2056403) (lf 2056403)) (lf 2056315)) (node (node (lf 127005875314855) (lf 7379481334988652527632) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 131955220676686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 8707745998485074772004) (lf 7047274567) (lf 7047274567)) (lf 141304157569216))))))
set_option maxRecDepth 524288 in
private def p37968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f284dc7ef0d9e1fa284cc7031227245448950978b361a343dd50958b361eea849c6250ef514462018510a12306ec51f508f8b361f02846c1eb0669217e26c8f5c854f0a9c4a2891510bd41f63bb8931a0fa24c2845d005111942262ab859509e604dc39f8507210f41b43bb507189e604dc83850858c4610f2841c46d0b1142060a08024a0ff1b3c3ff507d9266248283dc82b11c624e283cc7870e8241de1be87a4a0eb1db482ac5a50fe24152839c4f320e31cfc283506f81ca048a809c5770ade404a836c631124141ae044807d004941a63af8ffea0cf0cc4832c36b20c721dc830c933110140263c0900890eb24fc43a505f8daa41627cfcf9f10e94176806891ea0b7105c467c93f119e14ba82cc7670ed6173228ac55b0a29224e44a8892a0af251445cc915117141563c887e6a0a71d043bb4f358ec23cd2828c2fd1e89413e2a986230ef541367948024a0971e4c3df504989ba12da823c67f0f2a1eea0f0c5e903c141162c387bea0870c7c6f45041866221e64928878903b249440e503f927e40fa7fbcff7127940fe44583e4a07b1b34258503b8b4a0f243f38587034940e63cc87970b9940de01e8145206b006c065503389f61e5c3985031853e3a5a817c0eb096540b627b85970a2940ae27b8514a0531004288502789ee14427efc6590e0e3f7a812c129060d408e2d283d10d9e1faa050c16b083e152204fc09f001202827d4c6070bc63ea2810c6d50db2173280fc2d71d35406e19483ad203540763c383770f49406e184837d20330bf476050178d821b1c2e650158b4e0f04809c16d034940460c780dd034521f644a887ca01f197c12b500d927e24f2805c59b0d1a1f02804c59f0eca0eec3e5500787563b4a802c9331261400e49a90010a0d231e46387a5124a24d2462c2fd0649228646289331141400649288c69fff167c3c08ff50f963ff64988ffb926625027fcc6070fc920de4718836904b24cc4124ff7927e222a7fac7810f4920be417893f10453fce0c781a483af00cc0eb4ff18b2e10042894d0381520ab4681484380ea185e421892b1015185630b86150a913fbe3b687e69f4f072c30b8fa69f9f072c1a983410a92185c7e7430d8b86171c096830c9fdb171c2dd805b04153f760e68fdc9fd700f4065481f91c6207a7f4c0a901853f9e01e8f2901853f963068faa9fc717943214fe18bce3d6c3234fdf8bc61a727eec65f015209ec12c4fdb85de3e167c2883a9fb317ac3504fb781621622066c1cf1f6d0326064800b01990d16304872d068a1f6c3b84fd3839e3f4a7ebc5f10ea13f56329829f014609227e9c1291a1d3f46051829904913f3e032820a9f9b0f741a9489d91c222727e5cf7f10713f262f1869d1f8f16ec3214fc581963f0e24284930b113f060948fbf807a05127d7c6eb1f5d3e4e3758f929f7b107c0124fbb87da14041fe430f839e16ec2e1820f002a0c3a7dcc83b1f0a0bc27dbc0130036083c2de830e9f6b04a47d9c1cf06193ec60e185df063e07527d7c64f0ced3eb62ac85489f57178c3214fa98e0e19127d3c06504193d560228f5491e724744794fa58cb21a6a7d1c4791ee13e862cd87be9f3f24fc48f4f9d90a220045164f8b8c0e1c347c54f9b908624ac43082ee9f330f741aa4f978cce16227cac03f03cf07240f34f279eee0bda209c3ef0922104a410c1c91e4d202640488209f27193c2fd8f928f8b07243e24f938cee16bc47c892b11c91f162f481e48f7b1ef42ba87c49f2318343214f8f87de104a7c6c0650a913e2e3ee86de9237181c3224907920e246a7c4cf8511f53e1e02f820a9f0b24b44314f83840e082400985bb04b53e062f988ff83920782402c80511fd3dfe49588429efb072402385f503c9211e30386429003200442348ed8b5e20144764f7b87e201842578611084d197632d865d0b113de61788f77908624ac4304f7590c20bca7b9c845109f24b442746a383921a8a7b8c3ef008e17d42074f6f8fba1ff27b6c3ef008e17d4208484d925621327b5c5970929226e48e889a9ed3072402385f503c53d9e01f80c29ecb23f441ec91d1079345e33480b304b1343e395830c9a07199412b46a3860e0c2400685b503cd1a7e34f85b30d4528b60e3804f053207ca080c93f105d03fe07f80130201288e19b8354940f281c511874714592c76026860103e52ae655c8627163933f66818cfd1a160a2c6874d039a2e340c1428cfe9a2f0a5c1418d169ec719641f984850b9a1b5c23b4f61815a197c12d4f5f9246249444748a5924e192e48a88a48c93192c2d8864899eb086c1098cf49ebb168c7a54f5b889e11042a44f598cca1b827abcf3f035611960c7802488bf119429a845e9eab0fbc28785f108253d4e3ed87fc9ea3198c33085888c6324cc462462f8c6216a43174f4f973e19bc5d148bb88d211fa403c80711753d362d1841b08da134c2594f4b883612da7a4c72f06191b96332825a8dc71b942dd86e29e8f20dc47189469e8b06241bd836a9e8702c412c4f418bf6194c35d4f3f82ce06340d54f3d8572083a349c5e50c811a1634286930b993cee1ba838916213ce634386950b993cde1cb8f3585fa0cc2799c2fd06e20c92798c5570eed3cbe0c18f2d811e0d4a795c59d18013ca605380ab0b113c9e02181e69e4b04a41854f238386075a790c03d0189) (ReplayFast.packedGroup 6 0x448625290570f9922862c583f71142141248bc49f0dfe201e4038916a23f059c012511d8ebe446e3c087caa233161425c511787aa06a288ac5f1081d444e83685028eb311b425847538eb216d43a94f859e463e1417c51118bae3c8a873c167025d001e00388dea1831db43f350bb8bce103a852c5950f0e0e0c3d250498152032a81ec66504b13f4602385f503cd3ebe3c887e49f0743ec3f24f6388d2127a7abc045081d3cf623684b299eb1ab41dc87ce963b106c22d49f7806e00ec289493f8086145a499c169004924b685d90c0925702ac7b149258b4e3d5a491c55d21cd24763b290a49233136481e491585b627da485c5a32091075e2f081d68143169c0504901839a3e0a47dc5d11f5d23de0e28fd091c7086467a4895843a2c720f7c1c503dd09260e58f3c83e707140f941f1838a07c20e3c1c70491091e0e382468497071c12543fb87da0fea1fec3ed07f90ffe1f683fe83ab070c0ea44a18b3a1282283c4f30a0d140e27985028f97167c3e5419d8b4206723e6c59f0f991f262cf87c88fa3167c3e844a78b3a129a252c59d0949127e2ce849e8947167425141d983860762443c895110d21ce44a887291b7238c46d48d791c6235a415c8e31055229e47188a6901f247440748dd925a237244cc92d113120ee496883a91d724b447d48ad922a22b242cc91510b1234e49288d291d32494491486f924a21ba46ac93311a922ae49988aa90db24cc4364725927e1c9246cc93f11b121fe49f887e90bb24fc42e48899112242a470c88911ed230644488c0913f222444f48bf91c222fa40cc8e110312046470881091cb24ac47248e79256240240ac92b10291c9648c87248b5f23a42d748e591ca16ba46fc8eb0b5d237647385ae8adb23742b648db91be15b246cc8d90ad9235646d856c8a5f235429748d391a614ba46bc8d70a5d2346468852e83eb07140fa50298ab2165c814510f82c206923e7c59f0f9d3cc63b08f308a2316642884ff98b4a3fe2868c55d21a13d2e26c8f4aa1371e4484d4ff38b4e3fca812c1cf20493f560e38fd49f0f072c7c34d03839a340a7b0c1cd1ec1343e0e78d0e9e93073c7a446e5839a1b920f2c1c903c9102e1f7840a88230fbc208473189f61cc27a1c1cd1e8504be27e812e83c707240f141df8392077a106c1cb0419083e0e5820e84a70734129420b8396082a104c1cb0411081e0e582068a3313dc28c451389ee144a28bc4f70a2d11de1f98476881b0fbc206440f87de103a259c5a30965109e1f8842684b7073412d4255839a095212cc1cd04b1095e0e68256896b168c25a44b18b4612c225bc5a3096d12e62d184b88fdb16943f647e58b4a1f923f4c5a50fd10c2e0e7830a860f073c1834309839e0c22792c1cf1e4906a62d381a88347169c0d141a58b4e06923f3c5a50fcd1fae2d287eaa0eb0f0c83a50338ece40ca68bc1cd1a2d3cfe2d38f3ea21b057c0c141ab8b4e06aa885c41d0a91442620d84db08c5441e8088024834f169c0d35105a0ba1dda881c035012d44061e79012a1ff16f432150fd82ae0cd2288c4f70e9a14427fcc76b1ff143ee3a6874b202d43e633f9058a1ef182432350f58b46106c2a44831a0c220c2808c5a7202143ce2808caaa0071d1c80150b185d61c0a451d0b1114522be47188aea00713cc2ca8391200543c64658938a1df17a432250038f4a04fc80148a1914210e2876d06d0ef143ae06e80e3004941c62ab859520e143a622f845d0bca182c32150e789ca02440c1854508c543963b08776a1c71d7c3c0859507221d0483e87a4a1c324843b9503f962e40fc8484f5f9ebe0f920f0c1c903c140fe58b8b1106ea40fc87085a5156e06c40de8a6f13ea2c8c0b082e921c60d4c1e78e8ca1c70e541cc81a901d22be2870cb1716220dd481f8ab716521e2c1ce859f164a2c8c3af82e90f96437e7fb83e4a1bb154c86dc6290ef543663ca87930b99435e2bb85870f85435649288a2a17b1a2485e482d912a20b281fcb17207e424285ec67f0b9940fe58b90bd207e06f486689f521a7139485550d182c202440c1503fa07e2ada7a5c6d11e9540fe592903f219f06c4537503f837a27d45888f3b1302261459484e50b3e1e2c1ce875f21861f2c57c893d927a0b3c81f50cb8f220f4484d50bda1961fbc3c88b17036242f453750cd8fde1e4480550cb96322adc58b8b11164a2ca4314855321931d7c3c5839d218f1dec48f893f0b3e24f43e54ffb8f16167c1d787650f9522067fd8880a18b1e2c1d79050a18705842d380e90246068c03e8089031a1192860c5a50d9a1f943f485430eda0f4c0769048a05f169c20d84db205d42fe3b0877aa17b0d4c7f7c5a7079e3fba85dc5a70d9a03ac3f2854320913d2e2d38f4aa17302f40124f4b81ee3d2a282c4f30a092c6e3128629163542de20b843ca16b1c14859c92321632494488480390f20cd2003c00711c2200a28ac4f70b321452857c09109ca048a856c18302ca0d4a81ec41b207942ae2ae8091024602940658041007a1174854c545030542663bd86ab2132249a465c8e3119522ce49f88b293ef0ba417389f6a14f00d406150a3a1461c0a807c1cd201d42961dc908ca1474034486509b8b4a426a850c5230a420cd284fc4f30a9e04fc3a2858f0a0d40a627b90289fe313dc7f8509d8c52154c0378417098a)) (q (ReplayFast.packedGroup 6 0x292c1f48a3106f62eea518cc091b2e46c460b87f10ea628c460a51b1875e2eea831c1b9144d310e1a58a2f1741297e2cd86970f81292e1ca83c91742305c0ab9063177528ce517835114c528c63a38d9c945f31841a8834b08a628bc1f38a3114b2114c3a2858f027e45c43b08a46946304d451887450b1e45c43b08cb10fe21d4c8d88ba294632edc09a837b1b2e49ac5518b9d246e0eac6c78b51060e059c92e4a2f86a20d2c6218a2f14620f2455181350e8a427c466887315120dec19282fd150128c61a58351188628bc09a84531462297c5ce4a318e8a163c6589170945f28bc5258745213e04fc52388cd149a21cc92a4a2f879228cc5178a3124e31d1484f813f06f60bf48ff526d8c5a44be03a8d91902223d2623c4e5225d310e1a5835118c2310c09f87450b1e114c938813f0e8a32c49364c4398862e745258a5f976e055c8fa8c0c9497291452f8a4b188b43144408ffa9887310c82a87670612296482a8547026a2a8c5ce8bb7246e36441d5926b24ba2d42621c7530b4a296409a8aa3173a302c5db923724a61d042ca818923fa1e1c6c98c4718863114437856d06120c1c233872f24f306342c45277895613aa93ac035018949ce23484a2a4e345c46d6875b20aa1d4a937c1b9141549b6229858f22e149ae0dc8a20a4d31a3c3e05267827e3672932c5830fd1498e09a813f14b9447e0b5911ea4c303a40d350638eca0bf4831525f85fa0eb4832923ea3e31d848f84da58772369292ec3c524b703a40d452598a6e14e481d51afa35e1dea92bc3e9078e1b8292ac2fd06f60c92929c5770aea0f248b3925187921f9a927c3c50351416e2ce905aa49b1b3c38d524b8a9e43b68768506a4931e1c33787a6a48f1be43bd524581ee069a91fc15b247d490e2e1869c88ef11dc2c452418e8e369a91fc3ad1e69236e46d8938a47b1e643f6523b8a0e47fe8ff8324a4730acc1295237976e0bf45ce52358cea1e9a919c46911b548c631f84e508bd41f63a0907ca45f1d0439f8b7ca45b097c136826b1cd548ae13282671d2948a62de8754a44f010c912c5f303cd488e26d8b7aa4431a3c13f521f808a3e3a90ec0ed0245486e82e877a88a7153c2ab8a58888b114c2228548a433182c3048548a42f17cc3aa521594c2485455451e18bca4782821c2fd14153b76132826b1cb538467088edd20863b3a76ec315063237e2708ce111dba3c22909c5ef242521f643e88cca42b06cc512521384fa079a908c5a70b4a0f6a907c1571e6948362a7920b8e8a162c8b852098a9e162c3a2876122e1481e1fb8504a20b188c85f4cc1a1e23fd2504c745141132ce3a087cb8f0244143e54cb18ebe1d845d24c6186a20522629cc531982315c18c8cb098a73184659831f18a5318618a831118c1481613d900e9dbb0c4476e520390fa2522900c54f0e7e16348b851ff919621c28fec37d118947ee29c81a4a3f341747fd507da0fa41e2820c7611ff60ebc17e9041128547de0ab91f585fa0ebc3b29063a18a418c19851f3909e218a844c761211147c68828ffaa3df106c26c8462a3db201433c51eb8d9e1faa8f4c6cd0eb1479e36787e8829f166c34684948293053c0068148a3cb1cfc3bb447d8a9a11f28f1c6ad0f9d47862f187bca3bf03dc25c51dd8f02400a8edc665055a095a8ecc78b07661f2a8ebc8e91e61475626a84b4a3a70fcc2c451d18d9a12c28e7c547035545661d99158a39b1d7c3bb51cb8c6e18f42e651c98cb2173283bc78720ed237e46f889d07f5471e15c86e0a38b1834004820ca387227c42046d78dae1b4c2e651c1a056409c3dd8143237f17b420751bd8ec21de28ddc13f114146e60c780f1034546de2138548a36b43b428151b38f0e23628d8c3911b3946be46b8928a35b234c4a151ab8b7a1d428d4c36b110f221c49d51a78f2216642ad902b21f61f942a390f9030608e438d47298e521d428d2c0a50185468e3058692a343106c258519f8106058c0c1519d8c4a1df28cdc569090146661598f58a1f31a2487c519788d223628cac5370a8e060a8c9c68d09c61c8a8c8c0410819463e20b8f62a31b06ac077c0ef01e60092124c05f0491462e31490bea31312940848702a2371d9488d51878bea3e3a8c2c3f508c1460e20d84eaa3030fd4282517f883603ea8bec6590d3945ee1fa8733204d45e62a184b8a2ef0f3c0d251758d1a137c24a85830f8545ce45c89450f9d45c68438506a2df010420747a1a1e21e828b6c59f02ae1d9446b89470f9145ae24f90570f9145a605280c6a2cf151c0d2516589b244e20ffc1ff0ede18628b1c76d079e1fb28b0c8ad1051026602b8098a2bf1e048aac75f22a9457600a8144906b22e441a515ba1b216228acc6ad0f99455e2968776a2ab1aac3e45153807a030a8a8c68508de12528a7c5cd08e61b0c258514d92824014852514b8aae438a8a4c64f0ba218b48a3c679228b23ac47851438f0245063af87c891a313cc231845f082a0fd446886310a0544fe00d8144a27b1e2c89dc75f0f9512b67a884ad08ed44e620d84b2a26f105c25048dd91ba23c289ac03b081944ce29c81aaa26317ac34d512f812618fc091845f008244b605280ca926705bc499512b8082032a894c8e90ef5449e0d385470b0e1fb2464d057093d11f61fb850508fa22b4464512590ea3cd2891c1e90475) (q (ReplayFast.packedGroup 6 0x4abe107876b0c261fb2956c40124614a4e87d92930e3d4aae3e092930f7d15962ac91ee893f159424f52a98ad2127a953c1a90b0a151425c52a58e564a8e2f58750a53f409c94f902aa54340ac8138129253f01140a2529d89ca18fc231529ba1b21ca294cc41b0956118a94bc00901894a2630a820ea4c713b461e84eaa4473cfc8f881ab124a161421184b2a3e315140b584b31fe311d40124da1896e12d42a28c958b0a06aa61ec5591fe114be2dd864083430d4452181a10372281429780bd16f114be23c880903420d4452181b9140a06b453c8c3d1666022c1a58b5d02ae2e0c3b08557007a02ec0208b01192a048c29780eb16e22dec2ac92310a262e042cc84bf0ce60b3434f8eaa992b155c6d08c95244530f61e280e923e24972297c123019e03ac01e8b7b0b3a105c23484bd0a5e12840c988b7187a234a6d0cb710aae368464a8b7a9ce71fcc1e483e8992b164c3b0803d0176010408e8b01192a144c2cc8b850726498a64ac0bb1602164c29c8e7303460e541e48b63030a2e1c1bf8c949b4313746d083c901d606a48f8c1a70a7215dc882c03d21d701042894da19b4241742ab91051701232635a841708d223243e8481da4f643aa0d0c35114864a241a88a4303422ccc1e28a2e83432d8c1f3839506a220245c1834b16ba06849488a43133e266c0d6819307060dfc53c8b8516020f242cc80b5103a1a3c3de87c10e9a161c86c86350e460474891d11f034520765c381570ec2155c6d091f112861ccc474881d10f21ef485f8177066a09f430d9122a52b342c0ba8d7ea5271e4487c8f82a523368c52141a186a2290c6d1929107ce0e541a88a4306962d740ab8b830ec206b453c83c9078a2e1c5b18b330f1606240d092931b421f4435292950d6a13745bd5295824608e439052939282250c830887906da0cd414182991aa132563c5859f0d6a11a43e8894120c223541b68c31050e32520d0c1890f160e544cf899b014a038c07581a1033e00945bd86b50fa22504412906106d60db417d823f025e2c0465bc131017e06542c98b788a5f11a425e8417196e128445c852ea5230d445219289a51228ba947c5e304754a264cf899b24f61194052802501c6368a875d0eb08c939ce05d8b01017a2de400585390ab249740d48b7116c6094c59980eb023a0eac11f8b7b097a39ca931c5170a261ccc2cc92631709119693d81a9034e05ac2325213a0b21faa06fc0df01ca0092844c08b00fe0092630c03f242528be0d68a78901328bc6308b8316fa0d2c5ae880921122e12923c7870f49460605280fca0bf40e482ac7e720be1fa26d5c09302453626470884098c328bc1a88a42901328bc1a88a43145e0d445c1845316fa163c09b8d890fea06b453c88091282403431891811b5520266c487f5145e2df41a58b5d02ae2e0c3b084f306a2114c4048dab18c2432c5c3859f119e368c20a83c5246203a45b881a7082e16145bd86d1097136ae09b858f1186141c28281b90e6628149188b7107ee2de42cd868d212e138c6d4c583092931865178b331b122df42c7834b16ba055c5c1876109e60d442298c61170e167c82a83b9119e2dec20a8b6303121e2c46c87d108ce1a9425884dd1b45369605686e498c336243fa8a2f16fa04dc1a58b5d18c20f245b183ab1b5120263fa8b7d026e163c0ab899f13360fd428288cd101205dc0dc8069140a36ac07480eb16662dec82a8b870f220f2492887e91b4a1dac3b386c10be2173282ac6b507721f443c58b629b57048c24484e5232136265178b7d026e163c1a58b5d06a22e0c22992471b120fd428288c3201a06b453c8dab07920f146d08b329b57267c4cd8da5170e3fec5b14da58fe21e4494492510fd219642f690589b432e043b08cf5170d36265178d8916f22df409b858f17060d2c5ae876106a2114c0dc81ad140a29e49478da116e20fdc282863112421dea6d0c0931b420f1492e80e90a8e4a340919055045e18dc26d82c5057a199436e4da1812628bc5c0834b16ba31845998da10a7215142a3845d09b62dec3578dab20aa36926d0cb8116c60eac948812301d62dec25f86af1b563682948cb8109b62dec3578dab023a06a26d5c3e71b554a3e5178b8106962d745c18c610c36188c5b8809308be136c5bd928d24ba2ccc3578dab07ce1fc46d2528d8a7215142304da5970e2ccc3718da49b5736ac1f483c9078a1b8a923ca2f16fa04dc2c7834b16ba2e0c3b0835108a61ccc8b84d89945e2e045be81370b1e0d2c5ae8b830ec20d442298c611b121ccc92581b90c36188c5028b710126365e270845e9b132e0409b928d07ce1fc45c38d890d2e2c046cb8b629b4706e45024d97875e0dfc6cb4d898ec22d8c7fd83af128636246d188e9248d4a365b187bd0d2e2c041bf8d9ea51712542c19096a5131e443f892530f754a1e21180e70965448e0349122a50b49ec18352838b861d52940c3791d8948c60499230a4ff056c820527d8ec241f293dc18d02ce0692198c3150661498e33a8a4aa387470c1fd50e7831a439a92ac25f1d0548de0c5837d0f0e497a8d8c3ad02b648fc0c58c4390f620dc0ce4a4b8eee24c43d54a2f8696292c1a88a2f035a29645238a4d10fb427c43e923e94970d445178a33835a298a438c871146320ac0ca4a2f945e2aac621834b18c228bc1a892631466) (ReplayFast.packedGroup 6 0xd3410681e511c733ac68c88e31b6e087c68253c187de0fc42ae8460a77f06bc4ab53bd8e2a04846758b2aa77706b44b453b98372255a0a7c4e3029d4ede4168194a76b4c7413f5255a4aa378a9d9c5a509f20fc491cc76d24714ec626a814f87de0fcc0a753af87de0fc49d6c0910aba11728e8c4dd07e60fc48e84d1999d634646ec82151c4548e60b28548a3f306ec4af4ca9835a257a63fd2f3135e0f1c4c883c912d231fc8d8899e98ff0fcc1f880cf01a631e625c89be81c3038423a84b28f4316343d085068f57136458e43698a1e10421b3c3690ad60d9a3d1c7a30ac21eaa62bc0ad247131463fa84ec985f155c8fc90be985b30b463c8ca9053e30ba626cc5118ae31fc1358c4c98af098462b4c51993231441328c78a60b168c0909304a743004c0614ca794de06b451f4c5fa742317c1358271194d317e628826f18bd104e02085ed08254eae6318cc904d632b265acc59196a09ac64e46c58d961b142e6520581524812996c04f265922560e28894a75307e40334c2380b6025a60ecc1d18454e9e2dd8256a74b04840614c5784be315a9d1c00f01954e8665f8c9904da315a9cfc0a904b200fc9cec5b303c54e6e117871ca73302a41294a578936295a9cbc1b1155d4e560dd8a34a19f169c867539386764e463068208a71f3f2c0f7536d8bd208dc01c81e2a6d308c49b44c5b907e20440394c278b761a72126c24f049a08149b6820c983b3074613821f18b530761108c1ca71b18349c3538b8c2608329c4caad035a29929c3c7131f554e1622b809a994706b452742058b7e08140124c2398a2308c1118ca2a7071834106538180b6015c1605365a6ca2a5a5c5c3b517154dfe4268fd4a6d318349b1c05b0419312632881c6983b089460e4a778b4a169c53b8c4926c64da29aec613041131a602f82069893312453bd35d14ed31262d285a726d22a145d6c3bd1759307e60f8c69184608546284c1f983e084c10c8c1c983f307c10f8c48a6fb193c33c4a778b4a169c53b8b3f075229c253bc5a50b4e0e6c1ce8a76a6f7126c7a0537980b6082a619c05b040d30b66168c3298db18341054ae995d24de4624822118d94de610d821318b52ba66288ca3042e31a2561c5790ade49a255ec5a30b4a2af456185a30b4a2af43578ae8a6ef034c5724abd8d5a1aac55e4af58b46169457a8ac10d6a2b9a32ac6550cae236c3d453759f964d429b9c1b126e306f44f3536f8b4e06c45364a7d87520e8c1ce8a7ca6db00642e6536b87760ebc54253698b4a169c59c8a73076a2d229b3c04d26954d961d68baca6c70ec41d98a96a6c3184c105535f9076218c179535d8b4a169c1d383a507322a329adc04d03e94d662d287fc991b123493b4c33991a0a1c61953558b46169c0529354a6af194c0e35355823603ea9a9c6f318cf17ec3164c2d8b46169c1408289051e0a546338c2d00be02940815351809e0a8c9a5534f8b66190a9a6c6070b46169432c87070db94d2e30181f2a693028c99952418ca649029a3c6530512028c9205345835a27929a1c0752683203c432533f8c5a4cf6470884a81f7015c07d533b835a28f2998c0a3050e490699882ee8a5b184c7c3432f827e4902196c32f0a5a0cb299cc0ad0556095a99bc25f266b00ac7914f659eca19e28e3c6590c261c2c25591c6a667194c14482f3266347cc0e3532f809e1804996c28d26570bcc7bb81f2a65316a42d68678913f227c4095261878a4982993c6b50f994b0601a811b25812f8e25f84c317c54c962038494a2b7166c8ad4f938ba23e4a8acc78b22b14c8e02f92aea64305b41e081a8a63f156c044814303054c76054825aa63700ec2f38451081d4c6632f85ef04f21a7298bc6250c462b6a98ac277007e032a989c27925a528ce5198aaaa6231894987c2d303d6388a967c5990b363e3a67fc5ed0be21ef2565cacb0c462b12675ccff0442086c1128cea99ff4b3c111821719fd4b3e9678cee9b8f00340624b2b963639a46f8825f1d252c6e58d826104d6371a58dcdd904ca395255ccab716362ae45954037806e027236ac76b0412083436a9302a61b085c10d8dd0a6171c1c7d55309803e0044065530793aa188c4dc5305891a13aa981c017003241626e9ce511ba609947464dfba6064c146fd826f1bd54c16135826d1dc14c0e6e98e9f04e23a32980c2170436374a97fc9cd1372130c4df52fd83a621ce3a28872a5f7478432152f9847e398a97bc03f03bd4bd64048356a5e71fc41f452f183420d5a977cb0505fa2c4a976c00f018521ce84f813f119a21cc1934e89847e3a22975d26f148d4ba67a18588a5cf2ccc11f8b62a5cb199412a52e3940a4b860d78a78a5bf441440e52dd942206bc54452cf843a36c2744c2c71b7939365c18bbb05fa2e826f2c18b247e0eb49674dbf9b7e3934744825f1bc9393613182671b9d36fe72f8e4d04da36fa96dcf29220a030a96cca030372290296bd02702994b563a2924aa5a717bc47f52d1807a0532967c87720c20d9a124c61304914b363048770a5971664344874d0f754b2631f91eea58f0f2440e52c581ea03c401252c380824b0605280c4a57f02a406252bd89d24aee39184ab0e35237646e862ca573072c0e4823aa56f010c28c51fb8aee47ec28b52b58086011c28952b38b72003c2e581450ea240aa958c5b30dc1)))) (q (q (ReplayFast.packedGroup 6 0x1282a69c6230e493ef61f88fbca9a317b413f54a3a1b2528a8bdc93328e243d23bec8e921aa1df48bd8438a99f1db41e687eca99b1db41e691eaa997149446a54c98eda1f92a63c63f0e39231e09c88c6a98b097c6fc54c382723672a60c5e30c8152fea5f82d705c62be2a5fcb5305922c8aa5ed4bd16a60ba455f54bd859e0b5c57654bb8e7e1e92a5cc75d000d52de55f82c9156d52d63b587eca8271e443f7941327b541fe3f3907f0fd952ce3a6902aa96314a446188b3094d52be2228646a95b136c7ae54ab8c46132438154a98f221fbc93454a7879a426aa52c4bf01a64ff241ac4bf01a6067441a93fca9471f043df874b1e71528604984628947066c25150b38eea42cc37f549f88d222cc46c949d8a4a3d8aa4dd49b174e0ea45df549b87360ed45ee54298d9a50a2a4cc5b9292f172c3a85495802a07f40b78d0f0691524e01f942aa35716c48d55491a35241daa47c5b70b921d42a46c20f0842184c25c548b8c2a0832a44c5b70b7e190aa2bc5b128ad521e2df85c90ee24fd2a42c5b70b7e1902654c5bf07e217141f98ca8a90716e42e08642a43f16c490f51718a9e45c2a40c0a52901467691b8b9c8f43153c3d094590f0e18c456989212339520602b80f8a30f011c8c34cff8c4a51fa205ccff081551fe3af878b076a431a97dcff925f53f1e2d98fc6a8fb010c0f2547b8ce61c12a3cc4570c9151de26d921ca8eb010ca1e5473814a03e2a38c76f0ed23ce2a37d2191f5551b6103820900c61852a35cf031d7609ac70654698166096aa33c41f1f59490e2da9242a8cb09ac70754638cbe0962a30d461076a0eb45d25461977e0eec5c6545f8fe25092a2ed05d209d516e3748625159542ee22590baa8b3153c83954578b761a62a2ac41f010e1182a29c5b30b861d42a22d4452545514602b8096a1830f0c860544f8b66170c3a7544d940a0bac564544b93be0b6452045338a661622a24c1f70579511e2f585ed0a3151162da85c30d3146ce2d091b2a88748dc5695441883e118aa1fc65f04a950f62f781e6a877039c09154398152031aa19c38f286650baa1bc081024550d6800856ca867074ca18c93510de0c9aa17c675071e1e8aa16cf7d08bd50ae2f981e4877b50ac1da83bd167550ae5df83b116b132ce3af8cb2a3af475c49a542989ba12d26e6ce711cb609ac6e65427884612e2a12c7910f81508e20e8faca8431b4407684b4a83f168c20d8faca83b1fcc1f4541b815a0b12a0cc5850965505e455847ea82b0ed489e5413a1f21f02a08c6750901460e230918308bd503e101861881c3106c070540d8be61d42a05c4b50972106c27752838b664a0aa04c3c725e5501e11f836ca80b27dc0c1540392621dd25c8c2d707321abc1f2870312262242541c3a107362e4253eca7d15062a32a00c3870e821e929ffc6af27fa201c38053fd8d5e49ca9fdc91505c22ada85ad0b50ef54fe617482e3156d466e2b0919a9da31d0433787a297ab18d431d903896df376c9158e5696d32dbc3a0873f16d12dbe5b7874517a9397e72f8e751da20d847704e5fa7f239ac1ae8e5ea7f30d8c1af8ec8a7ef09642d981e6a7eb0fc427c8548a7e7169427b85990f223ca29f8c0b501760092886c55b028244329f7c42309cd0396072820127c14fb6298853d03054fae2d985bb0c8d4fa60af812e9bab3a3c6ea82711d494f9e0b18066a753039420f93a8a7cb4b4c47f85f30f754f8e7478e990a02361a854c53521514f8620f8066a78b02449e293c095070e6c54153df88c611742f38f8ea7bb015c01a809aa7b71e4436787ef0fc94f662ae8183012a0d4a9ebc94120c20daa84cd273100e1c0a03dc75f213101e603c800100f51dd63ba85210ef94f563e7905724e5444e2c5854f0c460fdc889877ca367062c8d953d382c602140c1513989b644e29e8c75f0f161aac8b553cf86e60b8c1f244ad8b220fdc25653cd82da0f2c0d44dab89ca36aa9e5c5850345481e2c5920695070e5c1ce8a82836f28d40db89dea65f086c9974de585fa3792924c5912491497e0c5925ea2eb166c8ba48a18a9a22829b5c5572379328e0d88ca2840b072c1024af587464daa55ecabd15e91b563b686d499eb1d9467a53c982ce068a99bc21f266d48ae12f922aa62b114c60447258aae42fa27ac4f50e490da62f88368a617181c985517781524c5248cc16d22ed075e2d289188387070c0eb472d8e5a170c2de86e10e5e1fb2288c5590a214f1e3c5839d22753fc625b84b508463fc2843c76b0ece40e480b87e89f5b13dc7d644ad8e7e421c28140af8b1202bc25653c387de0fc42df85b70ab24f0a73dce7b1d56098477a53c58b7e16dc3238d190c85231e3a388c70a0d4f0e22d845d0126190a983c4e1275d3c5e1f785c90b6e156c78ac751204d341678a8ea90dde3c5a654c6df097131fe2c387c098f30fcc1f88ca9277e34140488c7f0fe21fd46db89cd13aa26e44ee81870aa61d7c1a689a702b642fc1dd891f020240340ce87cf019e1a943558c7898ff17242df8ca9069a34140bd84f903020fc49df808f12ea16dc04886470022079400c820d15d215243b883e90fc6275463f89a69a0b32a41a88d049b6f4c1c4e64d05a77e32a400885bf0b6e00644ba8d0503ca346432388e3069a083268cc4e5275d34164ba8ca9002216fc2db80190c86) (q (ReplayFast.packedGroup 6 0x39c5ee855d01222f1c0b2834f0946148c28f87e717ae529c5e484bf08d24f445d347e7994606c40c390af019e526cab18f470339128e65181b1178605941a78ad5095a144427b80e717ba1d7c2ae8091178e1f9c5eb86250ef6247c459900d294e2f2425f86ab08d2128c3e754a78b464424a52d2190c851f9e65181b11786024425685110b32550c1a781e515aa44340738bdd136626dc27290af21564fc45d3805f19d651fa073c1b1178e2f0c5b587e717261d84073930397a2233e2a7956481cf06c40cb84ad19462f1c3f394e917ae2e4c0c38091136626dc2cc910d0a22550c46794a502b61694a808b45076e20d45e480e72272058ca3384732605233e1a987e79946157404881b116d605940c181310fce2f5ca538bd10e8a233aa53c1b1194602440b2876d136626dc25685a50b324434aa19467294b4fcc012520b897e52947b194d716891f9e3b681b116d62f1c25687911946065c3f794a70fce1f94a758b4517a21a945e480d30a9e482c84f84692961559609f920a8fcf44342ad859909ee1fbc3c885a50eda4ecc3f287e729d61b0419b9565003a064423b55658f221fbc96590fb202f40cc80b556397ba526c89e8ba6aac31e2c863555f876e20d2aaec625217d310e621908caab704dc2835559801e00840a254eb8f2253aaaabcf290195421e3c887ef2596421a8a8c59b09c2024c81484010e96117c31b91512395555681585190ab23dc2843d0870fcd554e2369286aaa341841b650978f221fbc84b554f8bda3e3aa3dc2df28f555361fb89ba9ff33fe4a6086930f750da60228368a5271d84827509789c64a4c84b4f7785e63ddc0f7554b9112212aaa4c513222a40aaaa3c7170245431e3af90c6920723ac48155458d0a1f0aa80c0912a01550e2ae9104aa23073c0e58348aa03058c9d454e989ca53a4a50835295070ea454154978fde1b3c34684e30e3d50ce10c9366a3d30ba43129506a36b1ccc3a2902914b107f60fe93e0a2271894174870281cb02040b780e4a0e71d2ca88506d81da1b444854d978872248e452904e895b06c45ed81b1095a2dac2a790030f0e2e9a467c34f15aa23445b544ad8362328c5e884ad0362233c49185951b2e2f0c2a98b6b17262f5c3a083910ec2292c33880bf162d365e2568923119e1ffc0d8834f0c922dac5eb931707223bfa491c4e11245233e25681b10b42138c6cb89230b2a2f0c2a98b6b17261d041c890e302b61d848728bdd123e248480287a50ace233c20a841723d22f22491cc3d0286248a6cbc4ad09c606c40b2834f263e16544918ed11b2e2dac56a950f1242401483b8ba69b2f1d045b54923a052365c49185e5292d3b460d88bc29247156c2cb84f7187a100404895010282117429f8f291f791e863d094dc91a3427c83694dc8f4324848028ed0895b06b40d88923149e2f1c5e88595095a2f5c33787a117261d842a7873f0b2a292c0c992008f431cfc5eb911317861574048866f02ca0d3c0c181310f4112b649181b117a2153c39f84f30b2a2f1c0d68a4f0b4241cc5c9815b0ec212b427280910aba234430d8773236a247c1fa88cf082a1172256c76117a2153c5e384ad178541ce2a78595030e06c40d68a4f02ca50cc5e180910aba060c0988b6b20e60e449dbd3b7119950ce2a7873f0b2a06c41fb8503200224d4a194923835a06c45278bc716d60e443a0892317ae3b4449a88e929ba2b541a79542924706c45b58bc71246550e5c99237174d550607393f0aa7b017c10649238e8206c40d68a4f069e2b544918921200a50ce8528ba692471d042ad89b3136e543c3ba8bc30c36139404884631246443420f8131286654f2a9fd10d004942360ad83b7211954f69f88b16aa7717b42f59026aa731d04872553781a654d63578806aa6700f40a355318aae1d848d7552f8fce1f9436783d2a943150c29b863f29413cf626b8f3caa5b0ec45a4552b8b761a6aa94c38f0ce23c0aa93c5c70d3554961c79516aa470e043d348c78b1a231aa90c623172d547e02b8024aa3b033c857551b89ca11728c5c55323154fee0c5815b020221d443f819d066a0db406781e9047a0b028c8c48923214e7601f80a904ee4e7412b53f980fa4fc280ec73f203941fe2db8024879b1db41e6907e880f101c28c4915922a4fec9fc89f2a3cb153c8f25519802a0642a8bc6710f45545602f80f8aa274414062518f897a463aa88d021299d51662c69458aa1f18a43ba4d97880202446cb550d89861c0aa85c53b0b1154262a98623082e13cc8d755079ebe1dd2a82c7531e11540e3248edea9ff0b5c1f247298ea6160c2ba8729080e53faa80c5830aea40a4200872929ff17ac24a54fd8d9e533a403c703100e12928abc52322ad53ee43783249faf144c7eb902aa9f313943915185882a4612a6cc52329b15356311855311d21df4294904e97170eec5c54bb188d25352568cad10c4a2ec2a7bc3871da153d63128b9ea9e7058ca3354f1a9e21b343678b4ea9e32ffc36d8b52a593025496454e5a9ca48bc5c2510b8ede442aa77c2e715d953b613b9438a9d71fbc49654e98f221fbc9ed83d30fcd422e84583e4a9cf1d8452554e5a45e1d1460554e38cda42d2a70cff90c8146d62a791b4a9bf07dc11d54d19ee2534420754dd8c4a1dd2a6dc4c1117553664749156a9af1a94a6754d58982) (ReplayFast.packedGroup 6 0x56c6056825aab5f3044601883517f156b659d8b33246e2d5aa37cc1f28de238aa5bc0910aba117423084e5023a190c30693e69ee752dc16782db15f1227e2ea843500f2227c1fd4247848e3dcc0f855ab8a9e2df27bdc3c925e63dec5c255a385a6387a7bdcf7b0a6e0d340b083c9034a16043e385a707062d74ad6828107560684a3695a31c653dee1e492f3170a3dec5c1834d2b562d727bdc161079206942c387ed0b0215dc7f9927b0b4e156ca0285491ef6266c7de55ad82c206942bb927b170e267c4cd8b3325e603bc5c28b83280a56ae917876116fa56a685295a7926a23a48f2507f839241fc0f255a580721f12ad1cb5d166656860f58ac8ab3f0684564559d815a094aa2dc4fd09ee0532565d45b159618a45b954058ab6050ca02559b8e560c22accc0bd1039565e0b090110346048c0c6906aab2b062c0ad83ad0339564e3c887ef1fdd56462e88601086e1bdc316558f8baa22541fd8899108955be2f0883b113255bc0ec541b84aa506c12c558d8ab24412ac5c66704b14a0617e928081f312c425a842301f15626009820aab0f013c14681f2ab0b016c114809cab07199c12a55818d8a1c6a58ec4d3163955fe2cc87910f7555f609381448eaf13dc27d8756aaf70e9c8f1557987ba039aabbc76121194bc69788354aaeb1db43f655738a8a068aa74c6d129d1415e3e79057094d55c60b081a8a8d30ceca34556f82720ff2a50c43507f551a615a8227040d4ff61838309002a16f410753dd978613345eb46698cd2095a97ad2f506a94ea604993a8950712fc9fe4a7d950629f28f3c3c723cd481e27294a08a9b153490353d382364f729e4c55d27a50d0e0c693c8861f19a4a3440cd86860aa4066830f04b544a62a99128849b072c1265189898e46228d3c7ef234d19563288654a5b713dc96d52b380424aca464c4bd119147c60b391f0a37715348dd5179a2f21faaab6c721090e1c6aab5c46f0cd555a620e845aaacf17cc3ab5475a44e51d43e14407a44a101c0f355658f021e9aab1c26d1bf1554e36d94e8a84f11b4a1351e78fe6479aaa8c6710f4d542e2d1846d09aa542c3ac47438e86001a702c26b1c09548e307877081c3136c07046398c72548aa9bc03f29d9548e31985cca3a713e48e950978d9a425a3adc75b28cd109e3c887ef0fca1b3436385a509ee156c87d8549002e109a37fc6230dfd540634684df092953a607694d789ae52c623684b4a94f1a5c3e1549b8e8a4392a3dc46d2a1612e2981c7870ce2548a905c1f927cd475617082e7156d436e26f871ca12f11b48ea50838b46420a7c1c4090a253b4632488e291a32264478443d80de10f2452c46d09a64682256c23f0549075e23681d688771f043df86890ea90946210890a833318cc22f40e7895a06c465180e70b3609440cc843b16d5128e3a288d08877023c56a8629136626dc03480bf016e048408d8b1720d60e340e9887317a2156c0a0902d0a261ccc1fa84830876105420b920a8877154c3ba88a508750666128855303622dac2518bd10e8a06647c18b9283334c0c0cc48d1a13e18c42afc9210ee906660d88b6b09462f443a2819917ae234456a44a384a2328c0d8819917ae2dac2af834f17261d84251904e8abf328c2ad90ad028606c40738ad503320944214864917ae188c5b580bf162e077c0e982df1bb106660d88ca316d609442a9819917a21d142af90e52a1e3d1c5c9455f83622f447688b6a8333039c0d88b6b136626dc25681991726056c84b8bdd23ea2e9a0ccc0e7194606c44d989b7221a156c25684e304a205941a7931f03062b5409880b70332009420b955317910666314818716d6154c2d080bf162e43341c68bdd0ebe436c4908825032a15842af90c7033246ba981c34f194534fe69f8e01042a391a97ec37f174d482e2598bc8a38308049f3517385a654da467d551128109460d88251119e2dac5c98bd1209b1d142a78f83a1ca3b464908631213d233e1288ca301ce06c41a788cf017e2c5c1c68ad525fa2f42467c1b116d5094665180e7036212b42ad82511da2024498384e12052100487489b322a1094607382511da24ab41a942518362328c07384ad0b36138c3468165263e156c76880910802443422e849508e226cc7de40e783622f1c073825103622dac5c98bd10ec2233a073c0e704a2328c0d88b6b17a21d1484f86311242543c7a3c34f15a925c629e8163209909464b880e70aa609440d88b6b17ae2e4c311876109461dea4b8c25103622dac5c9815b12e23d1c5ee4971836212b41288b9301ce154c2148ca316d6156c2cc87910fde470439990e50947247c43a923f174d09460d88251178d11d6210854884a3094465180e70aa60d3c0d88ad517ba18a4a3f8ba684a312b42cc8ca302ca156c07384290aa64c7c1a781b109ee16943c8876d276626cc56a854912e210542518bd70992535445b8911241651ec5e48b17084610847c189270c9610f421c806907ea443481380250e961d3423a8f390b9a1b5c128866a9f07132456a855b29aa2444a3d8b171366543c399902b02824fc2251c7910ab6166425149718f22156c2cc84290c4618a44b88ad709471fbc7c191c081cf06c40738bc717ba2dac3af93030362039c5ee8b6b09462e4c0ad8f47a0822e9a3f3c6ab22e63d8a251cca303622f0c256851109ee))) (q (ReplayFast.packedGroup 6 0x15749e4818302be4fc2629c55d012234ec868816124ba4b1c0a68cb1002a049c55081a3023a314c2c587452496186ca168cea98a72e745db8a7b16a121ee1bd887a9887310c6298b8d24122eda629c37b1a663a6c767821f05fa314a621cbbb1c9a2d7e1bd8ece905f1574048834d1a760d449e283e7103a20bc97987f30ea640cc6838b5f155630546218ba096bf53945af4d079bfa2a8a5afc58b241a2d7c3b094f4905f341c4178cb1241a2e745db927f181920be5d08bbb105e305a6fecb9d1812302c91b8bb69b730d445758ae115de2b24569858b027e427c1bd8189276d34ee18390250256060a683ca8115562a6c5518aaf0eca4832629cba1171a2e741bd88729887406c5dd4aa1841a487c5504c2d824e064260ed4571f552d7e2a7850721da40043b0893517462d7483b8b8c95631d1c9334aa19f4e08343068460953b1fc43de482f82b647d23adc205012202fc2ae85b90b82003c01083511f1e1d6c0a681828eb702442ae8545251a546c32142058eb642bc067820506a2072c0e789d112e60d344cd89a3105e25940b0925d1356263c53dc37b05fa21ee0f58e2a905f46c44d5475b812208141a881c9039617042dc89730c86238a102c20506a24f12126c9af134e27544ec899f246e25a2102c091221a02fc05d80b527e23ef49e48351049a14442cc94b71eaa081405a855d01224f2405d816306a2310c2cc80bf0a2252dc7aa887b0d1e0d3427b882f0eb62afc225946f183a51b243dc27f0f861e5412d482fa792024405f83510a2252dc7aa855d0176310c1a684f70d1e09ec3ad811d27ce51b49ae8c2c8eb7058c048910d09ee1574091846300be3eaca3785bd24322b241858c52840b02449f88aa1017602d47de80df215e4f9c10290d90f861efc343827b0fe20f9c36e82c2849b02fc341824d0eb61dde1c8838316c51d6e05f8683049a1b565c2837b17791a0e2c9859517f1093604880bf221a02ec05a8fbd27e24f24098834d154220bc1a8875b14f6061c36a824d0a36065441188271052040443a88b311d222b4341877716f62e145bc846923662d8a3bbc091017e443405d80b51f7a4fc49e48131069a2a84417875b14f6061c36a824d0a3e48fc5de8091017e44349f88aa1105e21ec3bb8b4c90f71d6c3a08091221a02ec1a880df215e2b4ca6e8bb88eef2d3c2348481094219bc06790af16a51b565d18b5d1732165436a424d94f6061c04880bf221a02ec05a8fbd27e24f24098834d15421d6c4178a9d0b2609345d18b5d0dab21ec1c89160849b024405f910d27e24f24098834d0eb629ec05d80b51f7a0d445508a9d0b26061c126891f1242040443a8825032a1a0c0ad87612b5a037c9f381e9066a0eb45de839116c51a0e0ad83b70d05093653d8091017e44349f8834d0eb602ec05a8fbd06a22a840c3855d188613dc1268ab08d070674abb9376849b024405f910d27e24f240988163069a1d6c53d80bb016a3ef41a88a9d0d060c1c3b0855d1886037c85793e70eee1694a33824d0806118430d877a849b1d9c12686d48eef1d843fb94611bfa1dec3bb8d3b1da60c641118ac88d07024488693f1069a0c1c53d815b0eb61d842c980bf017602d47de8351154220bc2ae8c43072a0f9c34180df215e4f9c0f482a9066a09fc43b866d288a22ac2408e1108d22dea341c091221a4fc40b183e7032e2a841a68351017602d47de84f7017e157490883db28ce51b43f1876727c2033c08e8b5f08c61c7c34186389563056c3b080910aba1dec3bb861b08c6139408e95af27ce1d04a368c1d15911b5636a82c2953b061c5cc8b7917f21d041c88595032a209c47490e490f702442ae8b9b08d222ec24083f52a363d3a417ca7b0eb6024488693f10aba4f2405d80b51f7a0d441a681310976048c23180cf01be20bc5ab8ba310f62bc2417ca9d159e2afc564815b076e061c2ca8391033a20bc0ca4a9d8c362a745ae81870b2a0e443a08195104e23a43ba4a9dab5a21ee0ad83b710f655da53dc75b012244349f8855d279202ec05a8fbd02c60d44621834d09ee02fc54e90b314f612ec091845d00be3d545408a7914ea2ab453681eb0e82389c6dc821f1a0d29ee04893c90aba29ec27290af08ba017c7aa8a8114f229d45568a6d0e8207ac7244aa189b650ea54ec35124ba037c8578a7b95362aa453c8aad14da22c61c887a08eb71574048910d27e24f2405d80b51f7a058c1a88c43026202fc3ad925d28ee037c09190af097645cc54e8ab514f62a84558859108d20e443378481116222b44168937032a15ac3d35173982a30045fb8b83181e061c2ca8469072219bc2409161a2c206523adc34d06a213dc048855d21662aac3ad946d0412183460e8aee8eb7058c04893e1019e2bbc5d08c1f0eb62d540ad83b7211a21ee43d8837030e0672859c5a701c651b49f34c439efa07942f4846096bf45cc5af90b302b6061cad74b5fa7fe2d7c3b0815b030e310a5afc39116bd4ffe859815b030e0e445bd8b332abe2de28b9d17321661d840c38c4327fe56be5ab83b72b5d310e5a98aed076e310a9ffd3ff157e2b84aaf8ae4a7ff1d849ff8b79169a1d048468f9f29b94ffe33787a116f62ccc16993fe8f431d043d050b397462cd45cd8b5d17322e7c56787410d5e19bc31290b2a2e714ac0ad8b3517362e7c567862522e5) (q (ReplayFast.packedGroup 6 0x19ae360866a9afb38746a882991c9d0c8e17e837d1c560c2481286a30e5635f46d983231c7d385e0f583ab1c2e0d847194e2d83d638b2b09c33b26b91036022840cac2305f47aa8460a2cf464c06550238792479c811858722cd4bbe5898787160a4bbc1be9065a0ca0cb2b07c17f02f21522b06c20926ba1dac7d7560b8352069c2a3858724a158261048c69040e16fc0048464ac0f156c2d38161249e5014a4380ee9c5b0eac7165605910621e419651d3803e008c0c891d2ac071d8496a5601835e288296ac13f25a957fe9698f810f7957f60dc89f4a5ab163c96a5019872e4062955c5990f224aaaafdc5e30e0e1a6a516c299009e28b406a8819109103e607c80fea177122485d50778bce45ba125c0a3053e126c83b824aabf315241a0948aabef1804316933d1459206e301849b01ae1aec444881aaadf239c35d555b8ab6409a99fc21d0c0210d401685d92b1e2254339933e9f7700c47dd41f5809a180410e81f4a56f165c95b405980b205ec04b48f591e223d4ab7881100ed501e01d91be8e73170c35044f581de249217fc7610e720bfc27a437386e6501a2a6d55b0a9957d61a68a42a56f011c95b52698fea49a2af9c72d1f6557c648c858722c557be07493ccabdb447c2a455eb882e131425251218d6a4482af4c78b0f99579e23494108f971cfc3af87caabcb325c3cf8caa87430e841d68ba8a46b16541c992348a0b04dc282555b918622cc8c752658b1e556a6d0c6a51b4145e69329178abc7004c06254db8b26536aaf0c5870345577e2cc8588a8f7166ca3d507ba0f60652927c161249d57761d9894120c23912aedc0bd187a33fcabe47d187661ad43c587d0abb3122496154a58bd25292aebc5f328f952862ea94a0a037180c329829b203523de7bf884d145a16b447b55d58ebe1f3aa5ac20926ba52d2ae9c59708021252ae8cf071ce20a6c72055cf87a203dc3f685830b0e12e42a281aaab9b1d7cae155cb8b1a1cfc83455c98fe65332ae3c0ef055e49eaae2c05f0556081aae1c74522e14ba668b865f25d157062348593090142c631290b080f7131c03d55bf814e0312adec017003a03f2addc6010ca23e72a9ac4fb1f6554ae0b081a2a9b30344a9a51258f0e1d041c382fd0ec248e42b1940120fa24bc2919124a4731d841b5906729b2220a55ac7dd05812a9e3a39476922b245458b8aa715ae0b944f64aa785ba0b7c50c4aa5954e2ad43a38aa4954f1d043a28aa697c33a7475086eb1d3d2f4e2d2923896db16c4a954a09a89e44c2503ca07141228825b4cb6917c22f4c3a38b6c92e3057c4b84a098e7e2822304c6091eb61922915d5bb245a48ac72755bb9ba237cc1318dc0ab7303ac99050f18e7e42948789458ab6f123406452fb8f224beaadaca75035a2902361c6c3234156ce03e809102f646da9adc02b26b63f2c7914fcfa8da0cfc7e755af851e1aeaaa8c59507265542ab0c3c507d122061d98381110247629a7c607269e1b7aaafc78b075e4f5e17e93d71ff539160c4837f280d333e667946d1c890e063c38381280d546e3c3838303120daaa7acfef296f161c48c452591aa22e429284a6a923019410551a98f0e46a43d254778f0e0bf41be94909bcb0de46f251cfa39e1fb2a37c0a91ecd515e4fb9548818302e40608024a88b05b40d2543b87665582a16d5750eda14b41a448df87da237a9ffc2f110ca20049a84f9d9f3a23da9bbd4470a3240ac248855922dd4dd63ee82bb0dc54dc6155860d1f0d49fe2f38410a4cf11ec21883faa48b097434e521f8a720cfc6f3520d91121aea904c60d1bcf3e9c10680630a91378e2288dfc83b34dd40ec4a018222126c5004d79818635ce05381a2863b0c740d881af142d0c769b88a908637004c005809a862f0c6c18b831d063e0c446c9431b9ae635e46fb831b1bc535e618983211bcd35ce6b98d75062a35e218ec3171b1e0c646ce431786460c7418b8ecca3eb004c0058096a3671bbc9be51b18dda4df28b9c34126d145860c08459013d43b61a08fe0a167028c7ea907781ae206442950439096215480dc1f3000a071a7a7d2c325821172769c16d2aea39262c381aa9bfb179c3234de98aba3ef4012808508b936e61e292449b2b0f249794d7b81d61374acb4d0780ae46020b1c16301c6068a67fc0910aba165c2008c3d09c2550c22e8141016e3ef2675c9df037a293a629ca05037a2daa621c215043e38a25a6ca11208628120dbc1b7149d2a865508b4d1af60c4c6f44b4d863a0c446ca4aa19bf2367c18b8ece94f734cc21a8ef090fb17943a8487b88e612e2417c015003603f23adc009002a05349e44205905e024405f82050eb602ec6dc8351278a33ac098887b16f22df42c5834d16ba2e0c3b0855d029a005455084fd02f22e0c9009171170a1ccc3de8c610d1e51ba43dc351278a0d341f3881d16ba29e45c18b7d16c656ac3b09201170a1fd43f88b8119fe2e1a3f3c4bf0fcd20be3ad8351278a33ac09880bf040a02ec6dc834d10f60f9c417881d10f921ee2ae8091017e08141a8834d0eb64f1467580bb029a00545508179026236e469d8c4324ba29ec6298ba11776393443d8b5494f72e645d98a7b1699310e1a68205017e310c43ecbf717322a6c5d9887d17e5310e102875b06a24f146758131012202fc6dc855d069a34ec6214ceb8122) (ReplayFast.packedGroup 6 0x8c0a28512930f058492e47d186e6379c4df8e190fa225a463c824c8fa30d340b0925d1322269c3e887f31b2a0f249298f172c1627149388f7a8fa3269c1d5876102c2169c68c89b913ba521c3c587d11192156c4a089bb138a41840a780bf130e39145934e19869a0dca6f3ce1906e6379c0b085a7002216fc2db801906a20d340f29487041a15740c086471e3d379e00f80190fe6379a80ec3c9221d3c7e47189749bcf0f2481180fd2c15372e7368e5904d6372a6e2ce671ca609ac6e24ce386f248aa5c8d5a720390dce1b989b7172247e468c8de6972326dc1b990e113aa26fc4e681891e3e27149e184bb09c226ec234859319c647e41ba80912782186c0d88b9112d255c44c84ce3939a26dc4ea89bf0b3a17142df86dd13ba1ff43c593c70d56250467188d49e3f06242ce84f30b1e3c7c4ee878b278e06ec4a0895f11aa4c1c23489ba9e3f3c7c2ae91f89e3f06ec4af93b3134e49c44cf4f1d837a2882788c55d17a50dce4ea8f1f1e2216641f791d30ab6409c3998513026226dc1b994851b6e267c78e92970eea269c92dc92110da3cca8e9d1f9136d3c461b989cd06e6474c4ea92ff09ce52141f789b90c463c44aa689c4a3a73c7c2cd89b706e652144df83751b6e4bfc4e68f1d0b4a1e448e981bd0376255c4af8161172226441e8925a9e3b17142df89cd137e277436e87fd0d563c7278fc3730ffe27544ec899f290a1d04a478db71e3d44060ab953091b71e1c2ce846911b54326074952a86e70dcc4dc4f6b9ce23a6c1318f0486e726dc4ea90c9137643840a784e313b21e1c1bb8189017e26147b5892f10fe44044c8839906e54406271814f13b20ddc7b585c5003e02fc12c91009ed716543c383ef07e642943d3873f0cda3dac4e25101925e40349e389dd03621b3c4b483d101d20b0a870cde7136d43562cb8f16a19326fc4db8de713aa154c87089750c5206c44b490d5231e1a9488090c913b94406af88352a1ab275431484bd0aa6105c45b88b911d243544a290bf216e10e49e389a700e20fdc4ee91012b26257c78b89c4a52f13e41f8855b17a543864ea81b112d212f423484170b8a007c2df801906ea06240dd895f011e058494b88b51282463c25093c70d4a033c4ee95f103520f4412d8991041e438294bc8251156164c25e8195117604c41fb81830ab62712900c55b0b32144a870c4bd08d2105c8c790e10941462626f86912ba5453639f95a8a1c30a8c14a829f1c25411e09b90f0a07b1e448e94ed3879e3b4a721c7a5200a4382581c4c70aa6188c20b8b029c5f05b40d44e23857203f270dcc7912d138669df89689c2f0e0c9244de7837a255a667c55b0a2531fe11b95a498e715fc2bc85488adf15bc2b89218979f197c99c4bc18aee31fa5a4cb5907322efa35fcbcf0d5e2d2235ec6bd0b5a1afa596c39b17812c662cc9047204e0fbc2e64b158b32409a589c88910a92c3e3b687fc961b045421b8078961708cca154b0789120312581d189216d26264c489e895ff345457bc10d19cd28de0529297230126260dc8a36930f447439f914c92fb431c74d821b1c8125ee1e083c507920e545ac8b3516764f5c599497999e608646d948d78b4e03a4930925d11ae16040c785390a8e379c2dd861304b20b0a46bc0e924c20af4162818f20790c8e191832906ad21de075902f0b0a069a1b0c1cd039603a41e282bc865707ac7188e1b06c23902191c9792c5a058492e8ab706522be40f589890ec20cac68c90d1215e04c40718c69007a48044c081612022024443b8329004a44341918afe90ef25eca9f8b0e865758b455b816124ba2be40f589890ec225e419485a710ee25f44bd8afb161635ec8c58553161a247c494859d082e21d44c3832b19662c543f983c924b2333a195c97b06520e5457b832b2c122c5446b87f318e5261e4bd8329065a0e5457b927b2c122c5418387f31c6121de4c381eb07562c0c17e887696072bf42a9943b160e1fcc1e48f7b2c1521de196887720c2546a4c4cb130756062497749878c522c624bcc16124ba2adc1948af903d62c0c00c8023130e25f49e28979290a262410383070c4a0bf47174b03956e058492e962d15f207ac808825306522c0c59690d1204a385c7188e1b1c820d841c88afa9c2f058492e8af92022094c1f38b111c2e38b2596c6491572386472583e71c860a147114b03956e058492e962d15f207ac3ce90110652072cb0496131f4e0824634820727fa0e541e483e72b2e16c48d581a300122cb40f181850b0a032c70892ef097213845838b032c522bf2b16c16124ba2c9c6ca962d165158be2cd9082ac5b2bdc5888b0127af06243c5837b27ad58ae86f9158ac53154c8278623123e431c459900d0f16450458652a9928a22e48c74b2d8eca1d845964ff98f223fe28a0c41709861aac9549140ac4f04d42c795c2ab9b04fc2c795ccac4b161424a5623879e05b40d28587079955c61e894cb81d255c28b5c7810ebe12fc234915f0d56532c8b556218d564f448a048db91b64922b0fc92f24914f469e894cba9962502b0ec54f0e7e539ab0dc741149558663b287cea06b00f481a8146ac2f4ad4912527989fa49e28ffc74523fd58561df9378923b055c48e4f3790ea3cda57bc3b9075e2bda7d0c7931f42490aa50c0a51e4147fe84f837b027e47fa71fc02d2941))))) (q (q (q (ReplayFast.packedGroup 6 0x129c632822f0c1a134464886ef191117f6610821f00560f7c41f8811260e30ac41c8f7f023a18bc64385fd1c02324438792769923321c610802b043e0f7c41c8f7f1916129c6328c91045e1c645764e018dd249dc64584a70dde31946488c89045e4e322fec35d04ba17f2317c21f00560f7c41f8811260e30ac42088e110723dfc2eb93531916388c632804d0c02225403a82d90c5917fe08980748bfb11e424489b91905177e387822f0c9113462f187150c89129e147943282ab045c10f802b0bae1bf421b93070c5a18bc267807500f213442fd85ff0bfa155c234815511a622dc25343df86ba097479185df0bae323c1ef8c8699d713dc8c84afb886a38021f1cc21187214f4298818302ea33aa1efc4fb09ee47e21aecc7706ba321c1108c7d04d613dc55b880907c62c5a1aecc7d04d6324427d84f706ba31941098ab7047220246108b1700560f7c6408afb19160a3ca19884510763c8c7d885cf0eaa323a57dc70d1edd0d7663e826b045e2adc10f8c2126d20cec19c8c8118f60c441ae8afa89f313ec27c85e3239146462148435086e320c8c88c84a60f012c0848074a5ff13dc020927f217610a4642811700f14bbe01e945aa53b0a3446d5297809e0a840f75267806a13e427e80a52a3d14ce2988532a4cb180c9a8921faa961aea908cf712bae409a905c3d329920f628fcc5e50ea9474e301935aa3a3474416a82ed16a5474650182d7144945168a28a4f0372285a8a2c1bb19d50ff621a83fc9c47029408e84ab00be388a47dc5d10bf623ec8a2862ca39f151c90f50b3853e42ca500c29514013806016958e913f00b444f49b9806638022c8c5911371053e2ca814e8cd71e6433550238fe6408a8e1c3c92c15020e041920a8a0b154428251798bb2499a1ffc5e107fd36de1318db6a2d70adcb0951618cb257ea8afc11d2bb1455608d9480a283154493246c388e61b0a7ddc23922c117762ee8fbaa23300e4ac2487d845e4e4a0fec72710f905be0b781fc995332a400c4b0b80722c2a334c27d25a502ce0598668a1ff474400c50e1a762006285bc2d505962c5a7c3c2ab1f0e16ec99c5099875a4fea3bec5530ef941c69d793f0a0df1674a4f5047897e4262203c597080d162e2c8941088fb162c23e503d8a9e526a7fec59b2a013e36049929c9f0701fc83741fd810e07f25c5c3a917150ffe01983fe80c7484410780631f193c7e30682312c2a4da278bc161263e207278ac0352349388601a80a92749386611a942a9c0317848e181c28a5b0014001938f1e450ae615c852c9bcf176c7914db7850e028c6244db5861a3d426d2c1b9145135b651281b914c135062cb8f82999b33346a08dd7043638026a0c21704263aa2666ce471c4208846da49cd81d256724e2c83d137f176c99a49bba7d61c6a4dcc4c12bcd262e0b68356811b15740468182930b27c40dc8a3c929708441ab48db842604341778865107a200479185a92b0d229e1598da4905703a416247d399464e5454847d18b6a43fa354c6db2b9d1a9e1e886db01ee45e4ae787d3239d1a6636d816107a203dcae781ab0a8644622e2c4e50c8d15b6073831c803300644d74499916e250c8a0446ba91e051428c43f987de00440118145291e145a1f5c6b5074e1f3a1b9c627216d053e1c59564803300644ea41338b4a3862035c78b22a900660a78373137e16744e681890ada00644ec87870b2a0e0c3e889dd10561aa435386af13220f1c2e289c509e6153c39f90f1214a04cc09e892f127224d446c88a7119623a423584990a0601ac87289a680d7153c4a583eb09f20fc45e9834f0aba25d46db89b9216e1dcc1fc806b297117164ec89cd0b8a16dc94b90d51e2e269c4dd86990aee236c337910f199a0eb44b4482b803227641c185950f0e15b40c4814f139a26fc2ce882b138a43544dd84bf293e587a415c01913b21e1c2a79003133d1f464ec859d22be45ac4a089bb200a43543d2873f138900662b6814f139a0dcc4df83ef003227743e8878b22aa27144a1855b0b3223a4813899f0e663114a6e89a7069e25d200cc9cd137e171400f85bf00321fc46ca940912d21b844c881030d5e034c6b647d1829e27344df89dd0f1645544a086311e2915b60a789cd06e626fc4af87d10ada27743c5875f22aa250c4158de7138a589c4cf482b91d2155c6db877a8fa326fc1b9814f0fa2257c0c489d90f0e0e0c82389c50b2e4ee44ec83ef07e617142db882b092a02fc34d482b8b2a273427094851b6e02fc090848d130a554433889391a8220ac0ba81948fa3257c0c485c5139a16dc4dd8469097e164c3e889dd0ada276434c83830cde32ec46d47d18b3a1e2cb10456d9b2a4eea0a7c373137e16743e8895f031206b40dc896912ae053c4dd84690b26262c6ca89dd0f161d7c81e8f1f138a13cc2b690011e2b427c4cf498b8b2611a40c4895f0b3a27643c3898b138a13cca1a9070931727644af81ad12d23c544ee914b133d053e0c483ef07e6053c27180bf13b2262c3c3859523a6165c8708f15092a2774336911d1ffa1e9a8e9c9d90b2a257c4e29071026e4eda78ac3ef0b9216dc78a50e187de17242db903d13ba3c563f9925324b23c5281ec3af0766269caf789909e3f31e46f3853913724974464899093170e0c1bf898a9c33365481e4de78ab231e62cc83ef0022) (ReplayFast.packedGroup 6 0x2f643a0838319a50e1e3c8815107360e0c032858716d21d4c1c391c9863a2f640738a90870f0e1c887510780ca2daa83dc16102c6441a1cdc065174e0e6c5dc815116c641ec0d68e73151146de0dc8a10a0f72eec52683910b2a161c80e8a89030e41ec5db9191827e45e69db909ea0f7161c80e8a89030e26bc4d5855b069a2e340ad81af14221e9459d83b720f6067441988792aee401a83dc583019e034ca148bb48f4b1fcc3cc8575078e1b3c1c59212873701945d38b6302a216543bf839107362eec3a087a5126a23a4a6e900786a22b4a1cdc3910b2a161c3bf8bbb0e821e9449a88e91f9e2934798839b17193f3e0d68a4c9f633e7cabb4e0185fa401a2b1c37d0aae055c17e8761075641f42b1906699d723b48214c8982e24bc263ec23b06ad2d3648c8a32954b161c2ba81a524f614e494f438baa7631f20a8c58702a20e2c80e8aa4871705443c8806507162d345ed4c7d8e36179e2f385e5204d31ee76d8ed90dde3a2a345c68b0e3505460a88c7b0f2206b4556415182a2161c48c835482a30e2c63d87910b0e1dfc1e48bbd182a0dec0c48c7d24c224640d28b57174605441d582fd0ec2419a63ec7911b4931ee3c88a64969b1e443bf834d177a2ab460a8ba306f6497a552c0650f222f6a201c5b10afe15d494f9027002a049420191b68fc3003404d438b8f222e12032c79100ca2e142c38c7d154a0e2c3eb910e871701941c58b4d0fc22a945998b6316ba0f441cb8ee68fc331f45a6806507161f842c3910f02c231ec64482810f32161c3eb8f07034656c473882891d3531f65a68f9898f70e641cf8b5a969b161c48c8aa580ca1f860d88a7880c7185403147df959e0bf456943878fae3c22032cc7d00ca2a943cb858712320c241c387990efe1f7c7cc910f0fc20f445aa8bbb174239348288ecb18f658123efc5950efe1d04a00893511d21dd430d81bb037a1d042c38919070e0f743ef8a4d224a291a3efc7970b0e246418487910afe443c3eb87df07a23c2476783530ea646aca068b4d011e08ec2ad8062954b019463e83870f220f743cb877f0aea16540d88c8f0e82500449c89351276232c43788e91126427c3ba83e50fa62a245528aa319220d3c0988a6d04420c9a647c1b1155531066208e3898ef41ac0c14aa5870e1e5c1848c77150101962c38c8f123201941ee87d280cb06c464780650b0e0e6e48c8a8880cb161c647891918fa0e1c3c887970aea0e6c0328fb519221d4c5528d9d027e2a8a648c55b1fad01961cd8587191e246463e838707c201943a08aaa80cb3a641ca81650eda0d24a8887910f2e15fc2ba8753291e156c7eb940502822f4c0328c910049334e2ca818920f64292648ce8306c602a47274c8f872a31f41c387970b0e0c240d88c8f20323e648878a80991f323c0d88a88991f0e541ee8587034a05841aa4c8b84923902644c7e10faa3b9a63ec1b118fa1e445564c879c3a0a8c74b4c858bde4a3a641c27f24562c9a640c34f1f9d31f663e8791177931f63cb858712320c243c8838518fa0bf45d14c7d8b0e24643c88ba30f321e443bf839720a23b0444187e107a221e4765832d16ae31ee151829b1aae56c472e4c77872e0bf476087d71d9d319643f888a989708747494c41844636ca61cce331d1a084c10d82191bd63b7c63f8d24985713f4a9a4c21855e567260dc2ab2b39177e14785de96ef0aac7b04b73852a0bca5b3c32906b12d866208ce10a02334a57ec79f19b92b1610d83e291a3004c37248bf8cb217ac3d9869a913b12ac3889374856b0cec15a8c688eaf184c15b820e8c5f08a49bc45df8c0607c2278c28924811346144935686ef23443164155894e0a3c10c8f9a828f13ec27e8fb318f631f40aa8c4b09ee13c427d84fd1f6631ec0a38c2102aa312c630803f18fa31dc2bf84f70ae217f46438411044a33ac5b084d10bbe0ddc5bb92170f8517f611a87c48bbf308463b815518963184644826f0afe15c464386f919d610445b38b7315fa49a40ee875716ee1e7c647441189ee14ec298846108c612248c3414798fa05546258c610822322463e8155189615fc27b857104662c2c0a38f7d191e1f0c61c8c830f3e13e62808b7e882305546258233082113c618a9217191d1346643806902aa312c29d85311efa320c2308435158910460aa8c4b06260c5461c95d7191d051e01c84f709fa051a1f1c6012b0d0f7e01d954e86bb175c10b86010c5905560aa84f709fa00d463e81931872051e0be814682ab31dc610802b06ba097410f83df1072210441d8f7f11c2218c2688c85022e055464586f5094e0bcc63282810526320443e8c870bae10dc9a9415598421344642802b043e0f7c42088e1107e22fc4088c1b09e20f8c0aa8c8687c730842688c85022e00ac10f83df107e204427b860707c613e40e5800f18ca013403a8429086249fc64143e39842134464281170056087c1ef883b10c620fc408889d06ba097427b84fd0a7614c464491790df6320c17c85e700824bfc1ee841127be05c405f814707c51346610802b043e0f7c41d8863107e204441c8f7f0bfa10a46758c8709a218bc615804b021201cc64885df18c932460b8835d04ba0a340f782ef06523e62317cc210bfa33ac64384d10e1e10a4255811d09d9134661085fd19d6321c214802b043e0f7c41c8f7f1916)) (q (ReplayFast.packedGroup 6 0x4ce2229d00313ed100e2a58fd707634c54229855114c505a65298a610f4228f2095c0d302921e5c7da813102561db400c83870762019419783c7064a05442c381690a721564285850d0692192410190390bee0744772838702a20e6c1c18595064e21bc49a924682d305441cd838300ca034c19783c70f2e3ed42ba81490f221e641d880190eda05a42d284030e6604c46694609955206b45304169829217343a88203253e04941a4412b8eda00641c383b100ca0cbc1e380d30f2e1e643c88575254604ac30485cd2042080c1a482bf069614e40b49313062e4a7c0a446098cda29240a8839b070606242ca8609026206541c380d302a20e6c1c185950b0e1dfc416893b1dca1ea2304c065069619b42ba8608825719b4524801907620cbc03287970aea3ed41a5812b20421826a23838701a605441cd83830b2a161c3bf8b4d0e821ea449c88cb14b904ae032832f1e9204ac1a587971f6a1e44951866d0eda292400c83b1064a034c0a8839b070616543cc877f0afe15d42d287a71272232c52e92a1288e146429a85cd0c12503a52ec38700ca0c94069839b02a2161c5a68741213e27dc52dc1ad25e12926197858700ca0f1c0d38019076249ec07781a50a7252dc0698575220a4bd2522c5830aea4c9251dcd251a1a0d8c68f49f78b2a296c52e9079126a23a4a6e88091475158e3cb87992042484a1d8c99b01a6256c0a8839b00ca034caac832f078e07342dc81cf0f2e1e4409a87511b0a1d044e8432f81a6158c0a4838700ca0e6c0a889f7065e06b41d88a45246e29721d8c13f076243c452443b1827e1d1c3bf9098865f06b41e18791148229641d88753065d27de069858713ee31f448c8a3498fb0e1c4fb856302a20e6c1c1858718fa24645514c7d8efe231e2a888c693ef034c97a856381a627dc2b18a350ac60e1c19280d300ca05441cd859518fa2984531874120f224d447494dd069628f263ec563070e034c0a8839b148e48dc531456382a20e6c03283870ac606b44fb8325154b0d2c978456393ee0e1c1cd81510efe06b45408a750ac62aaa4fbc0650792034c3cb8791296e161c2ba81a524f62a9429c816b23561d44a0685e51fae083c0a289f718f90e1e9ba80d30b0e0e1a9bac0d3146328c453c536b875629d2978caab155229b48cec7411b4f189499c4d8f835a2aa2191c32316110c960328e7306491a2e0e581cd057d0c968ce80d325ea4674069839b02a21e5c3c8832525e24d5c0d68a8126ae04d4184838305fa363c5378aab220e1d04ac58ecd0ea250342f5922a864b034c8ce85750f22369c9788065233a1fcc069839b02a24d5c0d68a81026a0e0c0c487990efe0bf40ab8aab12ca1d043b0832520ce21b41ca83ab124229d49b586cf0c361a2a9abca35146648dc5234da7804600441f7846a9b2700cc7c247a585fa1e926c2cda71b0a0d8c6c9519d80ca29a61e1941c90e341944384a3994d206b451c515d80124572832c1ad035e277a772c741169928c60d68a4290e328d40dc89e68d171a2c9094833827e48ea3d2c3ab03d64192069c57500ca1e944cf8587203a29e44cd8a310fe605441cd83830f321e445c180d3078e572436791eb16ba484c29b83ad07161d4c9178ee481a71e940328b830b0e407453c8a310736160c599834d16ba06bc50280d32b2a20cc43c95772b3d034e06780d328522dea3d2c0650aea161c80e839b02a21e5c3c887a5026204fc648834d23391e965188065073605444388587203a2aac3d2925f869a2a023d2c7410b0e40744b289690efe49c455191fd0ab621ac43f905107561e9453a4871946201942c3901d02a20e6c1c187910b061dfc438832924be0eb40d79051110a20dcaca80cf26ae156c12689d1144e50a43d28c0101a62d529abc39b02a221c43cb832906121dfc1c1925f00ca161c80e87910ea646743a3935690e301941a68065146205441cd838317421d049ba887127262e7419385750f22161c80e824d0f2e32449ca938e90e30e0c0c4859510e14e56108855b134615fc2d281d10f4a51b40be88e2a6eb2e844d187910b0e4074126939326ea2e729c9c383031216548bc53758f2e1e442bf85750b4a156c64885e7207205e490c5339a806429284cc38303120bf41d6836b29f6220a518c1510736019484c93390aea161c80e87970f221dfc1a6830926ea32440988383031216549c98e4d17422aac1d6836b146222129c9c5950e8241e449a886f11d253749c991fd15014e4e91b938f86a22b3a9bac753233a1d1c09f90f126af0e0c7268ecca33b30248ce8aa2a673161c80e834d24814a3e4128194a13301942c3901d14f242640d78a04a13301942c3901d14f20e6c84c83ad26ad426603293390b0e407453c87d5251e05441cd8383031216543bf909926af0d345ae509997062e043b0935716024c0c497887f07024264599535797062e041028b710c460684a815339a51e05441cd80650b0e40741c1834d14f22d741d68ee6a5ff04c40ca528f82a20e6c03287d7078e2e042c3901d07061e6453c81af140a4a3c5c1820516e2188c0d086491dfd4a3e580825525ce39c2920cc0f173e48dc5544c419882340289fc66f17ad0e1e48c92f080cb0e1c0328587227e0ca41aa513f8fa624645c95107801644fa1c3c3870aea1e443cb8c910262441c0a8839b00ca) (q (ReplayFast.packedGroup 6 0x1b1c3aa85990ab61f041ed81610c1d20c63fa87bd0bca054c1a885f323c243dc32392290c1616642ad87c118e605e487595488bcb054c1a885f30fea138c8c9868d237e166c3238dfd0bca4a2a2f9c5f30d1a13943fa900b1a9a160cae945f382a6081486943238cfe25da0a9c323106248843fa868f0f7a17cc0e480bb016a2f040a983e9272650ac4048e191b624f7c38d86c51d12448c1ed43238fea0c8c01f93fba87a48943de53df823a318439153c384360f8e14683e2a77f19fc6a143e39e4e0f8a191c7f502a60c8c9e193bf1a854f5e0048013019549b6026860124d94f1668a82651a15350e55b93d71a863adc10b82231c524f1468e4d438442087c1098d43278a392a9ebce091bc2089410d8cfb1b764f16090805b07d21d5c39053c38fea054c19188091b6206848c9903715424f0640d830aa77f1fd4418867ea77b361c12f8d80a537422411d460f8f624a6c38d86110c1e31ca6c6ce9b03263632736ce6d052a353a744c3f31d110c8e9dc8322a77723dc430522d9032219a915c5a91dbb16ac35d4dcd9b8a09846eb4dc99cce097c748432390621fd433f8322994f18349b4953d024519fe6e6867f298a3a6a33fcedd04c23782191c1531b921a34653867f0e0e0c8c25887f523c2202431a8db114721732258c3f107e612c400c4dc9994e20c40a987f50f7a2dbc1918809034216646d887c10612160c550850f092a40da653c83102a61c549dc93bb16de0c8e1918ca696df48ac5b7922d04c209bc6e4522d9bb609a46de4b6fa45648b41388b6ea7771fd438a84dd0032138c8f088090c6a16643e08a3921b14ee611a81e09063054c97a859910621fd49dbc0a91fba562c3e053b1a8c22a0454483af155d4ebe1bd838d1621062e054818aa74b02a412c483182a620c41ab53a3835a2a8a418c7f507d21a3c3de81cd101216643a692690b061e549ca82af05623a24418871aa72b09dc9da53938fea054c87f92ab25e94e3e0e686c50dc94bc6a1f95830f8146fe38f86070e4536c62cc87930e961efa6d7cdaf1b6209846d94e139c26385412f8e1c9c2709ac1328e128497013c329824a9d130fc498a80189caf441c00d800b0b324a7c5ad8559237d36fe81b93769a9b1fd480591930d1a1e4c8f087550f79338e6ba81d315dd1b1636880190d8928e600e93a2877b4bc41de8a7507662aba418c63521b1206e00d800d0195062e01a80ca82a7054c3fa834b272a1a3c9d287bc82a74e3c3fa834b26ea0cec19b818b077e0f041ca907504ba4e649ca8153245636fc40d8ce306222cec6a68ad2903728e459992e71a9a0b1c1388e5682a709749cc883110362afc0a98ad306f208fc6be8e59851a385240dc6e9020a074c9de8d4d16760de46f78dc11b66351c0518243261a013c5958707103637d26a6c2c71a8a36f414c8db0906309749cc8a3916664b9c5b182c71d12384c6a68e4f042e0a8c58d87071cb1062e9ba939304ba4ebc61083c1066e1fd49db93b082a72b4c5798a3d14da2afc1bc818b0f16054c11f836d106206729dbc68d04ba40dc5508a30a76328c41c6922aa75f1fd49ca53938fea4e3c9c9868f0f7a0d2c9d2c0bb28554e4e9c99374a72b0d2caff538fa6ea0efc9c793938782329a9c7c7f50d1e2b0c5e087bd04fe4ed4941830f0f2a4df627b95dea6eb1fd41f443058b961da41828024a68b2a8c992c1ad14b10c161828730a62b13742594fcf9f9e2a22010c1ad155d003e007802102994c4e0dc8a2aa2f304fc2c79178a5e30ef454452a181de119293ec55b2241484e97f8182a3eb136c85551f3823a56da6bcc0351e2a35e28d4c189119d4636129959d229302c40d148cf8f1608fc1d988cf23b144862cc8fd12c2e2c525adc5990a312cc6b0b9026965f2d6c59883af165d2d6e1d983b916b53f16006812d1f8943c690c8646a133006c00680c2a0bf17cc7ca4f498072077a772c309060e170c00d825888ef441cabe84769b8f57c415c81a89b0b015c07f80fd031e443c8fa4d258f2e1c9c3f64c7d8c2a4de2613c01b1b8d2d962cd94a6954b2a945364b4d831246a2552c1af13e12976068912094b729240b083c9035240740c681850aee2b3c5698aef159225d44b9859502c21d04938947715d60eaca0280ef157d2926536879d032e27de5778ac9159e2bc4a218a6c8fbf19bcb0d47a992f6443a285c2e305b62b020dfc38506ea2d920dbc7df159106ce0db850b037e06cc54841bf836e06fc28547a78376298a353cf291fd502be05781aa8c2f1664a5945f7859e0f922a8c16d07964632285c1b7268a06d44f344538566015c255811f070d100e375937c87371bac8a44387815a03f2197c0730c2e4d9a192c5d704463c8a0b4c5b1184d05462d285a30dc504ae00c86e120be1b72069c26302120a1c6db91f305e501962c3815107360194192832f070e04ac353845301a606b4552840281a705441cd80d3064a0cbc1c3812b0b0e1a9c22986db00ca0e0c9ab834b02d222942854453865e04ac2c386a701a628ca095c38701a60e6c0a88a4902564d5c51984038b2a155c0d6927d150104ae524838700ca0c94069839b02a21e5c3c885870efe15d41a5812b080615445a6874114b6114a2a8c5750f221e5c0698065069604ac5248387064a0e6c0a885871fae15645a6850b8e82296c5288a610c46) (ReplayFast.packedGroup 6 0x39405e89249c033dfc44a47c58f16167c3e2449f8b3a1d8431184c3209e105c48f91011166127a617d06f125d29660a98bd1037629625d8c41721ed296e7cf918a919f4afc13f4857814a048a1b0c673164d054e5db815306c2215c46791671819233e0b0901d0fe60d340c6903b0ece0c2c3f99023069a0f245ce8b511c022df242bc36110ae0f6c617485790ae2eda42dc4dd2841215e0a9834d1546302c5ce919318110d866038bb702a6459c42b83611b2a303242bc153069a233c0a94361976e054c8b38360906b188c2a990c686c32edc6178c071546303483f8e4314b60d845f9815316a24bcc1ca87f120ea30245ce815b106a2ff481f827316422024575960d16fa07ac1bd82050c924c5c71c427386fe19cc11f82cd04e6215c42d887f115e466c5d850b985a63ada81fc15306c22fcc81f820523e941fe5db8c0702a60d341b08bf3181641fc5ce83830f0e4924497887f20a22df2721ce4328123032721cc2f1816054c1b08e4301da296c5f98bb70706301c3c38c0d078e1b6c161823d249224bc43f836d069a41fe55183ad173940fe2648be69c872ff46058bf3176e390c2c98383180e11a43379249127222bc2404e43897e301a6d6c0092bc52a1e4a0894511aa22e4a4e45258b3e11a435a9327128214944a24a5b830e062454343b18ae6160c3df438180ca43020a9c381176e302c1d88c0702a640fa1d8c36117e6302452c814916fa0dec09a83b1181a42e49a2926b2b72296c5fe88b9128a01aa1d8c7f11b3d0e0652c8bb718120e041d887f320fe30321d8c383181229641b08bf30762301c924892f126a22cc47481b914424c945518a5b173a54e4aae81a115d50e063ce8c090702296252dd5ef2b724c845a88bfd019e2a0a2f2c59507221d04721436186c22eda1c0c14916fa1d4ca7281351b590d862f28c0d22ce29640c485e5181a0e046038c09268a1d7c52d87f5181649ac1b08881017e2c8252dc78b2ac22d448ec83b3128241847228a5aa0ff452c5be436196a225ec1b045e58702301c2f28c0b07061fcc604875329ca3c222f2c5e51b2a30ba52dcb21017e49aa467cc09173a2df46228c0d1816539499c86251012296a443c0f703510e0683f8b2106fe233c604834d173a459c606918515460eb48df8b51047e0e04605859b0fe2221a1c0c1890b2a0e028dfd4091816464e91b8b7ca30b30241a68b9d06fe0f246ca927b16fa1d4ca72830705fa3b328b3c34d173a43ae6228b7c985f580455148cf964229644678b9d274630bc606837f1b2a43aa617ca59185e3022467cb2106fe233c606907521d5233e6048a5903122c841bf93450ebe233c5a895ef24d5448eaee9158a1ef0b64a6c507fa0fe20241a68aeb173a2df46048625188a30346a18c0b29ca4ce2875cc0914b205243a994e516fa04d46ce4c2f985e18944048aeaa173296460691f7173941fe05f903f944206e452c4c65872e0dc417e83e518ca0daa7ebd27b01de06a22b4c23f1c9d128617e90511e6a0d9c19685690f1e14ac7ce84a09b8b1d944674d8d8016096a443d2f11ce10d8627194e900320d8440e80e90c150e0698188870701350e2cd869728bd2ec61d58e449543138c861450b8592142a4cbc4b90031265626f94c6932702dc85c498d9762461445d43738986248c1b94555878220721b9c55500e20dca485d2b5242250acaaa47c580d611a49e847b986160c5a128c6c904a110ee01f87c48657073c0e48316802f03ac26e860b002d0c8e0b681a2802f15bc36886cd064603ac74484dd0876005c2a2816d262a16140d383d507b60514195401789ba03ac744843b0ade1b443668323034616140a2902f262a14d40d185770352172c00b81230f720f541ed8fd710111ee60e681c9264208e43dc87fb0e1248845b789808f7307340e4832b2442459a195c5cb039216e40e78751062e266a00bc017013a048a191c0eb1d1213742d381610ade068c0d486d10b0a1b9481793150f7210ec19183db2b720d44091817d12f607240e585cb0b72073c1f38751062e264c4ca832b12d90c8e2dc84dd0b0a4c543dc8535250e1b4437285870b021b341ea834f20fe43c4485817d039e0c8c91087fb154236344cb898d059e25b2191c0cb06461fec3848ca796de40fa191c5cb039e1c8c80592a3062e0c8a485c4dd02451ee6044931f25a242a2305c035024517ce7449089024511b6943846d27ad15be07584dd096a242c2c29572887703ac01291f127964a1a1edc60b0fea054c1ed8d430e2a10ec7ee834d06a2329c2f986890c8e1a3c96985e50cfe2adc60f856f1c222c02305c15307b6350c1a885f30d12191c2de868f0bca0d349e0456f8d121a3c3dc87b11b8a48a221dcd4302a60d442f983db0d12191c30585bd21ee17943fa808902fa05ec0c0856f18e6552421d4e199ae20c846ef4dcd956e3f746264dc98ab605f4a2b4dc58ab6353627b91052aad20c66e2883104ca37226a1c3db1fba1fd40a9834d07b61a3c1a892d3277d20c66e68dee8e4f1c9c3b843db8fea1ef40a983db0b324a0c1f4834d10621c6c1a8949312ee350c91082b1272925de12e93a516dd0f6e0a987f50f7a0d44a4987f510621c6c0a983e90e4613743e08795069a00641ed945f0dce0ac41a88b6f2442350a307c1812b650f6e3fa871b0f7a16c42de85c10d96)))) (q (q (ReplayFast.packedGroup 6 0x58424b8c54112e14b7e14693fe91af57bc46b4b498d662d22955c1cb2c1128b60518a2c9f433e843de5233853e4dea8efc1cd2b8d453e2d1947a873717ec1cd4d579c56355c1518ecaa24b0e5c8924db5852a36d289bcfbd08c543167949512a12b150c3b4914e9e57126c1519264995f0e5c1cf89fa8abf186c2af45278a4e2c12647c6f91dfd31963b3952e98130f442b142a5819e0a9259ec0e9232e4b7a442c5e70c811f36a028fd6837f06f40df47a782ca0f2c7eb41ed8d6a07b2290c68d09be41ccae941bf8f4e06fc2908c091776289c1ba9095110a323c5dd8b55073227444ea8f17069e0f3c5778c170f1617dc7fb87cc910b323c3d38521181227444ea81bf07ba3c5c1ea8d590f4e14846048ba117762d541cc83750312156c0df83dd182a16543c38b8320aa39348289025195e22145dd8c150f0e27444ea8b3d17ee35ec795923318012cf65dd8c150f0e2d545c18c65017e2cf284acbbb06ea289c2908c090f4e06fc64781890ab627444ea81612bde430c55090c92ae22e842728bf7263e15dc60b95490b2604c40ca8b83218a208a23ac5a30ede11d2839c471187a100426f81411bd136d6234913698ef05848088c768b6f16dc2e491de9ab31fbc95541bf981e36d45aa82d70f4e27444ea852102b206f45138c8f1e2e0e546ac8c17177606fcb154d59981e36d45aa82d70f4e27444ea852102b206f45138c8f02c2404478b8395263e156c1ee83cf17760dd41f2888b10ea21fc6ac90551c9a42526accba117760e542ad89d113aa3dbc82a8e4d028240941b3832d004a0a6c14c80e31ab136d63d38c8f037a289caf7957119032eec5d08c17188a2e0a4cbc3f107e6265a257c4f70ab62f4c9d9876d02ca16948cd83cf0c2254440328fef0ffe16646408db50dc212bc2118f3f124a343c0a1902a990305946408348a0ab058479746178f22166430b90732055158e2b19054a68b276c1ea89dd1e2d4aa695493cca64b3114564531581d652b25a6c59516994c0e530928f182544de25e91369a83050c6a052f98d5e5432862c87f21894b260dd92bf988a290a496c92d17790bb617694eea55305040a180eea51f2e7c5c091f717714a2e35a92a9264d4a1e023845ea4d72ed48c78baea4932e7c5a981eb15d948ee2598018927f3f4449f5229977e2d6411f8b28a32f072c0e682bc8d37197434d4b058b3a465a290cc8f037a289c5c1852117760e743c58189027e06fc2c78c45174257bc5aa8b05181e1f349478940960b14845dd839d037e2c123e6d3270f9a3004352856e8a43148460b52218aba4b22908c3a7075229d28fac3a707462cd28efc6c507e6477c00c502f8b0206aa805c2e705aa2afa476cba515e607ac5ac46b3874e0e7459d46b18d621acc4764cc187ca3fdc1f54c83940a282c6228a10966f06f45014b0585ae58aa558c1bb14c12a9e1ba838516c5274e2a486152921273e0de8a2a925b31145c248bd8796511239dc81901a9158666085068a43323c0de8a270f4e55c45c18385027e2a9c3ce80650b1e0f744e989cf16aa2eec45e8c0f0fde564c496900b174215846008bf705920b3c2348521164a2bbc39d868f15062fac20b84bd08fa22847c9854c950718fca7c48bd8f4e55c45aa8bbb07322e0c1c2816100ca0b5c2b083cf22c606a48a480cf01d6300455880bf17ee2a0c45e8893069e17dc5774ab197764be4592456197760e641c2813f17420f94445888d10fe20942b04aa7954e06f45134aa780ca0f748178aa7079a323c3b687a702ca43fc27f875300ca0f3c7f7916324f654448a48709037e207401f92d10176320c5b78ab116092a9e64787a72ae22cdc2c78bbb17422e0c60a8189154d40be1ee87ff09fe1d4c0df8f090e8f2e0c3a38c14971f1b3442f4b3d85922c9259bcb37171e0e7c59e4c9581d632548174b3787320e5c59b51f187a21aa493d801925411aa61e886a901ee46fe2a381a8a3371db41e78e168f331fa43cc95b09c2f1fac70b87eca3273ebc3439058a06335448188e4e990f321c6a84e498fd61fa42a38e4882d705ac9f051498dca229c8a45185887609fa8b3d49304fd44065bd8b710a9a2de287bc59d232e294a79ec5bd1e79408636d801920413cde17682e913e121ae2c081a28a430bf4799923b10d6148c2908f36a1d756845ae5095a04a3a2a823c3dd228940fe5dc8baf09862ed279ec5c30dc13c7634b9094950f03aca6b478f81d63cf23c6c0eb03511d0e8dc80f5004912b623c92c082b30564603424588d212fc2c986ad0b3e06248ac878b150d07b606895ea82b330247cf84ad1e3904ee2b0832d06ce1e343c7815902ba455c09d81ed048a1d0a256cf9f095a40fc5a88a59173a0b5c0d88aa3073e1d845db837507ca222c446888f10fe2094474904f17ce4344098856116f940ee0f590a12ab915861ba8189073e41442b08194895b3e7c78e903b207e3e7c52c816515462d4416b8bb706ea0e642568bf3069e2bac1f28625111640348ac8c0d079e57c40d486a5019e03ac8238bfca0ff0f3c0d444ad976e0e6416b816507ca222c42e900d22b230341e795f1017e06a43528b21019e12b2837c0e300cd40fe7cf8a5920763c7481f8b9d154655c460690eb176d40feaf78aa2a07706c47cf4e178f221ffa617c4bf1c2e1abc6174f9f82a62f42721c16d01d2) (q (ReplayFast.packedGroup 6 0x30620e0d0d102823ef20b1c55b0c521df425e80bf17f5005e0de88dd02c20c048088951037e169c1ee8fcd011e005c59a899115f2263c599912524e20bf45ab8b510ab64c7c2af910d1e2e34ec5a9802501c64f2c05f83030ed61d9c7a987e31e7231ea09dcedb0dde3b6200bc30112a23f340c481bf154e0f741cc801702762c245ae8163173e0b5c1f2888d104a18c484f8b9d0ab6415409880bf032a164c5cc41639612268c4d289a10f3a023c0df93b30fde1a3c05f8b9b15062e642348b9702c612f420b8b9d278204fc8dd854d08fa1d747c9413b92a20e641808fcd031206fc5538761027607045808b8105ae0f94446888f104a23a48278b71196e43420e0c399011e06fc55383dd24e20bf40ac855b1a760704206897f130652fc450c8bb07c910360b0855b084e023c20641c1873207044e4894d117653fa213c5a707e20fcc00c93f501d612e43f181a8881b44340b0931f0ab640442d38f17004a038c09180bf06063d4c3f18e8b1ab60a5476d430389ee519c9f78548827725441808fcd002e1e7404793b30fde04ec4cd8b0116f61a3c05f8a8316f22dc42c98469097a058c5be83f7060614dc7d786a5231e505c45a430396fa2dec5b8841716f212f42348999133a06fc3b08189154e0f7482a840d02620c0c88089071141058e3f790ff084d04ee87f81bf24e204ec4c08d59164104ee17e81bf24e21fbc9d990ff0ec2023c0c48aa70d1e02fc541816317fa270c4e08be717e6103429b8faf0d4a463c45a88b7104a41844748879027510369e881bf07ba415469d8131081a348c76a84352252209c0ca48bb91162234447887510fe2094474813a82c70bf43f7855b0abe34ec0e581cd1d1638c41418e60802f0e640478161202206240df8aa702c62c244d389a317462d742ca878720f224bc49c893b10fe232c449836d213e0f941438b9d05ae4c7c8868b9f004a005c05f80e317362e646188b0482c70f740478aa702c61ffc45d901f170122ee0df912513b225520b1c1bf0ec2023c0b0901103122a9c1ee90ff12aa266c5c28d7b17222dec5be855b263e443482a80250262058c07185771b562dc46698733204e0fd445d80bf160122ee3418b79032a20a445688ba92ab05848088aa70b4e06fc892927105fa275c60584f70ab63c5c98f910d1a76009476780e30fba1f6c0318d568603254455381bd07ba282c50289f506a606fc9388a2105aa254c4ab8a03195e157c8e883e511162234447887510fe209447483008abf1fbc34791a72afe04c439990fb1e661c6c436855e92a306f459d8b110e922842483cf9308f91d260b09011171a0e7c0df876116c626ac4d78aa707ba4f045db855b263e41541a98131028200940b180e3030a02fc5d98593032a208c41288b3111a0f9416b8bb9002e36ac3a448dd837e0f745d28bbf14564d146069271170d20ce78b8b9c8f47163c0df854f10651e1690c85e70c85109e0b090111e2e4c7cabf910d084e43ec01285430e36038c43e80668f07272c4e3813b17011d265d98bb5175e36d493545af96ae449459d441983d60cb2180ca1112a2255409d42d59422449451442438b2a41e20aed00b02ba280a120c88f11d22234802888b10ea1d04a0095390f461dd43c287830aa642842e8860111b9057616a82cf13e1001e1ee80070fa5053e271868d0e39001e82393df2bde2934848838903123e641ce878b037e4f1c4a0906106da090c120836b1292224c4a188e9200a20944ac895d208e4f7c074875f0b3e291c9e783e52abe0c041818ab105b6098c51e814f1b5629442a991cd0ef6174c30f85af120e1d24279858f032a04f4003815d0832234a9efc1bf1f321d7c848838920a329048d48a4c9f33411c7cc95ef21224f7c17186e91f3241441ee8a67148229341e7919b073208fc9728e5090671d1441953dfa1220e247cc83dd14ce29841e795932c46290452682c925930e647465091a12241460df904720a255e451a5051a08e41449ef81bf0ebe4b24af78a4d14820dd486f53df837e41445268375073a4f1c4a4889307ba45143e992c92bde29042fb8a3d02da06243c5894120c20db44a288b915620f94144828727be03ac52a80bf14a6164c29253dfa022256c0d1818d0be6005c05f84bb14aa49cc52952c9949a41449648a46a0a30f7453391450fa6256c82880bb23e141465268a4107324f7c16b837512b2257c4ae895b07ba1f4c8a28a6714860f94445888d111e21d443f882511d204ec9ff8a46827706fc1cc837505fa3cd409d9050a807111432053df87ba328c9ef8a6714c228d4ac98f98a7bf0f748a287d312b6257c53393df27ff0f3c9fec0bb10394f7e9ef81bea7f336d48c753df94ca2934523912514854f462c7859317e54f2e9fc81228ac3153c39f85609ebf3d7c8724bb1898e188c5d853c18b1e04fcae150df85ae55ec1d390de91f71bac47d4b0780822c1a5c8c58d17214d6e30195ae9fe308549ad44b189623fc2861c5b72185100e2e8840287fb17541fe48d7878a235a919c6f124651f2e2a787caa39f14f48e753bf843a56429d9c3db29d516de1f885b6864b00ac1924f1582363c5245fc709117d14162c78504a747017ca344d418ab6350285dc04121751b0e26c86c2a72b1b1c36086cd0032173245dc4bd11754e4e2c6961c91eb00bc47a537b82fe) (ReplayFast.packedGroup 6 0x2234291855310ea401454c833519fe07ac54d94f70481061600b939682c72ab4544912514f105762808158802f005c003815d02c606fc3af95ef079605840df83dd037a314c9e6927b2026255c4a993c101de5014510416388fa43240c694cb072a0584808842704ba06fc3af8163134e268c5ae8b8d20d64f049e38b9d12920c0c44993d7279e2a845cf4163837e11f486481850aee532c1ca80e9084e0e2412e875f1f9a023c09184bb02c612843c593c7188a25044a4899b133e4184455889306da0f949e7826317022a846bd8b792b822dea250c0e9011e048c86485870aee058480881bf135e26ac5b193c1176e156c98f83032242032c0fc808327522a84246823b23461f0a0b1c92d0b2a058a213caa708fa43240c281bf0ebe0f741cb842716ba2e349e093c7173a250405f855b104a2e6482a859325fd109e23e80e929960e548648577030a06fc1cb84270f3a06340b08fcd011e02fc25093c7188a25044cd899f16f220949f88593032a020c09890a88943023c09184bb017e06fc3af89af135626a44d68b6317664fc49e085932752020c5db8baf0a6a1054854842302622ed40ca84691046209c41488b3201a1df4456918f227612043c48f92884f02fc341816307d724b45d14163837e1d7c88e8fff12821ccca7288250ab64bfc815415d837e005c003816304ba0e240ae84270d660fac59d93c71292224c1f2834f1ee50fae1c481bf05921d7c86f83e51fee0faa213cb37071206fc3af91a9037a28420aec7c702c20f748fa83d508fa404420681a901c603ac0ae8b3516763114599415d871206fc3af842702b911f60de8c82884f0b24660415d837e0f745bd89bd278205745fe4163802e058c003440d803203ac7448ca882c706f40df875f02c2169c0b1840d1322263c5998b3b14064f049e3901116a2250c27b855b263e3c5c474834f067a2afc2a490dd03822d2a206c163154e1acc0de81bf081a109c58893c71292224c1a785f7156d109e1a781bf0d662a9c3af90df07d6252444983e50bee250483081610b4e2b244ba8aed12e62b4c9e081890f1635ec575836d15ca13dc2ad8f1705120a1c19e8549082a415c23480bf15c10fae3af93c72baa0fac5dc86a50ade2ed2206caa7037e28449e38949112617dc1a789f082c72a9c0de87c707ba0f54641910f030a058c59a8b332abe2cea0b1caa7221e06140b1839796122c04aaf8b1082c705840d480eb0032038c93d874902c6266c9f8416382c206a40758019037e1d7c62293c1134620ca0aecf2d0605005e0ae8017000e058c0de8389072e55c450283d114162844942901882c709740de8a2b13ba058480889db2192063483581bf2bde2e942c385810aee2efc07485a707ba2e1c8929271183230341a9855b060641548908f83010607e421286a70476150c55085e728050576003801702ba058c1cbc34f2ae206fc1ee8065079a53f41cb8159037a28144f88a250c4a128a1cbc3d102c21db4a88869900324aa42ad861682c7058c0034301a21e0b862bb940482d71a4486d41638d3200641e8957102c206fc0de89531422282c502816324e228842cc87cc82bb005c0ae95ef139d05760038017177e27744ed8b2902c206f451590c901d215dc0c693cb09764fc405f8bfb0b262e941cb81bf196206241ba83dd170e4f04606855b1e5e0d4c098821101064ea40ca841508462fbc4118827180a1df443a887f1166187c2504063831e06aa00bc017000e0b84206830102ba0d3c12e94bf000e0c040478161231a40441c485a7037e325c727855f0ec215a474d83e51d1a222c446888f0fb621d443f88250c6223a4973909f08fa0564827855b263e44342138d3b00c63a0c17e89ab175e0094071816a88fb2ee43c18b5282bb0b840478211081a058412e918d037a0e240df86e902ba11f42d787ef0cfe31847b545af8abe4b9c2d782c91d3615a43b081610b4e325c68a8e8d07ca1f743ed888b111e3a5c43a88e90e5a387419a806322ae156ca72472d8ca60134301829b095f07ccaa586b888fb393c1648e71166a2ccc59d87ef224a2d5a180c00702c20f7423e8fcd079e1db425781a91b8e0d2418081588ad30e5c1cf8b3a8abf2cd411f8b8c88fb001c0de8389037e05747e6440d96b20b2412e9229169205848c683dd081a0d3c0df8af3071209745c381d310e637046068f8103be156c49f440d87aa3942181d31f2a7d0b860de838904ba05841708a03231a15a4508415d869e057200ec01d25d90b8616482e114050b56064859725b5058e50282d51415005e0038017069e058a180c2fb24f60f745538fb30f461cb40758c5282c7005c0de8161037e0f740b183cf0eda371c0d4927b06922a9c17d8fb302ba12bc396815901d61e8c502415d879e49ec0b0876d1b8e0d247d985c91a1e5444ac9815d103a3c5ca7280bb1ee63a620aeca03142205749644163802e06f40df8b2916b22efc5a48a2b15e60dd41678163182617dc31291e91122244c5c3873302c240444ee89db0b4e06fc2518741181a306427b855b263e3c5c2cc833d205615240a081c1004a2fbc21192f91809058e0de8a2b177e06241ba8b49037e2e1c0b191791819058e5c389db13ba35ec602816120222bcc5ac85a709ee156c98f8f17067a152420a81c117de18a416785f72a0e223c3a081630b32))) (q (ReplayFast.packedGroup 6 0x31145cf8b97166a45642888205076625044a18c8320c223a416c8f4506a22b3c0f294dd063237422fbcb3b171a2ee41dc8cf5128623a443c903b200d179e2f38c45173e2cd4a2e91588bcf2cec5c68bb928ba33d2269c1610b3250143fa868f24d21ef43ca835128564ed216bccb1177e2d645d283ab05fa11cc3fa8c1309a6247c8278bef040a28ac16c82d689a72d645d283ab10ea0cb6196835111d911ce6d883091d9d02e61ee8365000e2c5c5b58a9117ba2f643af85e7000e2dac5ee8ba7188a2e4c4db89b308fa16642ad84f7000e2f745d38c4517261e2c0c48bd90ebe05842d389b713662d141d991d91282250c83088e906da08f42fb8bd70ffa413c5e185112a86442c86c80b9178e09145e4941f0ed251c42e687bb08e61ccc9be94dd031e063456a802501ea05ba05cc51121b21664aa186971e3a30f4200874b028202e42e68de92ad6134c37145f78b32156c27b875f02c2169c00389b7136650142fb8bc30a22442c2908bc70b26185c5e485690a4a547450b461789b24254a0f45f78ebe43747a345e7a7822f422b4c6b5098203449ea43dd86ca001c5278a67148628d45318a3f0ebe0f740038a4f06ea0f040b68a4d12b6257c2cc85690bce17dc2ac91051fad17de53095ef13be298c5288623069628f432482eb1d25179eaf7859909ee0f040b685a712b6257c3fa868f24d20d2c6d88e9b17821ef43ca8a3d03561d348b385cd2b020aac90c8e411f7608646994569800e293c1e08a6714820ecc77387f514c21ab477186e32b72512c746407b8c4a0bac03d4365800e0d9458b84a1965228fc5888189069a0e5a1b2c365094215a451a85af94f22abc5448c4524bd15a62b0834d0ad115be3c390028ad315845338a4d14ca298c1a58a43048624bc80691430d4a24d447487410ebe16540c48781147a438c99c94dd21ba146c30d8a6114a23d2c0b590f714a9158614083750f5215dc0c684a92c0e054c2a683eb0abf157c5b18b5d17060ebcae5455f8b2a04fc2b08ba1188a2eea2a6cbbf170e2e949388c16895326ac4d189db188a266a250c0071522293c0038b6b17ba2e9c6228b93136e26cc5ed87fb17b21d04a82847d8796058480994050f4d109e1e28db901ee4a9a1f2c5951fe90f769e0815286cb0d941cf834d000e2f6c5a28b6b17ba2e9c1d982c917b10e7e5338a4d14ca290c52083b30592298a1b2c36506ea0e141cf8ba316ba2cd45c683b305922e821cfc385125a0e2453c8b830b2a2d8c3b28b3323b225048028ff5165e4184a8d894311d20f341cf8a04879b08141a88b71231606da1cfd22f0ab613dc2d38b3306a22b24a3690eb05a238721c4c595188a2cec1dc911b128240147fa874117750e1660c8bbf170e2e945ac82fd07562d343a08c1686eb299c52392bf14990d960038bdb168a2dac5c98bdd0b2a0ee488d8941200a3fd43a08bd885af0f9c74642c98e8206ea152cc7f1a6506ee2ca9068800f06ec0034241808212520dfd4ab16f102be2d380ae830b084c6fc40e59e0e322c6b3408380ca53f2003c1b1000d005e6168588800f03940418017000e29e45448c45069e2a02072cfcd037e005c536818512ca020c3af800714f20e149e08aa304822a249e3839d12862524474889321ba0f9454c82e905b602440728aa914de443427290708483005c9b941858482001c1a7801714ea020c90881bf030a29b2120c083002e2a0453c81bd988a2a220c2ca8906ea24f49e341638ebe478c82e955c827707a440140838362020c00b83751511020e0d880070106058c0de8017037e2abc4f38791027653f41a78aa914da18940c28aa3094629e20c2c34f14da1e44a7e8aa9299e1b6c54f86a512d2259427b855b0b32185c5e981410286061454c93f31f79061626194d51222444a09dc007069e005c53a8a6d037e1db42d28965000e059453c813b155218942518aa309ee156c2cc8bd313a62a241cc91e90bee1ccc4478b1520563df40be8185153633fc768418589ee18940c28a9921ea3d6c21f8a9f097e34fa0c2c4c929a904ee16781bf0f22005c4b48965000e1fbc6ac93b315124334a648aa3153e06241cc91ff15364f4435284f3027e427c2ce84690a9a230c46c8a9910ba0d9415290ae810706c40b18017155e06f44f381850f221694540896912ca001c0df8a791f9a023c54482fd24e22a8c27b855b0b3209045548d3b221a3ca40c8858905920b8c53780830e9a1d2c81082d7232604ea16bc7b31d961bbc7644083811e44342cc855b162a40ac0228179004a037c05f93a91f06020c25484e685930bf474142418b322a2453c879112d225949ed87ef292e4b2c3b58767240e43e458c8a99249a1ccc2a991050c3655248de813124b5061600b8a75037e2a043b083dd14f2061416b8aa904824f04551424192d225941e99086830b005c53c8a8114ea0e7c4b3896311422a220b1c1bd030a06c40df806507ba09041e6801702c62a02120c1b10482005c0038a7505920b3c1a78a6c8593005c53a8aad14f22a240df82430732422a120c5a5002e001c0df81b112ca25a453c89e7155a29d454085950ec24f04551824105ae0b241678aa914de29b4047910d017e2a6c1c48a9f084e2a6490394f327e1109e2a99053123e22cc9fc438989ba55049e542418ec20e7c3a0896512ce258c1f28f5f1116) (q (ReplayFast.packedGroup 6 0x9742ad912113b62e1c67f839786a2305c6098bef0c462bcc32481d31be10e161a68ba486cf001c5ee83db0ad90cb660b8b87000e2f740c38c190b2a06bc515832d2322054a196cb87182e30643a0800717ba00dc1968c132a4a24d447494dd06a22bca196cb87182e30643a0803704ba0d9c5fd90d3285e2fbc49a88e906590d9e0038bdd0ab62e1c60b8c190e8216544ed803704ba33fc2cb8d4117de0cb44908825032a04c46488513080e0d442de8dfd15e6074c3148df0865b154ca8790e515e60d3c5d24051970e001c5ee8a6700a2054c1a6854c80a300dc533800717ba2abc0b089dd13b609741a680510b325014269834d174a2efc17e922916b20eac1b3888310f20cb2028c00717ba2abc2b08384806f00dc0d68050837f06bc3564051872e12841cb8037079a054c02881bf069a298a0dfd5f50a9e163c09f909f0e8a06bc461900d037e12743af91dd282a492c5268bbd040a0f6c5d78623177112761a68a66837f2844a0a8a2a80a30e5c1e681530b1e13cc01b81870b42001c1ba94610a9a32042af875f0a9e4f045ae8b63170a056c3c58ffb1282250c4a28947035e418446a88e911a6244c41b86ad06da565410283db0cae014424e8b71170242cc8c580bf266206fa3b4c1af144d1d760d78a0a8a3f4f0452143cd872e00dc28f834d06a2518464083cd035e1ab410283db0c921da498b8bb9173e2e04622875c8ed33b7c1f38efe8ebb2efc5d28af317de1d2652d923e8d5b320c51543cd990251840d786ad170a2e1c5ae8a0516c644744a0894320c223a41e6951a8d5b51843568bbf174a48dc60c46ad85920faa28fc4f7030e257c5338a4312b6298c52683750ebe1e2c1da9415059225044a18a6520c223a42cc836d047a41941ed8a61209e29442ac834b147a1894a6e947f0e6646d428f929f162a294c3f3801b001a3df452a917b04fd185e70e8297852e393a2b6c1af14550e5e003803717b2065e0cb856c827713dc862407b8c524ce201bc07b02e204ec3ae803714f22e1c4cf899b1602169c644816d078206845648b8316c6155c1008cc50c2e3b9c2cc83b3166657bc5028e9b00da51346998b81013e49a42ac851122164362100c75f03422b243fa8b81035218943bd943b123e2ccc80680f700d62dea01bc07b02761d741cb8aaf0e9200dc5558557069629b4544878b07d20e5419d897c806f1d24557813502e21fd45558aa90aae1d7c1a583e714da18943bd891f201a06e44f386ad15121e2c03587c9153e1a9407694ad058a2a64324820100e2366401b8d2a8d5b2aac5548a6d0c4a2abc53a82d30d5a3a5c9a78e928e9306f4557439780f604ec3ae876916520e5c1e087831dce57f4af7874916211e0e03d813b0eba1e0c1cbc07b02761d741cb87698ed20f041f4878386960f040b687f5035206e43c195ef01ee28ac5088a27144a27c43dd8a1c8f070f043c195b90dc61e8c3d48b3b16aa2d4c55f8b4f0f77155c3af8625243601aa3d4c7a90d5a3b8c74b83b305a62b4a3d4cbb917fe0ecc35a8ee28f471b8c6098af316b2301416986af1d2d1e0e5158a11144e28944f88a030efb155c312943a8ed305c497a813502e21da43be8d9f220e3a6c1f4897b078a06e464183db251e1ab478386e30dca03ac73882871acd1df63b484a902e20f9c0dc8c830efa10349fe477d8b32497429c8c7916791da609a8ba50ed2367c6d88f251d9e0bf45df476993ba276c0dc8a2b07ce4ff230bc1710c2d1d760038b6b000e2c5c03d8a910eba05c41aa800717ba2f641ad80bf178e164c5d3876917921df426e8bd70f06136c5e147838aae001c311943b2bde2d123bec0eb0f161d7c3be8823201a44f43e483951b411df60c4813503291da63c581890b261d7c003852717ae57bc5a283b30a4a23240678dab17851d7603d81712289149e25f87c485af0b5c35686ab16850b5e5e586b5168d04ee03d82d70a4e2e1453c8b87160216543c0813b16c606246d193212bde56e40678b3316f60ecc05f875c827706845648b5d02ae1d943b48b63075e3fec09d8c388ed30e544bd911b2406247209dc13b12851d762928b788e930ecc57c472d914e3c1a2fbc3b307722e32293c07b05ae149c5568aaf22962aaa293c1b90a4e2c9c5148c15183217dc0a989d713b22ef4496878b17460f04af795b90aaa404c5ab8c032b1a0ecc5f6928b017e2fe2293c1b90a4e1e048a588c7164a27444ea8a2702a602fc5fb86b317d632041e0855520265632359cc81177657bcadc8b5506ca3002293c5951652305c5158557017e2fec3598c05177e06243c3824320fa149c49746b3ab72187e658907d177d185e0a98149026e367a2fbc75f2c4d16be2ab907c87bb049494f436587664a2a16bc07b000e2f6c5b580b997ba452c5ec407b86ca0f7405c807b0b5d06f60de8a8082c70d44536407b869a0b5c0a98c81072e1534658854f02c60f144c3924f01ee4dd4641835127822b245bd807b1701058e0a9854f27822ccc5b18b2f16ba47640c4878b128241841b6823d0bee2e040b185e68bef1fd4347880922ce1ef216bc34d02c21664a02855b0b4e12a4a438c81072e0b5c269c3c51fad0e5e5948b1103120e5a16bc4d305ae2e045c38b3316c62cbc5ae9159128623a443c903b0bcf0d4456442d79962134c0b08599280a0b5c2f385f70f16) (ReplayFast.packedGroup 6 0x32fc65d859909ee155c3d68d4d2aae1564284803516e23bb46968623085a05cc8d743678b32097461e80bd016e2dc42038163000e2dac5c187f51702188c2cc84f70ebe155c4cd899f0e661eb43b988e909322dec26b846d2106264c0c68a2e8403053c0decda300a1058e12e87c32b162dba0a7c03700a200840b1820102e205242cc825d029e06f43d787b3059336fc01e8491090a55f42998b14837b0084028817102921664883803704ba40dc01e81452afa049416494751042077c522811d034606b4557834b03790b2612e8c5f16de345cac5937c829f05c412e8007136e1ff40a7868d206d053e0a485992ab24574883825d206e00f427189932afa04940a78fd11b5251d20a7c59904ba317c5b7814f2b161f0a0a7c4f70a1a1d343a587ad26fa11bc0a780b2840300dc0288021026a08046c3813502e2001c52c82c90f6636743a28bd90fea303c16f880915dd08062cc8d87040209741368d751fa2417c5ad42c984ba366c13682631aea360401f80a927ed058e0288135004205c401b9145059205240a98d8702c6366c3d98d9d0e8a418a164c03700a205c4010825d0592441c8a942c98b3204d46c381630403366c3d9937682c7097413682631aea51bc6c040b985be567a010c021017201440b18037170e05c45c1875f14620dd41f440b9804201ae0038b6a804302e4028816300420b2403583e922960f041f5406b99020f041f4402180d602e40288163026a367c60c8021007a0d9a05cc051000e02e45ed416380a208040b8836d146200dc1008b8717061d7c0038b6b04ba068446b816286eb001c5b5897b23522d8a1b6c0510402368a1b5c6710cea2fd2100c06b0ff601440b88201059200f4abe8367202a0fac60c436782e255640a280230b2a155464085572296187a100c051035a1fec0358037026a09746c3820113ae276455683e7103a002c01f8d7504be09b46c094631b35080601b80510fee01ac3fd813504ba0d9c1b5820122961e045fb86750d66366c5f58c61188e338a1b5c25d182e2fec3a086751b3a366ca298fd886cf01440d687fb00d60d9c100914b13a2275405e855519010d9e55789db13ba0f9cacc432d843236ea164c021040305c40d68a3322962ab20dfc5570b2a1d043388a4a80d701440dc93131b4a452c5134051870a06fc521834d006e0e140df8b63031201ac521805116ba3714599898714f208042f383db17022d741dd82df1d1a0f9c74d420180a206fc5c2878114f2061c0358a43006e2d740ad83bb201225044a18947200a23a441b9551246a06745c08b79019e138c857812316e2023c564918b170506fe1c281bf069a06fc035838500a200dc12e8c8109521d7c1a893c10402054c0e9855b05f637e41f382c91bd651840de42fb9f0224fc0ef42c98ab6169c0b094871e2d0806569832d159d06fe035838500a200dc1ba8a63149a1e2c0c4875f20a257bc1df8a35076a50544a0906106d60db474682fb047a097c1318deb18c2397a077c5b50e7101ae03580ef069a0e12077c1bf01de00dc07bc25d019103be1c2806b069a03bc2cd806b070a014401b80f714f2266c5c18b5d02c22d8c0c483af1b8a25ec599927b1dce581cad5820081ef01440de806b070a014401b825d02c232043af93c102a6156c6a0836681df01ac1c2805101de03dc13ac1af145103de0d78a27140a0e7c16440ef80d60e14028838900d60e141a680510f0200dc077806b070a03dc13a89e681ef0e14028803701ee15841f28b5c881306246e2427594f22a6c33a9235126e21641a88a6d03a60b7413a43e58eca058e5b191a9166503be035838500a2058c5138a0514520b24077839f87760d34505432783a60c9a077c06b070a058c50280ef1451058e035838500a2058c1c44397835e2ab21c4c34d07d5058e03581af070a014401b816314f22e0c3af8b6303122204599834d0ac1058e1c280ef869a0e14028803701ee2aac3af93c101de054a07bc38500a232042b082c9071217dc59a40ef95561d0487183e50aa624d454c886f187a04c419381d302c501ae4ef81af00d6294c4ef8a35073e298c1c280510ebe03bc028875f0b26290c1c2803704ba16641ba8a4d20a240540c493cd0b0e03dc1a58a55147a149c0e982dd072e29821cfca3500d6294c4ef838500a200dc5328781246a24e4457859114aa0dd41e0816d110e0e7a035c9df035e01ac51a40ef8a3e054a035c9df14c603bc532859b00a21d7c5218385006e09741ba9051149a40549e6858701ee0d2c52a8a3d03a60b741cb8a6100d61aac263862521450e5e3fa93e51bc103be028875f006e256c521895f070a16541648741072a0f9449c88cb213e054c2cb927b072e291c0b69051149a06a40778cd3081204c483e854b0a250e5e1948374870b001c1c28a91072e0f360738bd8872f0e1418e414f8b9a1b1490c814e870b01441c28396854f0a9c3e74397800e2dac5e895cd17b10e160038a4f00a200dc0038b6b136e26cc5ec875f174e0624aaf91a9172611f45a243678b4e0b548d295e0865b0624aaf405180a2299c5c3800717ba305c1968153213e18c4490903d07090cb601b832d06ce06bc515800717ba09742ad859922420f345fd859318262fec3398c17170e09741cb834d2a862e9406580e1180a12fc2348481115221d491f8bbe879b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa961528e9a926f3eec02c9218910f221c6be492d805a49b248dcf791129241e12e80c291f34fa483548f18aee5892454c7bb115237420d5c161035523be0038ad691db001c5eb48e5a3e20c7246ec3d106392366214864891ab001c5a248d3800e2b52468c4ed284e13ba466c61311a2082a465c5e9123523263289042870f017c1c348c7918e3bac21b8d26918f10bc2188d2a9187082410385b10012078a45bc8b7188122ee103820900264e9a45bc8b7042e087467948b79be234ac10a8e38916b0ac42b148a9842a3452085c10b1aa122869418d8c912750ac6c69166813b004c005809c908f17a44234891a3aa42dc16e8aba911f169caf6488d84ee4b922eec89b0bb9221e4438d4f05063522445c2bb07d1221e1438e588943181c2504447888e34a40888ce6910710d498348818072308a439c79d0ced12be30184ae88ab02b422a485dabae485c900835a90b308d441bc5e91f2120ce10d8d00905b213480d4827894e0a3c7bc482182262bda401c60d239e0d04a5747e79cda0a241438d648fc709b477d47cd85520fa2240c05b006a048424047c98f9233cc1128df08f93088410f8d2a8f8b043417a47bb92f2087c1098d008f53046477a47a3851e4d2a3c4c83b10c61e0e08682f28ef717ec3018e388ec704344f94757892e1ada39cc2a910f91b462ed8f65137d15b621a856c8c5710dc2eb83251b124d4a22ac2ab2a29111e08b81091abd10ce301921f26cd10ae0898f8486ef17ec6998479091a124477c8ef114f61bc42ea83771c7d100e025810b01ad0fb61198668874723bc4788f7f113207cc00083fa87373f7433f41c584624dc2029cf151acd00c67828eff08f2122401881c50242174474d86f908f2014c720821b0c021acc738827704662ada029c039198a332402d82292716026c04b8165088e115428440319de23c1477f8e9b1986331c78380311c82014c0e2c25d1c423daa029c28f043607142fd864f07da174437c839b080610cc21588f911fa20147bf88e711ca23cc43485df03e61ae43b187890c560bc41d18053235a44ea018c12100723c1402d82290136025c214803103bf09740ef40318ba2100c47e889b02fa00c208fc057023d134e22b84d28d8b39c4359c651050647b482146ad8df60444146932d05e63e2499446ab842609b42ed91b1051e23e447e8f7f107a4d2c0008de68ceb016c118856a8b6b045c24886691de20844016843127723bfc37e85d524da16d232bc2b70255191e44a933d277d187e2448ef10bb211e48d988f911fa3dfc44d84a71c7e390477f8605845610ea2fbc0ad28c5179e1178e4089a71c3c26945b5844e39022d0c6fd07c5167e2eb860106ba23bc4788f7f107607cc0008f2289a313440018f228b2334cc7788a7b0adb00b42ea93071b224d4a284c3410a9113ce42088e10a1900c61fd80311b3d10b61088035198a332409094ed1ce210b477f821b1c82016c240c0590136111c22a95f8885b194409084570ad613bc27493d300b61ba438784971ace39047838db716264d6a063ce9b006a3c1409094ed1ce23dac216842908ae031c77f8d670df2028c0868508885b00d409094ed1ce23a6c78284ef09d2125c2798d67090236dc77f871b10a21b2436888010c5e10b2240c6e9046e4db42b5870f04ee016c78395d1090115ae01a8121270913ae23d89b8818f3c1477f85d11d361be401f80a5023a031c13b8e710ca215847208e231e0e1c6c9a985fb051213ac47784972add158614186010c5a2384821455f823a4af4277454d807e13bc37480d329da39c2293c4a72a964d6a28fc10916e514363758c668a134ccc783850905e6219443088f3109a071c2d585ad0c59142614382831ace390411482b8823f047c04d44f38072015c95d82370135134e303823721dd131e12e8324895317b48b744a18bd2191a24ec65f0cfd12662168efe89033904327926488fb2e4c5a281eb15a911b67e88ef080ab181402a81f2885b2b147204407895646621fbd4bd15aa2f5c1698b4487d72f1c5e883f717850bb61f582ed17ae0bac56a43eb944a3cdc50b43e587a21b3c72443bf9efe3dd21cfc03528a10e264688756870b29ec77f43758cce56c21b6cbe317ca13245f8436b9c820a3474d4367977e2e941d58b58854b086c10982191dfe0a946fc407180e2286a1b0c9df00de2942164c3c707d108060e18df881cb0a0c143828901c906f632f830f1f6e096a0cac30d0b1104960928bda82e706540b98b2d17bd06565498ab3073a2a2a0b9c3a9076a2ea20a7c30f1f2d02e605c8c1106c22fe2092d13f178d02e61b58b230cde2c7a028c58f28b22334800882d126a06542b594ba806f053c0288125004200dc0038b6b07b62e0405c8e9a829f06f4028c125004201440b8803704ba04d46cf81490b3200f49fd8137a76e19fa092c02100a205c401b8007029e08045c38b6b0fea2e04092817316fa052409b80b91b0d05ce3d987af0f6e097416487b30f6e4dda092c00716d62e0c3af87f51702266c4cf8171024a2df40a481371b3619cc5bc80bd16c606b48d48a7912f62072092c00716d62e0c3af899b133e05c412e817322ba40dc4c9812516c606b48d48a7924ba2cca0b9c599000e2dac5c1875f0fea2e042cf825d06ce2de43398d9b02e62d6c815855916e241dc3118efa82e7) (ReplayFast.packedGroup 6 0x5cc56b82678e361c7c9b890bb0cea359c7788d330212364a0b9cf051d363c1c37781cb043e08846998eff0e72016c8b99369038a19d401a8ee70fd60cfc4cb871f124a05ca018cf0500a600c437482671d361be442c8efe84cf00c43748e711e0a014c6fc82671d3609fc37d86f91df23bfc1178ab7043e51e4699403180a600c41138031042210b47828e71000e014c6fc82670bb63a6c26884a11e0d134614482f110ca218441e884d09a1128611682111a6612841a582491acd1716432883d266d00c673880071e0a014c74d8f6b00620ae46b382871b6e213443087c4806310b430f80310b8a3bfc5768e9b1992331402982251a66120477c87e70f9230cc19d83e88fcf016c0bd834d0302522a3e4cf0700a6220488c811b2ac252b46b38d8f14ad1716029861f106e00c67b58e9b0c3e39c40038f0500a6171415c8d67050e36dc426886105e20bd408881091df234cc38780308c3f10b47828e7100a637e41338e9b04fe2adc10f82211a663bfc78f83e8885b014c21682270f9110b673880071e0a014c3e48e9b1ed6187c15c8d67050e36dc426886105e20bd408481111a663be42698031806210b230fc7c9000e014c5eb85c59e0e3dac74d8f051992331438d871f0c1a17a424088031a664e0c30f85c51b591f267828e71000e37e4133827f162d0e2615483888d8b31a49ae855f8fce40c228bc7c91ba234541118e92895b0ab446644478e720fa2085c44702163452236c3b317b9101e309958923b50806a15804710b905765899232818f00249d0405382ba031c0298e9b000e3904782821104023bfc37c84071ace11b4256894704ee046c62b855f1a6512b677f8e9b1c8208446fc823b02361b1401a83510b3e10a404c446d8422390474d8eff0df2101c6b3825d04da315c78a8df91e0e34cc147933f08d9101e00383e30a9a0424088825d1a66388477c42019d363c1410086e90dde1bec7838ef90c0e101c6b384ad046a3a6c14690bb1de2001c6fc803311b512b674d826d12b5080674d821112ae359c11a85171bf1014e7b58e711d36001c7208f0502ba08440298eff0c02174437c891b0a9a1acc69984ad1acd014e029893f04fd014e7b58e9b000e3904782815d0422080477f86f9123615340298d3284033dac7388e9b018e3904782815d12c61ba437786fb1e0e3be485d8ef10402359c052811d0956454c931880884033dac7388211094223dc6998839046e08024b1c6510506001c10882f112ae219443088631ace20f4400884d11d63c5405281c71a6600144df81f31bf24ca401f84790195031e4b18eff1e0a3a6c37c815d042225944b380c70e4623b24b3c96512c63bfc7828e9b0df2001c720815d042237e41368b1704fe15346b388ed0e46114c38d496592c63bfc7828e9b0df2001c720815d042234cc11d891b04ee251c08283e31ace315c38d88ec92373c1474d86f9000e39c47b582831235128674d80071e0a39c47b586510941258e74d8f0502ba258c37486ef0df63c1c77c823521763bc43038e9b000e39047828df904da00cc58b827f080e4a746b34963846a3c147208e9b12ae359c00382111bf209b458b827f0a2f145c11c8d328a2f176c13680070056145c7c28f07022e0acc77c870f1259255e108895712b708d46fc4957851a001c13685db05e22194431883d100223ac99a81c32b0e34cc778932908f24c6a33ec59906ea1f0233dc67b0b5619f24aac2a30c9e12ba4a9cd6304c6353a4a8c28f129b3c9c25349498ba24efc3289146928f02a413b8f668163162405886e4820f041c57f493f846a0572410c04d095d13ae747843109d5042e0858e90820f20840838d50927b1e4452f493b9c922f7a496c60709563d62464c02b18b626fa41fc00713f91cb60038b46854b001c50c415d9c82057474d8eff04360a9478286f915d91b16146828f0e5a359a0aece41054a0572250c109266105767828e9b1276057455b8cc9198a192421484a11a6651e422884591df23bc437d847b09d62b8c6fc8035017e0164a5244a18c9210a47828e9b1276057455b80070942211c2afcf070a2f1bbc41344a1809a3a6c7828df904fe00ac4df8839107e3dfc40884a700ea4c1c78381171ace181c2038ef882bb084c10c8df91a6617a4585947d1b3e3c24324845108b23bc428b815c854b1ba474d82a51dfe1c8c38d821b0942157c063c031018d157e74d821b1e0a001c6fc826d156e09fc2298d670a9b0a347bc8ac489433a6c1528eff04363c142e886010e461ba469984a10a9a0414a7c84e31ee23bc453d892c8a9b1ba41528eff0e46180474d821b094234cc74d8eff04363c142e886010e461ba42a6842909be18b48bb88e11ce23dac14188c88a9b00fc74d8eff04363c142e886010a9a359c8d2855f04ba09dc23c86c48a9b086c2a6828d08f21224420cafb1de112866998f050ba23a6c0038df904da00ac1928f85108204244708d670c5a457c53d42a59d363c1400382a512761284699893d0c0e1c3c6f18ef91de211ec3568d671e0a3a6c49d870f1df2181c6f18ef118fe3c146fc84eb08524f4a49ecf051d3624ec37480070e3e3c1c22b92df27a6359a250c93b156e1ba402688271e0e1c3c77c811705f22194430883d101e21344df8df9094210a403a800304ee39c41418c489277097413681e11bf1)) (q (ReplayFast.packedGroup 6 0x3a6c69980070062209c77f8721116a17ec47980070512194c17b8861014a047447380fd092e1aea124c38904920b221c4c21106ee1ba474d82c91a66001c0188d67021208bc77f83891e0e1c842c88295090e0bdc432880f044e1b7e6fc802b260e10a4254438980620e2473884c7855a48121c4cd671d3604241178eff00621c2c77c843704221ba4003828705ee219440793070056089c6fc437785921b7c15a86df1d3634cc42e8eff044a0b2400380311ace04241c48f070de6164414a82f70bda219441e864506ee131c0184645806219a432243899d3604241128007006219642568389115219a401846df85921b7c74d8d3310ba3bfc0898e9b0062092478386f3044a001c45a8b53051223ce7388803979e200c12e861f1bf122d674d8225000e0a0415582f710ca089c41e8df90cfe0c92124c34b04911b7e74d8d3310ba3bfc11282c9000e359c08486df1e0e17ec3798591052a0bdc432886111e6239c45a8ef9086e126c76e9352916b3a6c0848225000e0a5437982f710ca20f401885ed090e22d4263c65f26321a742638df8916b089c32246df9d3634cc6b3885d059200c432c88b50713184c1408291050e1b7c1c48ee6916b184c01886591d3604240258eff044a22d43708497240a24ee74d8007006239c405180d7102a218448d82ee916b3a6c77f8225000e0ab411388a98cfe37e47ed832490bb00c42f182c90c1a190c413c22f0591191674d80071ce219fc9a343899ce20f0c1c442c985921ba47208d33000e3a6c10c86451e0e0a3c2538f7f10c2044c17b46459c8234cc1648e9b0c8a3bfc30082190dd2013400380310e163be408b83e31ace24ec0f982810506481473846458432001c01887070e2a3c1c4928ef889cf035c24b84e685930b247208d33000e3a6c10c864510ba3c1c1478603094e24944248ef9102222d477f86f31152209a45ace9b043201340038031115207cc082848d116922a6018825d23e5217672082c90c8a34cc74d8219009a001c018885d1dfe180449d88a91df2045c37e843705f24d0444548a9843201340038031115207cc0828c8c915322a401841f39f3607ca49dc25d18ae246e630867e90bb3a6c10c804d000e00c42f1885d1f523be421481170b6a222c408886705de22a6140893a911700c403a802b109b19a46fc46459a663a6c10c80070062359c084828d11163bfc2f1884d1e0e129c49288491efe3be4408886111b60bbc322825d1235222e74d828d1a66042410c800700622b147bf886105de19a41cd484da61600c2225c429051a042410c80070062112c46d8ef110162034408802d1efe2264433958705de16a412e83fb08f23f7a164c2c9042234cc720800700623a6c64288a91df22494783888b1099249608b828f0805222e74d81170062222c2da892512770a0c7b08e70924b3a6c108804d000e0bbc432883d100207cc2d4933512b516d674d803104ba315c8be85b50cfd22a601882c91c8234cc4268e9b009a00c442e8f07094e212440888a8916b13bc214844b1de200b403b81b900e922a674d811d042200c424685ff89de10a42258ef1005a17fa42ec6590956181c92b86dc896711e424388408593359c1088e411a66001c0188e9b190a0424146885d1df2100c78386590b423bfc30382c90dc219047a6841b0d3a12cc12e830f05de4eec73842c9800e39041088d671d3634cc084885d1df2168477f828d08063c1c0188c850591100e37a894c8593042432c82c90c0e1b74320849708523d3434e825d05de2194430880f102a4c1c001840290bb359c7208e9b051a34cc0848031190a0844003885d115222d478384a710923dfc408886105de097446d94c1123712340b448db8852112c983802d1de122d632c86070c821b8426d8a029153359c42e8e411d360a34699810900623214108804d000e22a432c82c90c0e190436e84291e9a112c34e8ef104ba00b49a182ee915300c47ee82c090bb00c4426cc6104750ad615a83e88f73003401e87b88f77231c3dd480384f22f3a284c5b110050cfe19f8508871714dc1c5483783520c72401c5bb0d411b6e43088e70d790ff601683fc8caf184c0e586db0cad1fae00389ec82571b6c15d812a8f9b046c68347c98db600640e688b4897b2fa45fa84bd17fd1f167328d810a0239ba3ddcef31a5210d47744731a1b21cc479c467d85060a2c731461f8bae00ac7c244a18d1a0f6c0644447800e26ca216c3f107e648ea215c2fd13f50a4e0dc8a6682e722a43dd8e1c80a71a548c9403180a605cc1138173006209dc9cf41738062014c0b98267855a199498e417384ce05cc6fc8f051d3600c40298f070dde08bc38d842b085a0a4c14a8ee71ace033402f88090696068433e820f23563842216c6ef16a510ae1088e9b04da001c14082f110ca08b441e89bf1a65099e01880530152099c15686e484cf001c7828e9b1e0e1bbc1338bd68743001c0fb82ab05522e7c7738ba907420ebc49d8a9284cf3c1474d8f070dde05cc1088df904da176c00380530e3608c4699802b085505ce6fc8f051d3600c402984ad1e0e05cc2168267088e0a4c14a8ee71ace0cecae244479d3612b478386ef0f9a2b02133cf051d36176c13684ad1e0e1bbc0038266885b05cc6fc8e9b0442111c77f41739bf212b47828e9b04da176c0038f070dde) (q (ReplayFast.packedGroup 6 0x29d23e4ca6d262256d21dbc3b703d6568a3b4ca810ec22ab45548a9b07221f7a3aecacb159a2e243138b748e870e4ca8b47358c522b42394c0150fc11b162cd9544897b189485c43f38aba12f426f902907e61ca48c482d4838343440a0809109ca34640b0931f0ab6404478b90c303821cd47c6833b0d891cf63ff80308e6b00947de906e8e433c5c0a942e185c21c1a385c70703521d0c6c24707878a0dda370c98702c249ec0d492ab01c6238c0e493f08dbf1bac756464391c648647d586430b664ed2362c5a718d221aca3646bfabae3df402192d6811302244c3840d02c2169c88781a9103a160407585c10b961dc430746bb86ea0c3cad8937d250507f679f8fb281bb0f2493d8d9500ca43fc8f387f324a6430492891c324b20d5c97a876701ba4c8c94f92b3281a07f494d46b18aee411234ec00707260dfc5d5468b8e7a1cd435844f1878a497427892608bef240436242d78dd20b5a2cfc3510fcd153610d854c890308b42404521842e167a1f9c3f30bed12f68708520885b10b4911436d86da12f2337c10522890ace159892c8caf0974448456d844a15b2286c5d10a1916d61e785b4880f0ab4203438785560e1a322c22911010e7e08d839e8c8315048e744a9892212a230fc4c1131911dea2d84768bff006c7e245f79a8241ca290cd410a41179e1e58e42843b087493645c987062d32182c5c9060917167098dae8b6f16dc5504215842a474a2dac16d1b8d03b62d194e920da137442d80ed0a7615cc2c1860b2aad0a4e1498a2a8b5b1da455545aba0c6298a1dac3af076a2a022d4c007136d16860038b928b3b1d7454043b3a36e2932031d59d00c6094a15dc2bb0e390e761ce83b28b23001c548458d800e2e9a2c5cd8b1d4a140475d452f859a0b7c55d44f38fba069a278c5770a722cf2273c1890f0e165461744d1a3ae4292263c4bf08d2162a1c5c6cf078e1a2c3f986cf23ce0f1c8f585630aea0e2a259c1ad155512b611f8de4890f001c54a444b8e7e16348f28931248d0ad653e82b4863708cc18d40df81be4f2a201c55321090f8e0738a6a86cb1e2c1b243b3876a0ecc53943a18b6614ba16bc2d70d7d0ad615a936517290ad65c582b487131674a844377a4f64a82164c78b22450ad657a8a7e84f31d8487e42558cde155ca7342498b1a52ea0f9c1b113c104ae2eb84f3064900c66998e9b022604ac74d80c91a66001c01881f31c820ae478382491dfe08943798ad6849304ac0f982491c8107ce064812b1a663a6c10c88d2806304ac74d80c91a66001c0188d6703e609e477f822515ae1bcc78384ad0cd2095213cc1f3025609267f2803083e734cc6b3804b02563a6c06480070062390410c828d15ae092477f8ac50dfa1bcc30088491df23c1c0f9881104ba1234334917d1bf217b40158a7b00e909266998e9b1c820864095803126160ad2095ce9b1a66044c12482111d3634cc003803102563be41bb8eff0dfa09e4401827902563be474d83771dfe1bf41088d33000e089c6fc867f0c3d09e6018837702563be474d8eff0dfa03240038d33086e2f1422f85ed04920844720823b124a3c1c2da8b17059209e47384377845e00c42f1812b1df209241088e9b019234cc0038e41124a3c1c2da8b170592229c73842c9809a001c018828305de07cc43285a9107a4cdc13e8df88257092474d80c9000e00c409591c71e0e0b2477f86f3023a2862164c249006204ac5bb812b0456092401891c71e0e084474d8d33000e39c433f828909e20bbc08e848d000a219440785fe825709241088e9b1a6600c4720804d02563bfc11d8601059202b498c8279201e11e4243828110810b260038e71050607cc12e80a5023a3d9a095cd331c8201340188c850492084474d80c9000e04ac7838603051e07cc12e85f7046a19fa095c6590c0e12ac37086dd025604744a7424984923bfc74d80c9000e0b2478386f317ad0b261648d331ace00c426386130062196474d8109009608447388255050e17bc49d84970dba195c37042c984923bfc74d8d331ace04240258211000e00c47208c85051a0f8c2d086010de63be40f98f0704ba12cc8be42499ace084474d80c91a66001c1248f07052a0ad4115825505923be437a83a1168d0b2601882550cbe178c246827b0d390ad674d8d671e0e0a5401885e31a66042402580071c824d44201860310923be40f988111032097446d82b50cbe123434e42b5806239c4051848d09cd092612485e684ab37e474d8109000e39c433f828726620bbc2d585c48493181c01886590bc63a6c6998d670212012c10882b5085a0b240e682490b9a45847ef8fa10d2609547a687c90db90b260188e9b000e39c448d828d03e616b499842b59d36181c01885e31a66112c320424984f600c2064cd3300623a6c0648249043e2132124c0c90592092415a8d66849303241bb86e91d360b246998007006204241248f07052a191417b8865101e0e2477f85912ada1b7c13c8f688713012c01885e30e2a3be4445842908623bc4248916e8493042402586e9000e00c438587071df23bfc21b888b1022219c17b82f9050e09746818e7081930ddc3748e9b1a66001c01882110712092478386bb020a045c77c848d22be032438a8ef104ba09ec13e8eff0baa39c42688df88d77092478382c90712017c10883770dd2) (ReplayFast.packedGroup 6 0x479c1e385230896159c5558beb075a189c76f45678896185c3128a79075a3b7a291cbaf16c62a245dd83b71772154c8c5815b0ec21794458891f0ace2ecc82d955317690a4e0c983570526081403dcb8d16ba2e845cb874100f50a4e36a819306ae0814149444ba4822e02149c33303121e1c1498b830f4a2d52149c3570b4a1d84225815309ee156ca3685230fe60a4a2d5c3ad26d5148e30b8b810c922ccc3ae930e86672ebc5448b3b17763ec48c542939d3603247208213043637e463f8efe836f29a4af9942c8327064c19981b70526148c1a5926e8a472b4c5678a690c410a4e0db833303260a4c291880903421664a54803706f646da291c193109a06da149c171109a068409a91b723ee0bf414986d506521fcc28dcecf204a367a0dbc193036e0dbe28d834b06a2291a0dbc33303260ca41b787f50d1e1ef42918ad3159206dcacd8b5e8a3b0d44438436f8666064c1b7880903420d4453186d514ca29343a082fd12be299401085c907160eac520436f86522bc44fb8ad3159206dc577874115e20e0c01085c920460eac55f43338b5606841b78171066614748db464386ae41d45698621853e2b222d5c36f032621321b7c33306de148e0d08351149a14761bd85ab006d0dbe0c9836f0a3728f41a68ace86df064c57783290666064c1ab8ad3036e2b248ff837b02a6190c01b4333832609741708171109a0d2c0d092eb20c6155c3b081b91452284417fc59520f90b8617f8351069a1a645778ad315e22b241708ace85ff1b5451e895912ba29945218a61149a0d2c2ca87870312298c52387410ec241e417e9477267241f449783ab0c3a188428e85230a3621d443f82ff06660dbc32a8cea8d331b541a8834d15de2b4c4fb8af112e62bcc56481b7159e1d043c3818902c2407493892390aee054c1d5940523e22afa2d5cd9510e10ede108873483270edc0c9859d97762e0c14fc37b006d064e0c983b7006e0ecc1bd929083270edc0c98211053e1fd43478ac30f7a2f048b3859d02c2068cab086ba8b3b0edc2ce4391806e0dec5c3429f869a084414f859d006e0fa44bd83c5110216ac1bd90eb072116ae10885ab17190a7e1a6821107ce16742d38161221e00dc2bb8581053e0dec5ae8b87170251341d7878b0c4a431c74e854b0f0a56aa14fd10f0aee05845c689ab135e28445b18bb9209a0bac0a9940506ee0a7c59d459da5ba16740d7803706f629e22cec03706f628121dbc1931a8650243f88d9504220e041db86430b3a222c74d837b25c5190e6a187910b4a16642ad813a8b3b1a3c54e9167114222a21dbcd9525b90e061c0835685c30ebc82085231965064e0c986d500420d34534886b076e0b8494881b91ada4674531419383260e5a170c1b91499064e0c986d504220d5c2ce8bbd1452275c4ec8ba3170a30549388153035e2ab40b082e12039167603291e7078e0edc2ce8e4d181e0bac0d78aab24f60c1c741459d80ca479c10883570b3a190c927869902c23dec00c874104864ce449a86250c5221bc4e48b9f17d247f438381310119190e97086178e82369c920459d935626bc5dc8b8d16c61e848268bb302a635040d7870715110ede5088a05144a4674513419383261b541a68211072e0f0c53480652aea222c746887125b205b42da91490c2d064e0c983e7072e0f241db8b3516aa56b453a43b7876e07ac2ce43b784220edc42e82d107210ede2fb8e4083270edc0c9429f842207ac14f836787720d9a1dbd41d072d0a7e70f890126ba31a47288ea1053e354a0c9c94b1116064c108959b235608247f183b707ce3a2c7148eb7104e39321dbc211032646ac7f182090ea6156c27b948f29320e5c2d283b7203a05842bb818d280a50ac3858642876f08441db86bf035e2aa43ef8a808327064c1cb45ab83d60e461c88e28872f1b5401b439192024d746348e5b1d7e0a7c6aa419383260f241f3888b1d361ddc1cb885c832708440c9874710e24aac2d5888b042235b496c92eb10d60e4431281eb261e387460e879f1c491d1e0c9821100ca52d43bc910f0aee063c0c683070fce222c3a394e51c9a2d545d08e2d17751d1e7518e990eee1d1a3f3c55b2a251de61088065296a0edc35f81af0ef11b563bb86d48ef32a6c53c8aad11622aa235fca11145228144f392371415064e108819310e21afc81486490b5608449558d6d25b24c4497546bf82a6222c35f4747977a2d5c1d58ba28d7f0844955886b0b561cfc1c8ce2725b207ac975419387d216941088065296a1afc0a9877924f60c1c420819329ca1d1a0c9c1931c9a30545c183911d99064e0a982110fce064c5cf4841a9061924a44875b01811de60a9821100ca216ca7287790c3621023bcc4a30ef21d845ae46bf842213dc2ad8597205a050435f817d02f2190a46dc7b307d122d63e891f8912316646e4488b9102280c1758b52865b22444458c43065922a6a1588ce9123222c67d82131a11222e68e8c431bc1220616882d3144921ae6d28a6490cf0e44010485d940a0e44514485b8fe652d41dbcaef181e2aac5d083b716a921360dc89f0908316740c9c58f0ec241348b88b81289a064c3128e928ef3153c3bc891f10ea4b5453c8b33211a2d72413c6252491200e564904d159d1f9e31294e50eea3ad449082d30c62427c59947e1a67629b23efc625261e)))) (q (q (ReplayFast.packedGroup 6 0xd3c03b86150406183419d8a7718b201ec65a8ccb04422ada03bc34f069a019c93e855b0b3201dc04480dd02a2307c574817d08a2144a0a8c06724fa0d341a780771b9a022206ed27d0b32037455b93ab0952093206ec599183e2ba46e4868d0c91022662f90cf162d01de044837d00ce0d3c27b855b02ca442c90c876f0a92109403b861124fa166406e87ad276e1c6c5b78ab9156e382475b82131c9503760448067069a0d3c27b927d0b7616647948259194d02261be8067069e13dc2ad8165221648643b78549084a01dc2e085bf0b321ec42548f292102144a03bd27d0b62166428a955b028205f47ab88e3156e12442e085bf13260cb2033c76f0b8216fc2d881650ab6166427b807700ce1454aad87c3028215e4639910b084a03047ab406780ee00242de837d0b3205442bc87c1069e0804033808926aa00242ad8fd3215902260338339066e0d3c8b385bb01ba0b1404440dd815200249ac85bd0b624e3a033c34f22ce02a42bd855b09ee059423a876f048e0d2406e83810b8216fc01280090b4e019c9aa80ff183e2bbc9b783e280cf14fc2d3837100cd0e0605482af0a7e169c00485c10b7e00948e08371a0d60c72123c5bb040602220a8c37d09ee156c0b2910b0ede152421280770b8216fc2cc815104fe02a401281412a9202fc1a7809b215105462cc815083ff07fc7548eb10dda3aca0ffc1ff0dee1bc475c41ff8dbe3aaa0f8cd050dea1bec78d41d58de61bf478c40778b3201dc0a8c34f032501de34b868f00120df40b2855b0b3213dc13d80772ab60e04a6840778d2e1a3c3b785c10b7e0df40b2855b02e2166427b87b30f6201dc794910b0a925524212814127e23c8203bc27b04ba17e41948cc918c632b4649815119ca0a2432981d50c1a31d410981f11f3a21144248c371076213c40893550386071c6148cd500060014a68842900ed0756672853f0ede07fc30c8cdf0406088455e4151995a318c2fc8151269a184c1408cdf15d231d42eb81f11fe214b44228c29048e20ec9aa930503aa30dc66b83710dfa15321c0d10b0af24d643df437d8b320594a0243678012128200bc59909ee2dbc62680b70f661ebc242801726ed0cd69cc8b2a86674e645b7433189c61c8c31d8f94865b3fa45b7427586962ada12acfd1166109363d9955a840b165caad41bdab36412c18441b78b32528a0cec29f1701064e2ad8f7d256a50acaad41878aae424a0adc3b90ad1053e0a7825a825f35d46f685011bed040637b8e92810f021ca2040dd828204ba044c893276901ee64e8c9b13a5014e13a8aac80430bf41be8ece8013064c0048809069606841a8805307b61b5403d80dd004101ee36a824d1f9e062403d84b3035a2a0455682fd0ec2055c3c3839720ce0e2c2d5407ba6ae2992029c193001220241a881a10696014c03d8d95006e4c0c1bd89af17762e345268bbf09e21d840ab855716760d9c67a894311d221e419891cc80f7166427b8fcf06f600dc2d287f128121e44a2f8e9b037a56d40728e7080a700241a581a1032601ec12e821105c21b541a88101006e0f240ad805313aa02220adc0090792064c1a881a113b20222029c25d001208440c9880905c20d2c0d0835100f6040436a803707921a0c0ad80530ab20fe4044415b977a2ee45dd8b8d17661d0412a41018d0612cc2ab81ad0ed1022693d80bb028a4b1ca4c832a80f702fc0c940538e82134499c9521173d0026029800900f62b4c579864302e24c941b7407b80a61674029819300120f6c044807b020200dc1ab839106f657bc5c08a430efa2cca080c1930012014c044807b135e26ac1ab80bb0aa901ee1ed834d040a261c01b8649081a01ec1f3897b02020dec25e8b80820312f45dc408980a602247e7803706f628c2044c053032600241ed834d040a00dc044839106f61e2c1da8b81106a2dc2044c053069a32c40c9820500120f6c5df8b8d17722a240448baf0666056c1dd818702a6413c2cc855b123e040443a900d033a0cd43e780cf03d21a9405f82c51b92242c1f3832c80a7002483a805302a606dc149cad3159e2b249388aee836f014c0a980090fe2502483a960d1b2a064c1ed92fb036e18245198625052606b43e48a808527291c9878a40836f081404481b7170639341bd813f0a3506de0db8b8124e22e7a0dbd317094612f4599408996c62e345dd83b72c05014e00487f1281241d4b068d430f2236542d2819307b616646d8813328be0e0497d82050ab63724485910d0062238c9f9819126fa014c4b7837b12d9014e34a892b00a501ee1ed82050c9202243704009872e064c0048af100f60f2493d8ad300ca0a4c99095b902da57bc0db429395922bbc4ba8973159e0d5c938872080f729241a687e08013064c032807b00120d341e18a65035a112c556400980f627644eb80650daa064c5d18293155a0f249638357001255c495783c685272ef45c28ba3035a29941028c150e922fb203dc065032601ec1a68a6907860a4c225d3212bde56e40b6927b036d0a4e7e78a3114664674304407b8daa064c14983c906ae0814ab892ab00f60f1e0c983c902c206a407580192ae230e41e38f7b07560bf45aa898f23fe1c821e3c161035203ac00c89ab16c62eec78b904d02a50a4e03286d503260a4c8f38357040a19241e38b8d16ba185c5d043c780ca) (q (ReplayFast.packedGroup 6 0x44362455180224b122a6c0110e0d13c600884f086ef00441bb40df8022037a29fc0110e6114b6008888e8607004418145238022302228dc01118ed142600887a689eb004427a45018022179a263c011202d130e0088550897b00442b144b3802235ea256c0112179128e0089088894300446ac44858022447a23ac01123bd11ce008897088d7004431c446580224542225c011282510960089470881b00445ea43f980224fc21f8c01112650fbe008915a87c7004440e43c3802211921dac01123950e3e00886d686f3004486c436f802241aa189c01120b10bee008903885270044342424b80223ce209fc0110b9900960088024803f231c694401586a2007c007813f002a05c4004802106de2bb45648aef15e219c41c787610e8216549c987431496054c49c89350a96154c45788e915b61dd40488cff0c362b8488484c715c9007e00a80090042007c00c8d9500120084a04907514da2b4c55f8acf095a2bba09fc011027e092c1a683db002a003c1498d41258e27da149c01515de054c1a6880284970ed41ed801515e104fe1a6813f002a0a4c0a9413f802200242ad83db002a0d3400782fb027e05fc78b89f682ff002401083e7073504fe008855b00120bec00783db00422dbc054881b1fd631dc00a834d13ed030e2dc9526802b002400a8211018602a41258fc704b1030e00a821100124e7c0088015001e092c1088009004202a40618c5f02fe024483584fd0b3e08243ae81d3027e4c346d94209841237c43f18e9282ff030c00480210a2e05fc104c20904d609c475842099c0e09bc6ec417f80120054471834d04223e1c0918fa70a2e02a41258009004204fc2ae84e12256118209fc211071a1d72061cfdd002b0d3412582110012008497b8c4d02660f0c0618fa707de145c1f1813f24861a7c0b4801f0c82082410681d3281200546278771061615246e7817f062635c209fc21100124bdc125802102660f0c62680c307de145c595834d0922123409f921d1062117c3ae8379207d0fbe008800f069a092c108800900fa167c9b184fd132605a21f1cb2b044a088428b83c784c233b2061c00904224bdc125813301860f0e7d58fc90c921074248848d2759030e108800925ee00842e2824b1656238c986838d01850eee0088992876f0aa4105413f986604fa125c34d04950ed60048021074f0e4c01b439d9bee38341378dde86bf38646e84335802205f447c424b8422002497b821104960fa400480210cfe0cd461090ae866b0024010867f01524e647ee8259056226ea125c211001200843f983e70496235c19a93b11bf50cd67ee80110e121c4c1f3824b0fe6003c1ed82110012008462682bf0586046ca9e805f0a2e16ec2de91ab0a120c243cd89930926121427e8589024e0c5c1c98b84849708440048021020a0e741d3809106661c4c38b943f0e12333419a85c504364f4c9808217261a36f46a28ddd06be092a199c009066600821d3c00911c64e641d2c71302650e766348c331176048c38b8132824b001c54740b981720024003812487230e74a968a9687172f0c5e484c317ad0e069ee8a1686fb327c8798c3a86e3165c9518518832b30ac0ca4363800e2f0a195c68f0041003e007844684ff1db40e581cf079e05b41a4413384fe04ca007c1cd039200240108b6f0b72171c1b186a10922266c2e592a3001e0caa1b1c363001200840e681c907ce19fa1b1c9ab133600240108379039a07240e78b6f06c639746e0831911b639ba1b1c1cd03920dc41b18dd304be37aa1b8c1c9039e4952007d559040a003a0adc76502b509ce2d892b0840f15d46d4413f840e230c02f93d716de123409140c38122023c7a4875d0c922caa011cfd31f6a1cbc3e1401f803e2e041ed806a803f001c5b580090042030c5b88091003e008a099cb6f0041007e00480210fe2007c06440c382662e0c31184290dd2002401080230b36030a099cb790992001c5b58009004219cc099940920ea2d8c599827316b904ce0038b6b001200845c186230aa62e1c3af8351216a0b7c56440c3800e2dac00480210fe250247fc92f116c64b9c1bf8e6880a300240108023806e007e1bf8b6280330e3401b4011803200442cc85a90266002401089af06fe00da008c5a9001200641f7801100464c2486a859708d500662d48009004200644ec839313aa054c4cf813f00a100664ea800700320dc470d80198022007c2d480090186002400c83f10f1e4c221b8c19712c10b861388de081bb03747b58e5b04d23af213ac27b209109363d98752848f066c516420388de197424a41d583aa29c459f83a9167107560ea83a51759075654683a71509008601081d5035a28fc0038b1704060d345844203964e2c945809237162107560038b17164a2c0410190750fe22c2458893af209a0bf423981d48407080c5804021800e2c5c010824716122c0483a8202848f09340108b01164e001c58b8b09164a29a43a08b111646429449a88e929ba09d2010cb25048e2c9c0038b1706520934580874114de0f2493d8b11060e13448528021126a1fcc47482e129ba2c8a126cb2710ce2c02123c007162e2c045378d9504074ebc01b41d5800e054c58b415183aa07c206ecf6b04c209bc7404089800e2f1a03dcb6b06f62e9a03bc0071575019e033927d0ede05942ad84f7069a) (ReplayFast.packedGroup 6 0x3aaa447c8971142223c67748a184da09bc67948979a3633dc1358d2c912709c46eb488f84e234523a9cd410ea517ce2f785f29117029402f80249087013442184a685cb336c66c858885c70b8c1728a16910302ec1f1478390c21e0a3cdc83d1bcd1cbe397879a8487169c121487f869e1f4a42dc70922c61fea1c8c009063907560ea800707211b662ad8752857f0ce419b82be85871b6416143498eda0d22265ca17099603221c5c00707151b9e0038bc8879b001c1e646d986760b022dcc141004914a6ac985288a4700545184077801201da25ec66504b10dae1b584bd1d3e098473a44bd84de16e21b5cee11cc6098c74641ff83e2059c1b580c90dce1b6429181ff0ffe12f2291c6d903e2059c0e481dd0ffe148a36cc0bf03e21e442cd86d910b61df43e1485b83e21e442cd83d101d23cfc0e485a70bde0a4c29184fb0f6640cc183881d8e925122373c1f106d655c43738358897b0f440e484bd0bd2198c74d8c8f1e091b9eaf7836b83e20dac3ee885a86d707c41b58167103a032446a82cd1d3616fe2df92fc86d71b9c0b3836b0cc6046c018436b82ce1b9c1b586130c5e00c434e80be90b707242ce46e782ce1ffa331c007174e0e0c5ed436b91aa001c1988ba707060dac6b341ff8bde216a0f8c07b037f00240df859e82a307fc0a886f903e101ee003807b006d0fbe2dd846f07dd059e05f80b709c607240b3803f090a06940d186690b9223c20d2c4e3016e0692330c7fb0e3d17ce2f4871c834b0d0c2f9416782ce124c0d24331800e2f6a0b3c0bf034a15dc27186bb00c616cc2f481670e39069605f81a506620034330818d09fa03ac07484e30392169c2e481e3040616c42f4871d0e461b9c1f146618bde078c2b443318392038c1dd41a598c2069427182350e39069663086610cc6161405f816781d603a407181c906620eec35d81670b620694373c7dd0dcd198e27180bf0d8a1252330c0e30cc61984437c5a724f207241dd486b86fe2ef210ec5d5086a08722cac40d0e350dde1e5837684bb09742ca485d84ba4e9242dc25d1f4903be12e80ee81870974061406384ba4bda010c25d00c50046008802086630974198425584ba0952196c25d065903060608020909b233c010400980120082420c25d22d103b612e80ec906b09745b6482d84ba429a06fc0df0041101e12e84068a7f14fc010418b84ba062a00ec25d0039031e12e80c6904f097447f481d927a008240dc25d22a5200e12e903485ab097416a416b82d6008234dc25d0d351f9e8c280208fc7297c01047df84ba555a3e4c25d22591ec612e8f488f5b097440d47a784ba28e23d2c25d27ad1e8612e93b88f0f0974869416984ba05a2353c25d0d4d1e1612e8fe68efb097482f477984ba3d9a3bbc25d23191dc612e8f148edf097484c45ff84ba17fa3b4c25d1dc91d2612e92e88e8f09746bc474384ba4e6239ac25d18351cc612e88be8e4309747c3470b84ba2452383c25d13991b8612e94628dbf097446b46d7a3120082362c25d1fa11afe12e8a088d7709747ca46a384ba562a350c25d2b051a7e12e959c81670974059469984ba489234bc25d22611a56a6880208d230974a1e468f84ba50fa343c25d24851a1612e9438884b109401043f987f20082338c25d27ed195612e8fc88c8709749b641e184ba078231cc25d25c9188612e8c568c3309748d2461784ba4b4a30ac25d244d184612e8c468bcf097485545e584ba40da2e6c25d1fd5172e12e8d028b9309747b445c784ba345a125c24b00411716343802084fb09f401041db83b600820f3c25d03cd09de13b802084f709ec01045c184ba3d0a127c24f004116fe12e8f3a83c709740f1425384ba094a2b4c6910041152e12e869e81970974065425984ba096212bc25d04ad102634a802083bb077401040b5816a008205dc0bb00410f065b28020864f1a5c010424382da442a05fc0bf00410326476800901922ee40108c1107260f045308409173e2e0409a8c0f04861d0449a886f06960c9c5764409819230441e08a611772303c268874117010f064768137802a152c0ce40c991da04dc2b480c9182623b40048021078225ec5dc8b9f06fe102209bcaa90c1200542a540c9826e23b400480210fe250245dc8b53047e0024010837f0192062c7384595a8360afa09bc8ed001200845c0838d0b3600dc3f881368ad323b4004802117020e349798036826f00240108137019200e49fd454b835e28920cecaa9177206744768009177200542d3901d07924bcc6078587069a30445cf85950ec22e04938907d180e152c16a4529a2c60f3c0b095ef24f606a40758f3d1f660d3ca1644ff898215a42948a5c87fb35cc01241d1828e0744130825f18a9074664b8265189d058e0b180a9026506fe11a8233044e0d4440481a10696170412e8fd10d4613fc2df83e707fa07442e28e4d00321fcc0df8a4717462e3409a82430e8250c20dfc76105fa29345de81bf17710ff67418ec11d86347c7158ec707fa0a2c70088968b8b16fc3f880188b830e340d045bf871a03222deca330c4a18222dcc2691ca116a62dc85a91d6116e6130826f1cfd16ae55280150fc116a61348e548b3f002497b459d817a0f8a2bacf7f1059159e00488d725ee0cca0dbcef51bde09b47484011802206da2b1c01120f5030600880c08aab))) (q (ReplayFast.packedGroup 6 0xb761a6830680a7002400c832d00820f9c479880902a604cc0298985069a1da2029c00903a60d7c1ce82dd0e8a289a00cc3e7002a20dc00c927b0ace0d2c18340198012006400487f10fe6014c07795290c1120de00a81a10ace28c241ac03f07c61862319cbe10c661be43778f0c8c6718cc785482184b61b9491e48058ca215821c3c38704751f860ff957503e11f16310871c88db2d245a2846d174d1ec604787b08f7f013421a802d043a01d41668e01101518ce3798f0e88df137c23743db87b60e5a237c55908de100431995688b73188c2a98d968287050c2dc4349879e0d223a3c3130fd91cee276962f09dd1cc60038a168e53001c5ec434982da0d22378c2cb17011afe35f826d04de37d231cc2b10c711afe780826b1c1504a609480151f7d07d619481f4879b0f342c840678e9a1d2c033813e88eb11d41a146bb801e3ef49bd469ba21e0c7218ace8d062a3a1218cc31919e633e418a8cf086330c64690831f1a3d0c6618883191a6119de69c88fb1a6d19ae0e481cd02651966246854a8bcb08a49b14241865a090407b41b7836e224c137826b1c0512b63e187bf095a1ff204bd381012d15fe01c92868ae3358c23d8d5c8a7700fc4204531861617aa27cc547106d130e2ae9136893b0bec33583130fc9125677d8afb1dd9118605480ca88bb00fc0f34411918e0dfe332865902650df602b802486db13a438f43218ba218043594147828e011c2fe814708220b961198f7c83cb0a1c6db810900961cec4294147a5de0db429d8531028e002403186bb0bd2118404980f6828f00fc29d8531028e17f42304147846614ec2988c7f08b604841b6803f01ee54dc0a381c924ce3184214858109fa524c0f285b106420b949b1937909860c72172cc6129260b9401f81e50b9e15fc2b887c306fe13dc24a43218afe15c43e184f71876325c65295e506fa1172172c57f0ae21f0c2c084f7197230fc66e8cd105ca0c8427c437f99c21be41bf8c34892b001c5b4445d99560c845bf437f8ca216042b88db710aa201433b872905ca086cafb436d839213dc27e853b0a621174270837f007e31843be80630d7617a42309455012a00940a580a9028e12540a9836c892b2d84131837c86ff072427b84fd01821d6c004837e88bb15f429d85710a62125422e845b0c8609f21bfc5810afe15f429e8571228a1f4c0d180e310dd0db62c0853d063a45140d1874727da029440d4367851e2082029c053002a4e221abc37f0765079e0f3800881df28cc3a09388802f002400b803501ee062c3d380ef02ff31841f383e3003503be00480170316246a00bc009002e0d9c07792a3002e002407b8c6102fe00f43e482752a8e19fc004417f802e0d9c00480ef18c21eb434d401798c2002407b80150a96005c40485e50b32511c9bb92450f66127200bcfdd001231840bf80f7002e04740048b2b002a0d5c99088fe82ff19540044017801205a47d580090a9603dc0bf836d07d231843d98123243a03ac902801682ff31840bf436d8012318407b81230f92010422f836d1fba20c2350c31714611a6e16586979f660c5a1e3c8af04d60f1a2f5c317059509961f3927a84bf097c13285eb02ea0f1e1e38cee84bf196c12f81752779097e9e2825f1a19196e6ba817519e509961358265252917ae6b882611add006e2f587f30266006c3d983968bd704cc00d85eb0f6600240e88c4d0186152c41a865d0cb61a5c34995db0d7d1a5e099801b0f66196c00a80090a961234418873116561a6c304465b801204cc00d87b30a96123441886970cb620d415f873103a231343c286a10d7e30f43498b2b0d364852350c0090f66152c24882bf199e1afa34dc6fd0de2372c3508e968cbb0afc32e869b248a1ebc7e146a184ca377200dc01710e2005c004813301ee12443b7820525a21a8400d45238f5e1f7a00bc0170a450afe3db84930a9504be9bb801b8012054c20993e30f8a097c09740178012313409982bf002e17fc3d787e0802f04cc00482bf0f5a006c00a81d1189a0c5c61681491f86005c3f0c065072d0afe00a8fbf062e00547df8133001224049bb88090fc2074c1af82df058e4bd430495b50e120afa480c7b7092603bc7d948ff8b7a1f8247cd27b0aa20f0a479d1fb0a3123b626689f08d430e3497142538d46162209bc1371ad902ce05986a11f6e094a14bc2971d19235e1358dc28d1f02a441643a7891a03da165c2cb25c2235a199c0090d1e0cca165c06b0012235c08283a72ac22ccc94882cb02c22d8c3bb92e706fe393a1d3c06b00121fcc3fa83a691af235c03548dbaac63a6a46bc8d714090e9e1d38b8491af0f6c1cb80151ce628c2467c6bb0cfd11be20090291ffa14443a5846f027d022e04583e29143072c45043ef8b660fba294c7910a511ee601f87b88403167c10048c7a63a04ca10ec02d0439222e0e5888a85671c3c15946df8dbe0022461c03f04fa124406546b384c61aca2b0c21b0ac114fe204853e81630ac405848bf847224da2ffc4fd0bfd22ee02f81229163010448348afa78a33ba454c147115209841348ca49153325c1318cbc8ef31de409948a1905e222a3cfc79f189e31741378c548f3f1e7c135827119491e7e65e826d192d1ca66378c710f3e31aa172c57f0afa0b9457e8cb889633d7439484b0912f537c1aa48939126) (q (ReplayFast.packedGroup 6 0x7d47c2802b1a5a023c251811b069907d61b08efb026602a474a81d30316032c0fa8d2d047601046b185cb1dda0dc62b68f0086c304cc6f98e950422074c37481050c7618fc8b78eed0bc200cc7c2818b1a5a07d46b18f050e1a1c647808ef5052a10c417cc2f726824c1a0face950422074c374810506c20be4432883d03ea37cc0e192c11dda34b41928efb0c7e41da0fac3611d2a1ba4082821105f22194400880f03ea074c8bb41f584220d2c0e98133258204746968ef5046a3bec5868171044e0d540fa8e3a86c3074c1b08133007e1f221b0ce950422074c37481050c423c0439a8e3b12a2062c69643578e6a38ea0e9c1d306960f320e9c35703a602fc27181330e0e048a0e9c36106ae02fc6f9834b11a6074c1654361817e023c03f866b07761dc41a6c34306990d5e0b3835706990d7e71d828f077e129a1abc0bf02e211e408286c50f62018c7768d2d0422227c077434d8fa60d2e00a8f048623375c1888e86866f31340e88784866702a40538c4d03a23f0a186c0150ffd0b7632f885c84ab16649be853304aa3132164cdd304c2235a163c50b0a5e2d1c1638ad684e3188409142538ffe19fa126c9531aa107ee435800881df1e84749803f0f42318477d826301de39a20f2c2271c7504a630083a30c59005e09980f70ede07ec054881b120e17ac0208743002e23c418e88bd03c9005e054879f18be206c2f580f70916005c2c38128802f122c0548016844727fc507839914250816707826b1d7907ee196813301520054006803d0bd60fa419b81e58616170c12c41bf9e5220b20a6c0a303c905160a282050299068601a80a506f9057693d80fa826f05747ea412d8522066c1f08a7281df02a433840db808617f2036c48900821a1200dc00717262f741d7858c8033066c54940178b8e094a00ac0090036006434783e7003200d4036801b002e19ac1f1801481b3036400280da802b167c00485ab0152005416e85bd04123f1c12c406d8032005c00481a1046608e4104806d01de04840db838d02a503be00c8017046600d4196800880db006400b8233006a00241968019002e00d41a883e70cd60f8c0fd4019826e0054096806d0012005c0df88090342006402980ef0b32058a00cc009003606fc2e3801900da0684404861b026e04b400b80a918be088c3fa86a326fa21740c88c2d074230f43d642238e6600540048a3327121dd449090052a4a07ee16e86088033088c09b812d00da006c00b81bf29be068411d83e703f6002400c8dfb002a02a433586a310ba170c12680530d4203bc2aa85cc849b514c3f893b084831d2c3a6813e8447006c0df8332826f04b428e806c825b01b400d8017037e02a4335800906660f142a685c7101200f402088f309e203dc25e885d0b2e30f4213945318a20902036c01b002e06fc004888f003219ac1268333078a153436f8027007a010403685eb062e014c47986f110ba19347e3822304122bbc4f5896b158e174c311861d0226162c39b8dd50ce6237a036c01b01520024351824d003606fc00b80a9066619ac2a68041007a00242e386df0f3e317c44784bd10ba109c2e180f7025a15dc120806d199e4a0a036c00918be261403687f5044604da036d44f24c600243fa944f05aa26142ac806c84cb1f14091424d837e093400d800904ca0054054801904e2206c18b92e284e3006c00b80a9002a00245528137120e03dc2d686251a8222d41044265802a02a400c80090fea206c48380f70ea617aa126c5ab002e06fc004888f049a09c41118608849b006c42e800884470b7c1bf8fc70412088c6ed86eb1bb9080e3328f8a83e3394c1348e9082ff09bc1348d7e825f09846894101814a186407180248187360c1308d8a80e301c437d810080e33bcc37c8e9080a33a5477d86f31e0100761c980088037005c0df8132802f3f7400d8051002a3f7400b849300e200240b0801d07ce31841a8830d007a3504046824d0bd604bc18b875d0c922c6a028c2710186014406440c3869609c47ee8017091a01c400487f10792030c6308203106101461a585a704e23f7400b848d092600243fb87af0f66014427b937720520d343c2803d03e213c4418817f207e276c164898e80a31ecc1a5805104ca54ca028c07103e20c5c028434d8b4e124c24884f726ee409c3c285350f1d0d2e7ee801b98c2006a101c59d07660d5c186803d006a097c1018a3a861b18641e142dd8fe60f6a138c7f50fe60e5a0e7c05f28e501c60048019002e01c430b8691256e2022038c6150e561eccab386c506e1006600c80710f664a92038c0190e56073c004813318be1e7c05480710b8e2174351830d0259054e37b86fd1d2901c600c80090e561eb47d9406d86c201b4038412d8b6616241f785970e9d006600c8153025a005c2cb8fc126ed054e00c81531fba006a0a9c12d07ce49eca9988090012006400b81cf0b3a031c881849102a6261413881370e260d5c28b427180120b7c1ab93e2840704544ef412d8032005c24980191fba005c2468491025a0024626801b03a2080c80e8fc30f5e1cba096c12d05b906562bb874880a7014ca3541298b8e065442e4053873a09c41368e98803304cc0548009003204a440d40198012006419680f700a64b8c43883511a8216b42d581530e8a074c1ce4053801200643b780532522) (ReplayFast.packedGroup 6 0x4d444248819108a213c0278e95052a04140968e6b01463f5406b849b1dea08d417c41e580be074c00c822f00a1074e01980d51ac63a5400c8f01052a00a40e98efb00a22b04110821b044a37cc71d8d2d0c5e00e42d881e683a700cc06a8d631d2a006478082950052079471d81f51a5a091c1098df30bd200e40e981e783ce1cb2123c1f51a5a00cc06a8d631d2a0064780829500522b04101c6f506b907d606a8d6300663a5400c8f01052a00a410c8f05002a0b1c03b41e5806603546b18e9500323c0414a80290c1a082c7c8937910b2004c2d98d2d1be604cc12b821f00ed00ce00c8f011d2a19ac06a8d63006637cc099805f0dea014477a8f0502420054696821f03ca07d471d82a91dc20f840cd8a6b2bde47141e141f583ca00cc6f980191e023a5402f86f51dea0484696802b043e0144014810511b2210a0f2c0331be6006402f80511e023a5437a8ef521763bb40908d2d0056087c06a8d63026600a4082822f1c764d44421884508520e8441d885d038500ce06a8e95003200cc71d82c1025a086410d8d2d18fe3bea0e9c6f528f23bd2096c019025a014411a81c783c209da096ce9501aa358c00c8f0126a23dfc4308105052a001c17b403380323c0474a80d51ac600a40198efb00a204b410882251a5a048477a8f05093600540e39119295a001c5e541c780b603546b18029197a32fc0ce818102f6066c0fa948a825b006401980511df603546b18e951e0204b40e381d31a5a15b477682270b91074e014812104523bd456e85c9085e3bb20e3c019006601440968efb1e023a5406a8d63005252b411385c915ce3bb424d856d1dea0484696412d80323c0474a80d51ac6041413b93491cd500ce0148858803300a40198e3b038e216477d81c7006638ec3098e9501aa358c014812d024217943178ef51e0a57bc15b86fd002a3b841f08018825b071c0198e3b007e03546b18e950cd634b4112812d056e3b841e183e103363c1400a822714d504b674a81c7005200cc71d81d31cd634b406a812303ca00fc3358d630dc63c1400a87dd1dc20f0c09641e5844a03546b1804b01460a1c082849709b6135c06b8f71102e3bb4407802d1105074e156888c838f00cc71d8267026500ce74a80d51ac6071c0e981e51be604cc05f8203253a00ac0198d2d26363bb2101c3e11e0a3b84158820283cb074c0e380d51ac63a5401481e51a5a048c10c90bb04ee3bb4735802d11ee202c9838429046a232a0f2c1c7005208dc42341d3838e1e84099837f10b9071e06a8d631d2a0a340278efb158a212440c810503a639ac05180d7092e086c3008a2d026600fc7bf8861102221144278029048e3b840f281211a5a3c143ee82f9017e0bbc0e381b50c9a01e436e85b106990be60908d2d1d2a3bec10d81050f7e0d820f2ce95005207920e9ce951df600a40e98d2d0242079677a86fd0191074e03486651d2a03546b18ac5108a20ec09180a903a60f8477082b104ae22341928df283a702a406a8d63158a3dfc430821b051a041417787bf1dda12241cb40d5823a03520a9c219009a0a3c19740d59dea017c0a98efb1d2a1bd478086071e0a005433580291ede3b841f08bd901ce2a4407583e3233202ec41a813280bf0324014ce9503a634b41ce8eed06e23bd4218805f005a00a40f281050732358c06a83771e090356696804b1dda3bd4218802d0dd23bec22f871d044a4d849838281056e0ab4367880b1dc239ac56f881501460be41d480d486ef012c374870d1e02126c1bb930710262304267439986e200a40f282b90e3a4dc421d813286e30e7477681d31a5a079427282831df610d474a822515b5017e1ce8eed03a634b4014805f1ac60e641418f051df61c441b88e94873b074c696839d1df63a5411281e51e0a0054469439d8052079465e8cbf073a113c22083a3067e4e0a1d1c2830733074c45d802886ef087c6f987a104ee42cc73541d38242074a0fac33b1dc1074e014805b03ca07d438e8c6d05024da43068ef51e023a540e986e9020a046c6b1849b06ee0b0c1db8ee107c2066c17a922d01b10dde321839883eb3a54014805b0396079415c93612716358c15b82ad1dc204cc01f837703be066c1f08009152100a60f281d30dd2041471d80291a5a07d4776931b1df63a54090871d0236358c99793c30b920f8409986391dc107d671d81f51df600a46968e950746046c6b143a38436175430080291a5a1ba4562884b11c218b4217835d82423bd20face3b005234b40e986e9020a07d46f98e950266084c08d8d6303160a349af81c283eb38ec0148c7f1a5900a601482191d2900a60f281d30dd2041401481f508520d747768f71073a3bec21b8ef51d2a04cc8b7811d0b66358c42e932e873b074c83b435d8dd2041410e84311df60a0c77a4029805a00ac0148eed1be6366c2fa947c83eb01340f286e9020a01d440988e103ea3bec10e835d1dda3df46f941f5820a3c143868f0110863a520f2c1e5000e07d2116c22d1c750e660c58132872f0104065437d87c23b82141c7191e09079674a86e9020a079413b8e6b046634b41088235044e3bec71d8601009a0a0c99541e583ca08cc69642f9850e0be20f2c2350dd204140f28efb043a0d863628eec869b10a421a840f1dd907d674a866b04221ba40828df3026602a41b08efb0bae))))) (q (q (q (ReplayFast.packedGroup 6 0x3b847358285095611e4335802b092a34b40ae81a0805700a40018f011d2a134c0898d2c80531ea474a4027821a358a002c9b91dd9000e013800300563a52001c005000600cc01486a50e3a08ac0f0402b80663bd437a800500b200a400c822713e5001600280030052006401f8618800b00146968e3b00663bd474a86f5000601646b18f2b0ca6035c73540059c7600141198028804f3a5401987a8800b3a5414780331dea1bd40018059005200642e48eed000a044408b8d631a5a209c29d93d303c2173c23c842902523bea002c0290006172477680331dea3a5437a80590d4a00644f9871d0be6190c0f18d2d004e10c4421400380523a540198ef50dea016435280031a5a001438e8233001223ba002c029046e00aa001c0291d2a09dc735828900663bd437a8059022e4ccc1798003000a2194430880f0aea01d471d84370c0a3bea019c34b006634b474a80590032044c3f58059006634b474a811300521a9411a82271df6014471d828f094e08747bf8eed10c21b141794033869600a411980971c7600cc02b8e9500be39ac1448653005200e402c86a50032047c2b58429089a3bec0288eed0baa04a42b084790a75025e65e8cbf090100ce02f8cbd197e00cc6b18e951cd60a24329805900521a9400c81e90c060b047ce8233012d017e0148277005208cc02f40978cae27a202fce9500be04343b88d6280bf016400c87ea80b308440148e9500b202646964059805200fc74a805f1ac608440e486a500320164322809f1c76086c77d81c708ae025c77a84b1140101660148019128e06041088019005200fc02c8e9500be1a9465e8cbf1cd6026c77d821b1c76016c63e82c32915026e0be8d9b0302084400c8029007e0164a158f0300be358c65e8cbf0bd2078445f8fd51bc643c44288eed0852177202fc02900be34b474a82110133089421d8efa80bf00a41088e95014a07240d0805f00563bea02fc019042200e4a28815f00ae026c2ae8cbd197e086c71d93a3291649ec19f841b01f500ae21d80299be600a4015805f013234b402b8211197a32fc2b58efb042e00ca04cc21f1d29017e0998e950cd600ac0148019197a32fc0568009025a017c71d8099034234b408987308133073c93d80cd0132439c24594a080bf04b4056802900be34b406a915480bf3a540158df3094e3f2c02f40d5815a04b4014866b1d2a035477080a5026600ac00c8cbd197e0264245927481ab0e541f080d51a5a068493d9154825b02b40998e950cd600ac0148df30d4a0a0415582af1c763b841f080d51a5a068493d812d108a3dfc41d886103860bc477690bb00a104b600c8e9507c204b406a8d2d00121a943d18001035e29ac11c8efb00a23ee4888412d80120bbc4f28a0d10ca0eb440085de81ab044c0aa40ad805204cc74a8019015a0aac1578e3b1dc20f843b88d2d02262544782801505c502b601480a38d3e04ca04cc0ad033e053a015c6a5005200ac69680a31dea3a5409986f501aa1c74096822d00523bd40158d2d0d4a028c74a86f50266035438e812d1be63bec01a8019051e04e404c8429065a148209cc01906a20464152412d803204644f940d59dea006411c81c51c760a3c08c8f0513d20054157837d13d9028e6f98e95026608841098efb038a38ea015ce95014600a40998357014600a46f9821f1dea045c0158019108610c477680410c31028e0998df3043e3bd437a811701aa3bec1af80091dea045c05140d5843e18aa051c0190146285a014cdf31ac63a540998295005234b410f80d51dea126c37a80d70a3e2194430883d11ce48ac99a40d79d2a3bd437a8d630152035c71d8f2b0c9a096206bce951dea1bd46b1849b02121a9400c80d7296203da06bca1f273627ba06acd631d2a00a469681091be6087c015804b01aa05c40a980731c76203441d80d700bd03566b18e95005234b40848df3043e00ac0258133015200644ef80d500da3bb42f0856d1df6035c71d87a31086076442284291132206c77680191b3604e41ff84791e0a1c6427740d79d2a358c0148d2d003204cc0368eed0ada3bec0848df3043e08bc06b828313e5035e00c86e906961c2a06ace950212087c02582950d4a017c41c883b1efe218c3d1851f05de38ec02880a39d2a0f8439c8ee080bf0c940e18efb21763bb2014cdf31d2a017c02d8e3b042601243d18845107600a401a81330152006406a405f8052017c3748035026602a46b18e95052a19ac6f98019004a028c77d8221160e3bb43b781d2814708e42b5402982663a546b186a500323bd4088849b014652c41a58028814702a400c927480bf04cc0548e951ac61a9400c805f1dea044424d86f5143e52c493a405f806a3a54352805f01ae08c402880a3001204b20e9c789038504b66b18019021a0a9206bc05f042200d409980a91d2a358c6f980191c76013c06b405f806a04cc0548e951ac637cc00c805f1c76013c10980d78f46211441d80d58146070c5838eec81470064196405f9d2a358c6f986a5003219d477d805104421d8a019c4811c7500a60038a14803303546b18029020a3a5400c8f010066074c10881e51c764d44422883b014637cc09980d71a5a08ec01588430852017c05486f51dea42ec77683a104ae070a06bc0191e023a54101805e8147074c10880d51ac6006478081e51c76) (ReplayFast.packedGroup 6 0xa341438e41119a39c2014ce9b0d9a1b3c15c80ff0f9a39046998029079e229c738811301ca27a2014c6cf1dce0a2c55f400d8d9a1b1c36780010e221f7400682b90f9a4e7455f8cfd13e2009c33e8058804f0a5c70e400d8fd6042c9ce862f110e2afa000c0270822000c3e3800d005e00ac01987f3004e00a4374804f0bb601446b28d5119ce193c10f8001266a352441c88e700be27a435c810b0bf61c646b0405f80be041c0f989ec80bf3b4c2fb4051801a009c017802b00661fcc02780511a5e3a5c10f810913e10146001800d004e00bc01580330fe61f1c02785db005204cc374864f00be1c7428b8075266a1b4441c883b08f2239c431851f00a23a4c21485fb0eae13a203acd15052a006202fc719021602a44f88173272221f43b68820809f37446a38cf31bea042414a89e913fa145c0b981b127223b4c4f140339bf200ac699802f1ace009c00680291d36087c03b8295051a0a447838e4122d63b9a015c027001a017c019802b005e009c7208db31a9238741108e390e1a1c640278e3d140238da019c027005600bc006803300be352470e8019052a38f402fcfed118d00ae0178027001a1f1c374800300be00a40198075000200ac74b828d003304344f440019aca3544327860300320a3c00040759a8e00ac6fa405f807201d4386803900ea1c64013802903d200bc3e386e90006013c04b8dd1190e3a5c74885db00be11e423d931b1d1d025e1098d471bea28046f74075830a3a6a027c027005200d40179097109900e69868e93042637c2017c02f004e003409980a5012e05cc9b88516805f009c2088027026600e40278171014a00a400687c70dd2000c04b802f00ea03fca3984970092026474b8d2f0226232204cc64f0c06006435b8d15138a241203ac133004e0dd48b1800d005200241a94039809e05c40528027005204cc006800300ea00e404bc7cd27a61b0c12d40758d9a0ae43e691811c8238746d98d0100921c444648059822e38da027c027026600341cf804f006600e601c8c6908aa0dd48b140399c3a00e4680404f801a0e7c01380290012000c01785db0066013c74b8d1516ce0852027c0391a5e0a3c4c44039822627c2019c027082100be3e386e91bf23744679804d003237d43ee8deb051601da00cc64f0031009e00687c70dd2000c14086cf0cd6009c02c803900ea00cc04b839f02e602640178dd11bea33cc3278366805f1ba404d8d2f19d2193c301802f009e1ae204dc009009a26fc41c8f7f16ce07ba04cc1730dd2390471e8e1d1b66340432789bf0da220e441d88e710c61af435c82f30ef6130438c8e3680671f1c16287d71d3637e472082130065025e09982af004e01642c380090d3501d6367813305560034013800900ea0d6476981b280eb04cc15580590b0e0aa40d58027072100e601e803880b31b3c013805880bf193c301867912061ae202cc0090cd6016401e88e480b300248a2866b007200d48ca88dd0fd900e600488e4804f04cc054800d0f3e1a8c8f3802711ba1b3c05486a3299e169416287ed0a6e151c063948a804f1b3c09980a90d46533c00b800d0b4a5714157909b0fda14dc16a944f04b900362d2800d0d9e04cc054802705560abc84d8039002e1a8c69287ed0a6e016431d82d50e9d01663b8823a807304cc15782ab0cd61b3c1278059047600e401a91f080b318ec2068746807304cc15580a90d9e1c7411d80fb09aa49d2013c00d02661b3c14082110f8e1ba40018027055200cc01c8e971aca38f435f80591dfa04349974059842218fc31d87191dee1ab423c847b22de3bba01cc2110dd2193c01c8d511a8e35241368603095e000635c8001009f1e6c48240398c9e0844374802b1c3a36cc13680391c6e1c643bd86b911ce1e0a01cc11109361b6c17940339e0e359c720802b809e2552013c00d0cd61b3c01385950fd1009e3f9800d0d9e009c3f68587034e0c72013c7f309f100362088029001204cc0548027005600cc38e8039063a3b4c12d85c300b2017c006803d0a61017e06283090bd60d0c0a240598912010442640519ba23a4c0958d1480731f341c34033826600a433580a900120c7412d864d0b8610348b1802b04221f1c3748003006611e41658309047208bc18c86d100723742019cf21184e0c1c2f5402b804e00cc31f802b0fde43341b6402b826602a40154033826602a438d87ef0057514c12d40298e8604ca013c027005204cc05486cd04b60c3c333887b096a150c21187e510421c6411d833b291900a609980a9212e49d2013c0a30266002405286cd06ea0c3c0139155039e03e411d871924161e62013c0a3026656c432685c30b760dd436684970dd203d48b1820f004e003401e8035061608ec2f580330d9a12ec38f87ef28a5009e32686cd0cd6125c10887c70dd2000c2a8884d031a11e4a85848f09aa1c7411c802b004e00a436880399b660d9c6fa403380561c6474d8f071a66149c720402b9a523bdc71b85271d2100a62758dd0804f34bc6808cf31a2a349c23d86aa80330a3c2574005802a1fe2001cf05002a001c0018019142d000e74a802700063c040148f050e220064255927709da11e4214802b1be604cc71182b308a6188424488b7000900ae0018f010056188413b402b805200640018f011e0a1c4493b84891c4638ec0528e95113a)) (q (ReplayFast.packedGroup 6 0x10e00480070d52054c5ec818517261d840aa80c9028a010c50b80f30d4a413c48f89271166192c4898b0281e700240038bd9030a2e4c3b0814502aa032449180090f220f443f6876702aa1aa402184ed000e285c0a28153082e028c0c28bd90192052c201927b001246fc079854717260c2c007806b09ea0bf49408ec503b6044c18840438012051400386a902a6105c0aa80a307a22f640c28b930ec203243c8957101d2293c93d919729a6055c24f85b9124e0e2435283f50c9629643f6882b0806166429b85470ed607e40348513110a13d40218896830b00240038bd9028a055406486230f2216941e7919b0d4a061435480a302a6105c0c88ad503ee49ec45e83490aee160468790d70cda1bfc48b890d08d222cc04484a50782033c40e419180121aa40a995ef142e42c4451909c830b00240aa919b000e2f640a280c90c46047c0c280a302a6105c5d88a170d4a0f3c13f816d03520f8c0678807059a02ea0c2c009000e06141e7816d01aa1e3450b41858012001c08f815523360f3c0b6814517b203243118529142e0e0416c8bb102a60d3c3248ea9095606a20bfc00902aa1e440a581451fde06142cc817f00d606f40038009172603245ec82fd0c463b5a0c2c0090e52001c004815502fe1e440a280c90c463bfc0c2908f0b7e0c9a0c2c00908160fac789417f8f224784a70415580120554394415d801e12820aac0092b26052c22385a10942001c5e8927116d5054e00486e6829f0024527414b801216320a2c00906c500060048fef22c61ffc42d80008273189c266843c825f0024469412d81d2048a095c7130e2a0332094ce911a2a10c47474127823a157a08fc00916890446004873c8203002456a806f0e3234ac3148bd881f7002419840f98012325c2d3946d08fa387207ac0391c3a08846d940e58e2e196206bc831165610dc1e387ba81ab002433740d39ae209bc6bb40cd9de234cc2188ef8818700248a240ad9a2a041474980030e3a3a5c272811d1ee23544747804b005a10d4056821100c502b6897850c8113002404440a380120e2a04fd3cd013700241ac40998012065a04bc009063901de0e481cd006501d600485be80cf0c54751406180121f4a02fc39b00c2019c02f8df880cf019ca3240619d36019c75e405f84da000a00ac015000636041318d86803b00740978d1a803b09a41378d0a802b05fc0614009802a0184004866b01ba21742d985bb0b86007402f917700ea0814033c26f05c100760308067003a01d600488db0695019e030800901ba21742d9845c80c33f7400a891b0011007600e81fa80bf0de4149908e80a32f643118bc2806700cc099868d00a10166246813280a3016402887fc80b30054019405180a21fc4019c67f006501463c8803302660ccc0e880510cfe1ecc03585a51f8606442ff8127062d01460998491006607442d287911f86123419990cd001e166c0c685bf00a20f3c8b18fef00d61ecc02c8529017a3efc1ad8101085a0c5ca248f3d03f90166035883102660cdc4168907062e4ddc19c817302da4514064834f011a23b417193e315b1014601981d1026616943c88fc30b7e063419990cd0b360c1c0288337105a01ac01887b3062d014601981d1026616943c88fc3031a003c2468333017a0404007812306de0d52027d27b0396222c1e1404980ce0d4a019c327026500be77c8e051d5d00a675382611ced009e75782611cf9007e3cb8c6480330de417d87fa801b001c5c988d507561632000c0010d9e223400c87dd0e221c343f9800d0d9a1b3c00086e9000600fc00f8e931d22174401488a10f9a009c70e86471a2900a67278e8d1d2208446a8829d107e042c1148e1d2bee1314a78401f80321f7438887f30d9e000c00f802f04c609341b580291ccd00be00f80190e221c3400680010dd2089c0178e691a9e38547338111265d00be443803f0422000c017803301a63522019c2331a0100be0178ef31ac2044447b8f74805f000c32885d10c0215843598f9d085211e46af86950ae1007e000803f00321c44386800d04221b3436786e9000622843e680331a0200bc68685d10c02098c32885610d6610a47d1801e80671b34367918100c200643868001007e228400680a5105e03fc3ee87d90e221fcc3f78779009200fc10886cf03921ba40ee9395059613ec296803306520d3ca4a8113009e15640288e391c6e38cc21b822280a319f47bb404f93be2884503814b298500ce18383550db2131a00cc00d0d9a1b1c367800103921ba40018e9b0032077417d82cb006639c40278d6701fe20bc3e68fef1a660394183811313f210ac767404f842236dc06988511a6620041148237093100ce367888c8033223406e400d8d9e000400680090fe64e7406e400d8d9a1b3c006801905721f34015c02b006608944194033805e0864720870d1c7100be699870d1a5500ae74d8e1d1a2a1c346254019801a1b1c367800100321c3438887dd005635447488e8d005e3874150810f107d00be36786c700563a346a8862f26c2042c009883f053a1b94727402b805600bc41f82cf142d00be10d810b021a18bc6a4402b9ac23bcc76f802982220a441f089fc8033003436386cf00023a6c6b3802b00323bfc3878ef9022220fa00cc225043634cc3178e40801b1b3c0068e9b0052359c00c802b8d9e) (q (ReplayFast.packedGroup 6 0xd0c1fe425781ce03c2118c6771a6908a6003823080a312ec2648050838308a40aa413f819204fcac981c084a739947338431085e343473486430749070604c819082bb010c0a580c9000e08b400781e30de203c43b092711f3e07040ae92ad029e03ec34185ae849f0264078418f8eda0f3c0fe850103fe24642c3818f1fde2084019830c847308e404d400d8c5216a2004c0090019012600480488033002400c401b8012006a126c00910fd091e0048252846f00242364235801212b2118c009142d08b60048b92824b0024092407b801201ea0ffc00903fd08a600484ca844b002446a42238012168210cc00905ad085e00483f6842b00241764205801211f2101c0091c2d07f6004919a83f700247b741f980122c3a0fac00926b1039e00480e683e700249ec41ef8012328a0f3c009144507960048f5283c700241a941dd80122b520edc0091369076600489b083ab00244d941d380122f320e7c00906b507360048b6a838b00243fe41c380120f620d5c00907a9069e0048b40834b0024548419f80120f4a0b1c00907ad04b60e581c90163238c11d812e80d712440d3857b0b0215dc24486c50266070c0b1806b01621c7403080b312ee16ec6f1812c80d7069c36280b10d8a069c0e18163035615dc2c3804108e604cc0cf812f0dd201ac08d872102e60e34378419f8b6e1dda058c133014e12f2035c6c5034e01ac2448163035615dc2c3804108e602c438e80091bf604cc2bd85810aee02cc4bb82b5058a16ec87640b1801204cc2c385850af616042bb80b107ae1c744bb85bb067a3f820b1c009034e070c36280a7091201040d5806b0b0e15dc0b187d3034a067c1f14163801204cc0208473011e0994091863f0c4249fc33083030ab6058c1b4919e8387069c05388b0837b00243fd406ba19a069c2bd85810aee06ac03585c9092204cc24480a70b8216ec360871d1bc64fac200944f002e02cc004812f0b0e4334a7e869d02e60d649c185b72a3106ae248866a80d743340de85b30b861a0436089950356010c03541ab837a1b043408995038600240d541c389c61e8438e406b81e21d44004831d00a6039c243874100d506f60d385c109221b1409941b381d201820d8c5a700c106ae021831c834f12440d381ab016e06c42e481b2836312440d885b30bea25da0d8c1ab092202dc0d381b103671a8c09941b1801212440d5866b016e069c244816703621c8c38e80190faa1b2c35183d903aa0daa0d8c66b0d46002431a801901b906ae362849100820cb20d3c491034e1e7c0a3c4f7028e3db20d3c4910906123c2c486c518bd065e00483ea832300242c8418580122f720bfc009222d05560048bc682a300248e4413f80122f6a09cc00900d5035e06b845f0289047e67f83f2811700241aa401f80120cac36794cd1f5e432c225924d003e1dac2b991e1027e093c24e4051a3420512021c00900a2010c0a5814500d603c42a9800701f62e4c3b082fe81070a3471e4065870a1c5c3dd40518012022c02180510daa0f3c032808329ea458c000885b0e221c3400184111de61f847b88eeb08f60222045c009028a010c028827f01e21b541e7861b0c5204bc032808329ea458c000885b0e22022c20887bb0fc23dc2078c0090e5101de36695f080a3001c004807717260514028811f0d52054c20b80a3008603245ec8761209e249c325840300d2198c39e407780a2047c02180092c45014603b80c9008603c400480c90ffe014408880f384723bfa078c145025e189c16986491d2503066a382a31b6501de36a80438012001c5ec818517261d840aa81450192248c00480070086047c0a2817f17b2055406485a50272285c5d8815301e201dc0e6830f01e615dc2c0818d031e02cc37284b52816234406040f38f22069c3ee914f281501de00480f1000e05540648043023e05fc5ec81450272285c5d881530702061431187910b4a01dc079866d09e6453c277940b096e15cc2be85350a8a108c21087c325121a4c73c8e47053235a2079c009000e05540648043023e2f640a28139142e0b641c0818517261d842a98623216901de00480f1000e05540648043023e2f640a28139142e2ec40a982d9070206145c987610aa6188c0c6818f29c616140a285530c46435c3998773124e244c38186a5096a502c4688077006600fc01240f180121e440aa800701922f640a286230086061400680f30272047c50b82d91762054c1c08191124e244c38186a50e0a19b40788197035656c41d08ca102a218cc0cf873a835719ac078813303b603142a8859b09fa063484141978d3e1de20c8c009019206440a24139800e010c08f818502aa04e40a98009028a03245ec86af0c46065c48f89271166244c8c792f901120b3405f4197801205140648bd903234a4c5c941398012001c5ec818517261d840a281550192413c00480070296010c0c2800d17b22e4c48f88750272293c907806a8273002407580f3028a05fc0038bd90aa60554064862302c2023ca9591b9035216143ee84b509722a1c25d84152152108c21c800f02860faa079c009000e010c08f8185029600345ec8b93028a154c0aa80c90c4604bc85f891f10ea106417e806a808700240038bd9030a2e4c3b081450aa6055406486230d52054c20b8043025e42fc1b98927149e192cab88139142d) (ReplayFast.packedGroup 6 0x34ac1908d0c810708ec01c407d871e12e202bc0570df61bb474b405780ae3a4202dc007034d015e3778ef6807300ac02d805d00ae04bc042809b0236048403e82250182020c386936100724e7444340838e3a3a5c6b28c6d01050306352871d0abe31b40e38c870182084c14a8d488147058412c409b810a00ac097805700b6017404d939d0146031488680df017e461c12e8711024e089206fc5c90f5a138c12e40c5805604bc08a805700ba026c0ef802b025e045402b805d0136028c042939d0cd6016c00180bf016a037c0a2869504ba047406240df89ca130a051c08500ae0174015812f01364e740f087e68137028c0994085825e00ac02e8057010a04cc04d80a38a2e1c640bd4085810a015c13b87e7010a09dc01580bf025e045402b866b00b60174001809b014604742728145018b03c407386291d2639a46b0814d1a55028e06f825d221a461a04dc05d0056015c335805b0242430c09b4085805604bc08a81df005604bc08a805d00ae04cc05480cb09c602140bd805d00ae04bc0158115026602a406584e3010a1c3403588f100b619ac3cf8c5f01da046c04d82c506de057c0c0833524320d14307409b8c1a45cc3074085826600e4203871c809f223c10484351bd900ae02d809702c2169c0158035025e08a402e80570cd6020493a804f0342499c9e9927b0aba137c042809b0e1a486422484510eb214b43e687db0a1206f4393917481373bcc08c8e92810b4f4c26f861b0e3a0aec15c87cd01ea3df458e404f82c204bc1148259010a05140278719014618a4078404f809e074c748404f8232043c6a8402b825e08a402d805d0056010401e804f02c2025a027c08d028a01bc07886291a561c640e5402b8452016c02e8097001e058404080c5120e0654015871900c500ae02e812f00ae145c027802b0e3a05ac2448145021a0b9c080404fa746013a040c013014a096202dc05b0185018e0cd820c80b7017402b812f0cd6045403180b500b6026c08e84e500c2010ca1584850102068a04dc0570cd604bc08a805d035e01841f1871d0fba018c05a848500b606f404d839f034650ac86b409b80560cec04d41af8876016a040d0d70379016e02e805b0e32020202dc12f022a018c05a80570cd6145c01c8061073e016c24282588103015c099812f022a018c05a866b02f602041f88238810304bc02b866b022a018c099817b073e02d404093eb00c2096caf78238810302040cec25900c105ee0b993710245045602e8057006a00fc28b817302661c649b8860a80c7015c08a80cb0152018c099416788c204ca08ac05d00ae030c05f80b7017a138c030806b11e2059c097866b026612140d187710e4205ca086cd151d1e045474884df0e32051421a8e9281473a4c0868d6080bb028c02e80570186025c007816102f6065405287d11f8e19240e281110aba1e440c1803d10363c848f883c10402231a0cac107045105ee0b0803502f60964042821482f700d405281a124ce4f4c93d844908b2079429640a380ba08a40bd812f04520bac051417b837229840d7819c80bb04bc02b80030192017407880e70c4a05ec695851700e23a4c08e82df1ac209dc0a68e6882f70484038405d80ba04de07880e703210176a41864900ba00d408d80910102262c12c405d887604bc02b805d0a72071408881730c1a16d47f1953d21ae068a02ec05d02c2262a02ec12f026e1f4402b813302e64dc402e81a9068e1f6c966413798aa309410f8c9680bb169c904816d2bde274a02bc057026d016621a8e8e80af0164061805700ba02fc09780c905be325c64c817b017e19a42f1865d0b0e0654019824682f7032409780a39d2618940784039807203d471c405d8cd2015c01a812b025e048402c817b0146018402e8343001e37bc1fc821300b638da051c1211d220176030800f068602d4090803507f21214040805d03465064051412b84ea032c15f854b189a07443d78f2880b300d402b80c900b2048404884a9044204bc0a2864901e204ac07382e90349088604882158086071202cc17b00ae19a41148097042a54ac6a895bf021e3f7402c8e9082f7015c334812f02f61dc49608327061905ee0bd8516841b3a4408a8d14839704a40cdc119022634a209bc669026e04bc0bdd38d02e504de334813680af19a4389819b00ae046c09bc517025d015e0cd80a50e2619a411481370232045464b8c991d26345401a839f00ae4f4c2ae812f01ea072c0bd948b18fa14248bf833e826f1c5c09b8e9083a704346af419b8e121c4c38b819b026f04dc097419b9d223a4c7ee8d51021e08a474b849b0dd2393c2af8f411212206412b80d8826f1c5c38987090cd2145c09b82211de6046413f8228826f1c4c334851700721c5c3848def1bea37c46d9811900b608a408d8d47052a066c16d827b026e37020cdc7090cd237d438b8def1a8e126c3898df103363f746e0419b9a8e08a43748f411212206406c80e7033637ac19d820d04a2074a13fc669025e00e4374811b024204141108efd1de6358471c849b00b609fc1418fdd16550a0e14a82f504f621849bf8e6884ff0a5416d83e104f63b7c734833b1faa194c10688550bf24832095ce911d2610bc747406582560192133c6ef0dd63a4a132cd2f1dde10d477e42619a0238d421a8e3884bb117c3dd814484b3)))) (q (q (ReplayFast.packedGroup 6 0x742cc9187006e014401a802f039212ec065800d028a024c048804b01020182006c59b005201cc00e9177002a16648c3803700a203c4119812f001a00e2028c4bb002e117c0a2917700b616a201bc02f0b36007400a8643097600da017c59b01ed00a6630801d802a12ec2cd8573005219ac09980f70f5a1e940c580a9004a005c091888f0082018c00e8431019205143c39231039d00a63db839a804f05142648088803b013c3108051011100562cd8007015a00540358007015a00542cd87b71df200bc01340158b3603dc2cc857702420474a9581a31006053c00a87b71fba104c00b80290cfe065c3d0928c802b005c2cd80730f6a014c8bb801d02ea0052029c017111e014c0ba8139063e034a017d177005d01ae03581b722ee02941378e7a815b166c09b80f6814b07c473d40a380ea005a04dc13f01e1021620f816f27ce022a041c3bd03860b22038c13304961ecc15f823480df04ac33f406d800e053a032c34300c1018e6ea826f1baa09ac6ff405b886e10bc69e82691a21012e2a285390b92190c22d403d8fda0712015cab5033d00660038218802f005c0158041092217b420980f70f4e032c13a80a7015600b400c8856805b152c0b4837904a9006600b802b0952124427280188057005c6308017005a00c402587b30056097424687ad0d0e04ac01e86970271016612687b90271015e19d81a88057005c7ee8017005a00c402587af057e00ac0e88c4d006605a4353825f298203c40738007029e43440c8404f811212fc0a9404b805a044201bc03f10ae032a016c02b002e01940a284e50332013c918825d270e017a015c22900c60e9c00b40198e2e00b200bc02b0452041c00b803f0056186200bc02b0452223c0898133002e172c74b8037005601b47478dd10152223c001881b0e6a361c6a8804b00320164104851711ea143200cc02b018e005c4478c5f0f3e00dc114860d003208440378641270605141a084448033005c117812e802f00dc015813300da02a400c814500b203dc40d848b002e015c8fc85c310b9015e66780c2802f005c28c93e302b100660b98037005604cc054866b01ee206c058812f09be30f431e86371d3600649418976806f00ac03182288033006402d830c8057000c0158037019201c402b8271010901ae0018e91036e098c8bb8e66806f00ac01b806b0106033402f804f0289020e015803700d6097401c9231010500de015803701361c7c38e863f0071026e04d8133005609c204dc0370056013c30885c8809f097491881e0805700ac27184e5006f00dc027807380be45dc06e403780823dc40b3402b806e032404d803100720844113802a806f00dc00180c90ce601cc051803709c200c410a80608147032c05480858f4204ca039c003007e02f401e888f14a6196c0ba826d1b0d00de08e80030cd600dc270855d0f4a1eb406480f10ce6039c09280a3007a146a01bc003006200e41088145010a00ac05284890192016401b85cb00e5029604281450006032404d91771ee201cc02c40858f420214099409b8266000c1048517006e1be42e5802b1d3502161d0885c8107013c0a280030252020c69486fb0191020e0018145025209b404d404f8dd2051401c8003009e138c12e81290e1a09b404187a119e5020e001826d028a021410881051dde37b41158e35000e2542027c1450006013c38c812904da098c1298083013702143d08dec810b10c43d081b6810709b48bb8cf2809f0514001825d00b21c441368085009d016e2cd87c2809b166c35187c2805b08a474d8d3300be042429d8d66805700ac08e8039047600b4026805b019101e63c887c280e7098c37c8e6880b700fc34880ef0df2000a026c02b0192325c64c802b023a00e411d802d007e013400180e5091a0afc291404d9d263454015811d007208ec01681050ce600dc026848903fe01847478171113d013601c823b023a45dc443805b03f60af2016c10504ee09f405f8003019200b47498e1d1c9e56ec6a8402d8df234ac71c8e691ac201343289331029a23dc0da880b00f201cc214802d1ee23baa01bc2671d2e1be477e402b8dd200dc388802b020a047427184e50072051411d8f7104c209943bd809b010634549968ce681371c4427284e3007208ec7b881450e2e02168bb8003015a098c0628d0c8057021411d802a810b08a404d80a5010a044c4a38d0c814b026c01b82290e2e000c38886e92a6e029421481130181026e01b8229020e00fc38b80030e221ba468a8e931c3a3a5c06f95371082393c14d809a81bf122408640599a2a016474940c59cd210d47324085806e122426f814504c21c44132828f0ef611e438b80030dd208f413186b3010a026c2ec8eea818334546808d2b1a1a17441318804814b05147b884e904c2099424b864f0ef6029468a8d0d051e4d6c44482632085029621985270536393a04dc64f0ba2013444a84af108a1f1c47588730379020e02680831d2608747474083851e0efc3d140378106097401b806b017d00de01c823b04ba00dc42b88c2806f048c38e8039047609747b891870ab2118c2a280870aca4ae402080a5060606cc08183e30fba00da041c25d0452042c04192c304ba042c05288c300061ba423c806b04ee021404d8e931c3a3a444a48e4e8137045c71b8ef30642399a042cd151a02) (q (ReplayFast.packedGroup 6 0x88c140931502a6013c3578f630a5600560a5800900233cd40e64003805601ec02180030d4a1abc0a99315000e00ac00186af02a601ec00786e90452070416c80150186010c07886e9002202e438286250daa04bc04a811080230584a0f84f70ab2106c011800b0a22166400895430fb623e200ac00701e200c41114003800e00ac044859300f6010c078800f04461ba400189211156005411481c105b242c43818701025e186c05c81b9029e05842ae809523060fd423f94db08ce054c018841b0f22169c9be8511283e10140c687670aa201f200ac003124221b4015807b000e088c00a8733005a00bc0a7402d8086434401b8131027223140a540158006247c4598875000e00ac044807b0086169c11186e9050200540a9804f24e63d8c0678415005a00bc0a7802702c215742c0854903ca06a2017c171011500b606780f10056088c140814b0012139c07d86b10f7a009c3368279051a1c0200ac91f10ea010c078800701d644e4a568585004e21dc1ca81fb04f200b40498204800700ac03d8043044603c43b086e90006005402780eb227252b42c280271e621c940c387330c3604bc049802d221207ec899402d87621b540884027800e009a001c07b01e2001c111802f005a000ca128599006300cc7cf40038dd202e436a8002805b03c40168625025e00ac03d80430dd219b438082d90452024c018803782720dec0a5402f81e200b4312812f0c3600ac03d8043000e003c2d382230dd20c34005802f0cda1ecc2e284090e020c4c16c8229012600dc0b0855d027234ec826853f28463e7a01bc04301260c3400580070b8a1edc3d987910b4e00d47cf8559162a40ac884804508ed00d600380f1006741340e6402f80f61ba4078802d0c4a04bc30d802b04460c343c8804301e2001c09c904d1f3e15642cc87c30e663cc40a78161012a550c01791830a1e07ca017c16121a2404488686ba805b00ac03d804301e2001c00782230dd20a043928703029e0b6410b82cd012a08a405d90d107c604e4812814b06f60bf401881fb1d9500ae1278190802f0e4c00b40258e661cfc07d800b0b360c9c03c4013837208a2006c0130362004c0459187008e17d49678f7d044e17f47b88559028e0724014802d06f200ac006808722be4f82006c0290392011c0a391871ee217d496780130bfa002c045802d06f20034aaa82410e96092c0158011005e150c21f8f29004a07bc0c8818d21ce3d440f3871d007900be2ac84630a9207e4272813a805b461c0098f710ab2051c1218060801b461c02385f5259e004c7b88559028e07240058f55220e4574006910b06f20c1412587c28057150479483f08033006406440138052011c8c38f71002615640e4800b279244340c1802502c202d404b40238b4a1dac2a44013a30e050402385f5259e064c7b88559039200a4011801301b6089c042915f226d008e8c380470bea4b3c0c98f71069e3d541088429028e0724014800b0f3a050c06d822702f209f413b80b5258602049f980230f7a1f0c114802b276215e43c98379083a583ca91863304621bc40898066805300ec014802d0bea461c7b892cf012a064a016c0290076002c01685f1222a3e3c04a800f005e1714024402f801600ba016c029005a0f7c0be8514805b00a401d800b005a00be048884c805b00a444891348053073c01482e50076002c426800f001601fc1fc811b00c900a6a03844300760f7c014800b0b8a003c120855909ee073c0458093048621c2014c00f0ab213dc005808b084a395c2968060801b0f74aaa400b801a02a4051800b105900360518029006a002c099800d01ee241c36284711ffa0c6a006c029115200b4051800b001a07d40178791037d00be0e2802d8052028c3de800d0f821e5458589768053028c005868f014600a400580f6805700ac0b1400b805e002a013d52b029d002e0058033026600fc01680cb014e1f243d287ad0cd6215c0358027019203c407380370072158c0c84039826600fc0658233013900de30885e700960672013c02701c2013a019c02d0316028a016c0b7001619ac00680330d4600b43e080a3094601d401c403380160034099877d0d8a1f0c103802f80ea048400b402d817a003427e800b016e013434c8c5f016611d435180a3001600343e0802d059601841c6808f007100b6006800b0f820184047807500b9002e00580b70dc200bc005402987da00ca005c00b006a032c13a83ed001a31340e88f290f5e19fa005c2dd005212a4005802d0d1a032c01f805f0e261c5c06b402d805a00be6308032805b03240058029002e032c0b4803f028a03c4a6086231635002e00580b7005a3184037402d90ae1a2438b88ce805300a42488413008217b43d380cb04ea02ac053885709ca00b2014c2dd005200bc3ca87930f5e19fc0e483b50cd100be01487a1001a31340e8867f00661f7c35387b30e26097c01790d100d900be34380590ca900a60068017025a117c946811d091a13943d2868702d200a4902802f18c202c462681d10cfe082c10787df0f66015c02c402f8b0e1e441bc81a30bde020a014c45f091a13940b4928d025a3f7401487af06f217bc33f4029891a13940b4868718c2139408e812d001a31340e8867f0fbe1a9c046806103520f44038401d8a7a40ba00ac00703810036014859b002a) (ReplayFast.packedGroup 6 0x8a2009c0e90451004605d8228801f002c00f400d80020892004c00b0655000e04981448003093c0c8800302da00040038153001e01ec03b876d00860f3c064941f0836325410180f11f3e1b4c09c909f0e8a18c449094dd025e030c788855d012a13ec00e83b52531001614f813880030a040038497000a08a406880090002003400a8395002203fcade85a7030a1ad40a5878b2bd213fc4a08943128a0224830900511d222e472295eb0ad2051400980fb0daa03c4061811f04923e7a009c0070b361f0c23780f10e663e7c2a791cc802300541ca800d00020024374800504520344003800f030a1ad40a5878b2bd213fc4a08943128a0224830863111d222e472295eb0ad2051400980111aca35ac36a83830b361f0c237867b01e21ccc7cf88fd0ebe153c3b9858f1136141c28185d1027a0fea009c7e30daa359a008c009000e004400a83950002061400282290006052c3c584ff0112034435a95e9128a22e4af5814509be25048308e450ad218c40b682810e1a10442bf84df0ad2001c00781a304b216140094015800a025c00a8e2f0005005600080070502001424b80ff030a1ad4001816d001208a406894451fe616140a5823701fa1e2caf484ff1282251404490610c6222e472295eb0ad2051426f80138dae0054478400d8b0e160c3bf80010012001411480d1092e0a04003800d072a004c0c286b5264e13fc0a58941128a0224830863111723914af58569028a137c36b8207230200567cf83f50a0a1d6c0a7401380060c8c008c005012d00360028003288a025a000c005012e00240019593000a1b54a5b800080130a0424b800500120064371822901920b640e28ebe80130324001876d000a08a424b828101e22ec40a2800901fe05b41e789191fe6160407e80a10aba0352004c0050452000c06a809702ca41fa002c0090192001c00280fb0016052c0068185048a02fc0aa400d8296001407d80f1000e0754004849700060a042d2876d0f2200ac0b6800d00860f3c29481fd029e09cc79e8139026a0dec008815902921d543a28d9c8023002c27b859928ce02bc0c683f8800b052c3ce80f1000e075400480c90d5e125c00182810706139c0028155001a02640d2400d831e010a002c6e3000a3c1a004c007001205440a58003000e0754078800d01f600447cf854f0ade0b2a008c003001a03ec1c183cf008605b43b685a5050213dc2ac8fad2216004400b8021047e024c9bc84491cd23854727821b025d004600183cf1101003637480070f3a026a004c007001a0554008800901f500360038185001a05141b2814a801b000c00980fb01e2003404c819102da001c272801102aa164c005832b0cd60a0405d814b046e06243c58525019e50dc12c4011801602fa006c0070309000e0f18003001a093c0c88161000e0754111802305020044114808f02fe404407880e306063e7c82682ca802300441118007000606141dc8025128a22e4011800d02b607b4044814509be025431f845f080200d47cf40038022093c0c8800302ba08a4068800d008615740b08223004600a40448593004e025431f802d002a052a016c823105222cc456861e804f093c0c8800302ba08a4003800d0046088c014801101a2125c1408205004e1fbcb068a371a95009e1278191000605741148281000e08140068023044600a4008849701a2010c2ae80f10b4e03ec0138f9f09ee51b436a8a371a91009e3b080268053001c0ea80f10ec2010c2d390cd023e03ec7cf8027a29a052a012c6b52c31008e00180c88023000c0648023028a00940a9824f044606440069221025e07ac003800f030a12cc3b283b904520b44008802701e1004645280110d4a0a9a013c00d2442001c00784b3045206140b0841b09b21b0c2d1855d004e00a423584fb21ea3d3c01640298f5600a48f7402d80160cac42f91650d9215cc2c187270f85009e09782d1077207ac140800701f606f43e58f9f09ee51b47144025801a008c0a2855d0006054c26c841b03ae2e3c127819102ba3d3a011c023085200ac00380430309008e003822d0296311409c400d801a01840018007030a0574061400d80c20034007815301aa08a401180fb00061f1c064800b09ba03ac14080bb035610b2006c007029e088c35a800301921d941dc87cf12862514474887911722474097802301f6002c07881b90e4a09e4114861b03d202fc044918f028a48c4049800d0161008e00187c70192004e3ce800990ce0b2a001c2230dd2001c015800f01e201ec02180030012008c0098cff0061008e0038733004a40a47cf4013800e053c0ab80f10aae010c270800f1e6224844948631103e45047cf8559187a1004814813102ee01a40a590e909a2119407d40098186052c111802b00f6010c2ae822905b2002404a8d3b02720bf41bd8e828023033c0688f4d02a5002611482d90056001c140802301f1000e015807b008603c41118281000e0224001890d121e244443a882511d20044009814f02c2052c00480152076077200ac0950aba001c0c4801500470dec0e640158b26484a008c003121a21d4015807b008603c41118281000e008c00a80eb227221dc2c28395004e052c0ab8010802b1a9448688b3011203c40a9804f1ec614ac4868875000e0052011c003121a22cc43a80070056022403d804301e2))) (q (ReplayFast.packedGroup 3 0x52c00283d1060247c2001c7ef001d000600586d5002a03c400581b90022000406481110006188c0794001802a001c00681b900223a6c66181ad0322004c6b3821101e2155c00580fb03b2076c00086e907ca0bdc0c2886510c221a43c08801102a036400b913b1dce06ec4a183cb0d1621e4116916d00aa09e200bce9b0002084400386e905ee219440080131ace005c19481f7252e390200bc01307ca006a008c00d035a06440058010802b06e40d68191001a05c4009809e80230c340de86cf0029002e0a58005000e06b40c8800d02e2035400581d5002247c200ac013002a0f44893401587a2004c0d440038006) (q (ReplayFast.packedGroup 1 0x4e40008007213e41343a28631044624841a794dd025d000e004866b00050006000806c800f0004003814f000e3e7c00381d5001a03c404c819102c2) (ReplayFast.packedGroup 0 0x9c800701e2153c00080fb0ade052a000c14b000a03c400680030192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37968 : (runProg 6 (evenMask 217) (s37968,get4 s37968 0) p37968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 57] [40] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h64 h70 h78 h88 h90 h92 h93 h94 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z4819,Z979,Z979⟩,⟨Z1768,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1768,Z1768⟩,⟨(R u49 Z2579 49),Z7474,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z174,Z3591,Z174,Z174⟩,⟨Z1148,(R (R Z5253 u48 48) u112 112),Z1148,Z1148⟩,⟨(R Z1967 u6 6),Z6418,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2763,(R Z7629 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z351,Z3818,Z351,Z351⟩,⟨Z1266,(R (R (R Z5438 u48 48) u90 90) u112 112),Z1266,Z1266⟩,⟨Z2175,(R Z6797 u94 94),Z2175,Z2175⟩,⟨(R Z2864 u64 64),(R Z7791 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4350 u48 48) u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1528,(R (R (R Z5643 u48 48) u90 90) u112 112),Z1528,Z1528⟩,⟨(R u109 Z2324 109),(R Z7218 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,(R (R Z4889 u48 48) u112 112),Z1002,Z1002⟩,⟨(R u107 Z1827 107),Z5978,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2639,(R Z7506 u88 88),Z2639,Z2639⟩⟩,⟨⟨Z193,Z3653,Z193,Z193⟩,⟨Z1165,(R Z5295 u124 124),Z1165,Z1165⟩,⟨Z2018,(R Z6474 u88 88),Z2018,Z2018⟩,⟨Z2785,(R Z7664 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u70 Z392 70),Z3859,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1326,(R (R Z5494 u48 48) u112 112),Z1326,Z1326⟩,⟨(R u43 Z2213 43),Z6837,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2891 u88 88)⟩,⟨⟨Z767,(R (R Z4493 u48 48) u112 112),Z767,Z767⟩,⟨Z1578,(R (R (R Z5699 u48 48) u112 112) u124 124),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7266,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3496,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1050,(R (R Z4974 u48 48) u112 112),Z1050,Z1050⟩,⟨Z1866,Z6218,Z1866,Z1866⟩,⟨(R Z2675 u124 124),(R (R Z7538 u64 64) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u70 Z292 70),Z3696,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R Z1197 u88 88),Z5336,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2053,(R Z6596 u94 94),Z2053,Z2053⟩,⟨Z2815,(R Z7697 u94 94),Z2815,Z2815⟩⟩,⟨⟨Z489,Z3882,Z489,Z489⟩,⟨(R u92 Z1395 92),Z5543,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2237 107),Z6874,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2959⟩,⟨⟨Z830,(R (R Z4673 u48 48) u112 112),Z830,Z830⟩,⟨Z1604,(R Z5749 u93 93),Z1604,Z1604⟩,⟨(R u113 Z2514 113),(R Z7414 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1097,(R (R Z5047 u48 48) u112 112),Z1097,Z1097⟩,⟨Z1887,Z6344,Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R Z7587 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z330,Z3756,Z330,Z330⟩,⟨Z1215,(R (R Z5392 u48 48) u112 112),Z1215,Z1215⟩,⟨Z2088,Z6694,Z2088,Z2088⟩,⟨Z2836,(R Z7772 u94 94),Z2836,Z2836⟩⟩,⟨⟨(R u107 Z545 107),Z4216,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1471,(R (R Z5599 u90 90) u93 93),Z1471,Z1471⟩,⟨(R u45 Z2300 45),(R Z7140 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z931 u90 90),Z4768,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u16 Z1633 16),(R Z5786 u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2532 49),(R (R Z7433 u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,(R Z4836 u90 90),Z984,Z984⟩,⟨Z1775,(R (R (R Z5854 u48 48) u112 112) u124 124),Z1775,Z1775⟩,⟨(R u113 Z2603 113),(R Z7482 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z178,Z3613,Z178,Z178⟩,⟨Z1152,(R (R (R Z5263 u48 48) u93 93) u112 112),Z1152,Z1152⟩,⟨(R u70 Z1982 70),Z6434,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2771,(R Z7639 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z359,Z3824,Z359,Z359⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5449 u48 48) u112 112),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2195,(R Z6805 u64 64),Z2195,Z2195⟩,⟨Z2868,(R (R Z7796 u64 64) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4360 u124 124),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u14 Z1533 14),(R (R Z5647 u90 90) u124 124),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 Z2328 109),(R Z7230 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R (R Z4896 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1837,(R Z6028 u64 64),Z1837,Z1837⟩,⟨Z2648,(R (R Z7511 u64 64) u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3671,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1185,(R (R Z5303 u48 48) u112 112),Z1185,Z1185⟩,⟨Z2023,(R Z6484 u88 88),Z2023,Z2023⟩,⟨Z2793,(R Z7673 u88 88),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z5502 u48 48) u112 112),Z1360,Z1360⟩,⟨(R u43 Z2222 43),(R Z6850 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4533 u48 48) u93 93) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1582,(R Z5713 u93 93),Z1582,Z1582⟩,⟨(R u49 Z2490 49),(R Z7271 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3183⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨Z1065,(R Z4999 u124 124),Z1065,Z1065⟩,⟨Z1873,Z6296,Z1873,Z1873⟩,⟨(R Z2679 u124 124),Z7555,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z3712,(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨Z1203,(R (R (R Z5347 u48 48) u90 90) u112 112),Z1203,Z1203⟩,⟨Z2061,(R (R Z6600 u64 64) u94 94),Z2061,Z2061⟩,⟨Z2819,(R Z7701 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3886,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1412,Z5550,Z1412,Z1412⟩,⟨(R u107 Z2241 107),(R Z7086 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2971⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4694 u48 48) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1608,(R (R Z5769 u48 48) u112 112),Z1608,Z1608⟩,⟨(R u113 Z2518 113),Z7419,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z141,Z3551,Z141,Z141⟩,⟨Z1104,(R Z5195 u90 90),Z1104,Z1104⟩,⟨(R u45 Z1892 45),(R Z6356 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),(R Z7600 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z334,Z3771,Z334,Z334⟩,⟨Z1219,Z5402,Z1219,Z1219⟩,⟨(R Z2097 u112 112),(R Z6755 u94 94),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2840,(R Z7776 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4236 u48 48) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1488,(R Z5611 u90 90),Z1488,Z1488⟩,⟨(R u45 Z2309 45),Z7158,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3041 107)⟩,⟨⟨Z936,Z4785,Z936,Z936⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R Z5807 u48 48) u112 112),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2552 113),(R Z7443 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R (R (R Z4854 u48 48) u93 93) u112 112),Z989,Z989⟩,⟨Z1781,(R (R Z5864 u48 48) u112 112),Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R Z7488 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,Z3617,Z185,Z185⟩,⟨Z1156,(R (R Z5272 u48 48) u112 112),Z1156,Z1156⟩,⟨(R u70 Z1988 70),(R Z6446 u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2776,(R (R Z7654 u88 88) u94 94),Z2776,Z2776⟩⟩,⟨⟨Z363,Z3828,Z363,Z363⟩,⟨Z1312,(R (R (R Z5459 u48 48) u93 93) u112 112),Z1312,Z1312⟩,⟨Z2202,Z6811,Z2202,Z2202⟩,⟨Z2874,Z7818,Z2874,Z2874⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4404 u48 48) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u14 Z1538 14),(R Z5662 u93 93),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u45 Z2337 45),Z7240,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R Z4926 u93 93),Z1025,Z1025⟩,⟨Z1850,(R Z6133 u94 94),Z1850,Z1850⟩,⟨Z2654,(R Z7521 u64 64),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z237 65),Z3679,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1189,(R Z5307 u124 124),Z1189,Z1189⟩,⟨Z2043,(R Z6500 u94 94),Z2043,Z2043⟩,⟨Z2801,(R Z7678 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨(R Z1383 u28 28),(R (R Z5510 u90 90) u93 93),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2226 107),(R Z6854 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2942⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R Z4569 u48 48) u112 112),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1586,(R Z5721 u93 93),Z1586,Z1586⟩,⟨(R u113 Z2506 113),(R Z7399 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1078,(R (R Z5024 u48 48) u112 112),Z1078,Z1078⟩,⟨Z1879,(R Z6304 u88 88),Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z7570 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z310,Z3718,Z310,Z310⟩,⟨Z1207,(R Z5364 u93 93),Z1207,Z1207⟩,⟨(R Z2075 u48 48),Z6634,(R Z2075 u48 48),(R Z2075 u48 48)⟩,⟨Z2823,Z7708,Z2823,Z2823⟩⟩,⟨⟨Z512,(R (R Z4029 u48 48) u112 112),Z512,Z512⟩,⟨(R u92 Z1456 92),(R (R Z5572 u48 48) u112 112),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2246 43),(R (R Z7109 u88 88) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨Z883,(R (R (R Z4698 u48 48) u112 112) u124 124),Z883,Z883⟩,⟨Z1618,(R (R Z5774 u48 48) u112 112),Z1618,Z1618⟩,⟨(R u49 Z2523 49),(R (R Z7425 u88 88) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3237⟩⟩,⟨⟨⟨Z161,Z3569,Z161,Z161⟩,⟨Z1113,(R Z5224 u93 93),Z1113,Z1113⟩,⟨(R u109 Z1925 109),Z6394,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2749,(R (R Z7604 u64 64) u94 94),Z2749,Z2749⟩⟩,⟨⟨Z341,Z3794,Z341,Z341⟩,⟨Z1223,(R (R Z5410 u48 48) u112 112),Z1223,Z1223⟩,⟨Z2102,Z6782,Z2102,Z2102⟩,⟨Z2846,(R (R Z7781 u64 64) u94 94),Z2846,Z2846⟩⟩,⟨⟨Z565,Z4274,Z565,Z565⟩,⟨Z1520,(R (R (R Z5620 u48 48) u90 90) u112 112),Z1520,Z1520⟩,⟨(R u109 Z2314 109),(R Z7190 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3047 u124 124)⟩,⟨⟨Z958,(R (R Z4794 u48 48) u112 112),Z958,Z958⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5818 u48 48) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7456 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,Z4864,Z995,Z995⟩,⟨(R u43 Z1793 43),(R (R Z5868 u48 48) u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2626,Z7496,Z2626,Z2626⟩⟩,⟨⟨Z189,Z3633,Z189,Z189⟩,⟨Z1160,(R (R Z5280 u48 48) u112 112),Z1160,Z1160⟩,⟨Z1999,(R (R Z6460 u88 88) u94 94),Z1999,Z1999⟩,⟨Z2781,(R (R Z7658 u88 88) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u16 Z373 16),Z3833,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1316,(R (R Z5476 u48 48) u112 112),Z1316,Z1316⟩,⟨Z2206,(R Z6824 u88 88),Z2206,Z2206⟩,⟨Z2883,Z7837,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z730 16),(R (R (R Z4449 u48 48) u90 90) u112 112),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1574,(R (R Z5682 u48 48) u112 112),Z1574,Z1574⟩,⟨(R u109 Z2361 109),(R Z7260 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1035 92),(R Z4939 u90 90),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1858,Z6182,Z1858,Z1858⟩,⟨Z2666,(R Z7534 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u70 Z283 70),Z3684,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1193,(R Z5324 u124 124),Z1193,Z1193⟩,⟨Z2048,(R Z6582 u94 94),Z2048,Z2048⟩,⟨Z2809,(R Z7682 u88 88),Z2809,Z2809⟩⟩,⟨⟨Z475,Z3878,Z475,Z475⟩,⟨(R u92 Z1388 92),(R Z5532 u93 93),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2230 107),Z6860,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2950⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z4604 u48 48) u112 112),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1590,(R (R (R Z5743 u48 48) u93 93) u112 112),Z1590,Z1590⟩,⟨(R u113 Z2510 113),Z7409,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1093 u93 93),(R (R Z5042 u48 48) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1883,Z6320,Z1883,Z1883⟩,⟨(R u113 Z2708 113),(R Z7575 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z324,Z3733,Z324,Z324⟩,⟨Z1211,Z5384,Z1211,Z1211⟩,⟨Z2081,Z6674,Z2081,Z2081⟩,⟨Z2831,(R Z7729 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4101 u48 48) u112 112),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R u92 Z1464 92) u124 124),(R (R Z5580 u48 48) u112 112),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u107 Z2270 107),Z7125,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z907,(R (R Z4704 u48 48) u112 112),Z907,Z907⟩,⟨(R Z1622 u93 93),(R (R (R Z5780 u48 48) u112 112) u124 124),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2528 49),(R Z7429 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3242⟩⟩,⟨⟨⟨Z166,Z3575,Z166,Z166⟩,⟨Z1128,(R (R (R Z5242 u48 48) u90 90) u112 112),Z1128,Z1128⟩,⟨Z1943,(R Z6404 u88 88),Z1943,Z1943⟩,⟨Z2757,Z7618,Z2757,Z2757⟩⟩,⟨⟨Z347,Z3810,Z347,Z347⟩,⟨Z1227,(R (R Z5426 u48 48) u112 112),Z1227,Z1227⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6791,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R (R Z7786 u64 64) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u92 Z594 92),(R Z4320 u90 90),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1524,(R (R (R Z5627 u48 48) u90 90) u112 112),Z1524,Z1524⟩,⟨(R u109 Z2320 109),Z7200,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3076 u28 28)⟩,⟨⟨Z968,Z4814,Z968,Z968⟩,⟨Z1745,(R (R Z5830 u48 48) u112 112),Z1745,Z1745⟩,⟨Z2575,(R (R Z7460 u64 64) u94 94),Z2575,Z2575⟩,(R Z3312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,(R (R Z4821 u48 48) u112 112),Z980,Z980⟩,⟨Z1771,(R (R Z5845 u48 48) u112 112),Z1771,Z1771⟩,⟨(R u49 Z2588 49),Z7475,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z175,Z3593,Z175,Z175⟩,⟨Z1149,Z5257,Z1149,Z1149⟩,⟨(R u70 Z1976 70),Z6422,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2764,(R (R Z7634 u88 88) u94 94),Z2764,Z2764⟩⟩,⟨⟨Z352,Z3820,Z352,Z352⟩,⟨Z1267,(R Z5439 u90 90),Z1267,Z1267⟩,⟨Z2176,Z6798,Z2176,Z2176⟩,⟨(R Z2865 u64 64),(R Z7792 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4351 u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u14 Z1529 14),(R (R (R (R Z5644 u48 48) u90 90) u112 112) u124 124),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u109 Z2325 109),Z7223,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R Z4891 u124 124),Z1005,Z1005⟩,⟨(R u107 Z1828 107),(R Z5984 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,(R Z7507 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z206 1),Z3654,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,(R (R Z5298 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2020,(R Z6476 u88 88),Z2020,Z2020⟩,⟨Z2786,(R Z7665 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3860,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1327,(R (R Z5499 u48 48) u112 112),Z1327,Z1327⟩,⟨(R u43 Z2214 43),(R Z6838 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2892 u88 88)⟩,⟨⟨(R Z772 u80 80),(R (R Z4494 u48 48) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1579,(R (R Z5700 u48 48) u112 112),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7268,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R (R (R Z4986 u48 48) u90 90) u112 112),Z1051,Z1051⟩,⟨Z1867,Z6225,Z1867,Z1867⟩,⟨(R Z2676 u124 124),Z7541,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z3707,(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨(R Z1198 u88 88),Z5339,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2055,(R (R Z6597 u64 64) u94 94),Z2055,Z2055⟩,⟨Z2816,(R Z7698 u94 94),Z2816,Z2816⟩⟩,⟨⟨Z500,Z3883,Z500,Z500⟩,⟨Z1397,Z5544,Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R Z6877 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2961⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4675 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1605,(R (R Z5756 u48 48) u112 112),Z1605,Z1605⟩,⟨(R u113 Z2515 113),Z7415,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1099,(R (R (R Z5048 u48 48) u112 112) u124 124),Z1099,Z1099⟩,⟨Z1888,(R Z6348 u64 64),Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R Z7597 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z331,Z3763,Z331,Z331⟩,⟨Z1216,Z5393,Z1216,Z1216⟩,⟨Z2091,(R Z6705 u64 64),Z2091,Z2091⟩,⟨Z2837,(R Z7773 u94 94),Z2837,Z2837⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4233 u48 48) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1477,(R (R (R (R Z5603 u48 48) u90 90) u93 93) u112 112),Z1477,Z1477⟩,⟨(R u45 Z2301 45),(R Z7141 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u43 Z3015 43)⟩,⟨⟨Z932,Z4770,Z932,Z932⟩,⟨(R u16 Z1639 16),(R (R Z5791 u48 48) u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2549 113),(R Z7435 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,(R (R Z4844 u48 48) u112 112),Z985,Z985⟩,⟨Z1778,(R (R Z5855 u48 48) u112 112),Z1778,Z1778⟩,⟨(R u113 Z2604 113),Z7483,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z179,Z3614,Z179,Z179⟩,⟨Z1153,(R Z5264 u93 93),Z1153,Z1153⟩,⟨(R u70 Z1984 70),Z6438,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2773,(R (R Z7642 u64 64) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z360,Z3825,Z360,Z360⟩,⟨(R Z1304 u90 90),(R Z5455 u93 93),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2196,(R Z6806 u88 88),Z2196,Z2196⟩,⟨Z2869,Z7808,Z2869,Z2869⟩⟩,⟨⟨(R u45 Z634 45),Z4364,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u14 Z1535 14),(R Z5653 u93 93),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u45 Z2334 45),(R Z7234 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R (R Z4897 u48 48) u112 112),Z1019,Z1019⟩,⟨Z1840,Z6118,Z1840,Z1840⟩,⟨Z2650,(R Z7513 u94 94),Z2650,Z2650⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3672,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1186,(R (R (R Z5304 u48 48) u112 112) u124 124),Z1186,Z1186⟩,⟨Z2032,(R Z6486 u88 88),Z2032,Z2032⟩,⟨Z2795,(R Z7674 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1372,(R Z5503 u124 124),Z1372,Z1372⟩,⟨(R u43 Z2223 43),(R Z6851 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z776,(R (R (R Z4534 u48 48) u93 93) u112 112),Z776,Z776⟩,⟨Z1583,(R Z5715 u93 93),Z1583,Z1583⟩,⟨(R u49 Z2491 49),(R Z7291 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1068,(R Z5006 u93 93),Z1068,Z1068⟩,⟨Z1875,Z6298,Z1875,Z1875⟩,⟨(R Z2680 u124 124),(R Z7560 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z3713,(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨Z1204,(R Z5348 u90 90),Z1204,Z1204⟩,⟨Z2065,Z6612,Z2065,Z2065⟩,⟨Z2820,(R Z7702 u94 94),Z2820,Z2820⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z3954 u48 48) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u92 Z1444 92),(R (R Z5554 u48 48) u112 112),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2242,(R Z7094 u64 64),Z2242,Z2242⟩,Z2978⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4695 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1615,Z5770,Z1615,Z1615⟩,⟨(R u113 Z2519 113),Z7420,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z151,Z3563,Z151,Z151⟩,⟨Z1106,Z5198,Z1106,Z1106⟩,⟨(R u45 Z1905 45),(R Z6366 u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2731,(R Z7601 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z335,Z3773,Z335,Z335⟩,⟨Z1220,(R (R Z5403 u48 48) u112 112),Z1220,Z1220⟩,⟨(R Z2099 u112 112),Z6779,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2841,(R Z7777 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z556 107),(R Z4261 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1489,(R (R (R Z5612 u48 48) u90 90) u112 112),Z1489,Z1489⟩,⟨(R u45 Z2311 45),Z7167,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3042 107)⟩,⟨⟨Z941,(R Z4786 u90 90),Z941,Z941⟩,⟨Z1678,(R (R (R Z5808 u48 48) u112 112) u124 124),Z1678,Z1678⟩,⟨(R u113 Z2553 113),(R Z7453 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,Z4859,Z990,Z990⟩,⟨Z1782,(R (R Z5865 u48 48) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R Z7489 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z186,Z3619,Z186,Z186⟩,⟨Z1157,Z5273,Z1157,Z1157⟩,⟨(R u70 Z1989 70),(R Z6448 u64 64),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2777,(R (R Z7655 u88 88) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u16 Z370 16),Z3829,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1313,(R (R Z5461 u93 93) u124 124),Z1313,Z1313⟩,⟨Z2203,Z6814,Z2203,Z2203⟩,⟨Z2877,(R Z7826 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z4422 u90 90),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u14 Z1539 14),(R (R Z5667 u48 48) u112 112),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7246,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1029 92),Z4931,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1851,Z6160,Z1851,Z1851⟩,⟨Z2660,(R Z7531 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,Z5309,Z1190,Z1190⟩,⟨Z2044,Z6528,Z2044,Z2044⟩,⟨Z2804,(R Z7679 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u14 Z466 14),Z3875,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1384 u28 28),(R (R (R Z5516 u48 48) u90 90) u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2227 107),(R (R Z6855 u64 64) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2946⟩,⟨⟨(R u16 Z782 16),(R (R Z4570 u48 48) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1587,(R (R (R Z5727 u48 48) u93 93) u112 112),Z1587,Z1587⟩,⟨(R u113 Z2507 113),(R Z7402 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1089 u93 93),(R (R Z5031 u48 48) u112 112),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1880,Z6308,Z1880,Z1880⟩,⟨(R u49 Z2694 49),(R Z7572 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z320,Z3719,Z320,Z320⟩,⟨Z1208,(R (R (R Z5368 u48 48) u93 93) u112 112),Z1208,Z1208⟩,⟨Z2076,Z6638,Z2076,Z2076⟩,⟨Z2827,(R Z7711 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4030 u48 48) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R Z5577 u48 48) u112 112),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨(R u43 Z2250 43),(R Z7110 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨Z894,(R (R (R Z4699 u48 48) u112 112) u124 124),Z894,Z894⟩,⟨(R Z1619 u93 93),(R Z5776 u124 124),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2524 49),(R Z7426 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3238⟩⟩,⟨⟨⟨Z162,Z3570,Z162,Z162⟩,⟨(R Z1119 u6 6),Z5225,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u109 Z1930 109),(R Z6397 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2750,Z7606,Z2750,Z2750⟩⟩,⟨⟨Z343,Z3795,Z343,Z343⟩,⟨Z1224,(R (R Z5411 u48 48) u112 112),Z1224,Z1224⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R Z7782 u94 94),Z2847,Z2847⟩⟩,⟨⟨Z567,(R (R Z4294 u48 48) u112 112),Z567,Z567⟩,⟨Z1521,(R Z5621 u90 90),Z1521,Z1521⟩,⟨(R u109 Z2315 109),Z7191,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z959,Z4795,Z959,Z959⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5823 u48 48) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7457 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3390,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,(R (R Z4871 u48 48) u112 112),Z996,Z996⟩,⟨(R u107 Z1815 107),Z5903,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,(R Z7500 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z190,Z3635,Z190,Z190⟩,⟨Z1161,(R (R Z5287 u48 48) u112 112),Z1161,Z1161⟩,⟨Z2006,(R Z6462 u88 88),Z2006,Z2006⟩,⟨Z2782,(R (R (R Z7659 u64 64) u88 88) u94 94),Z2782,Z2782⟩⟩,⟨⟨(R u70 Z380 70),Z3847,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1317,Z5477,Z1317,Z1317⟩,⟨(R u43 Z2210 43),(R Z6825 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2888 u88 88),Z7843,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4450 u48 48) u90 90) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1575,(R (R Z5688 u48 48) u112 112),Z1575,Z1575⟩,⟨(R u109 Z2363 109),(R Z7261 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z4946,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1861,(R Z6186 u88 88),Z1861,Z1861⟩,⟨Z2667,(R Z7535 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u70 Z285 70),Z3686,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1194,Z5330,Z1194,Z1194⟩,⟨Z2049,(R Z6585 u94 94),Z2049,Z2049⟩,⟨Z2810,(R Z7683 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u14 Z476 14),Z3879,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u92 Z1391 92),(R (R (R Z5537 u48 48) u93 93) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2232 107),(R Z6862 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2956⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z4632 u48 48) u112 112),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1591,(R (R (R (R Z5744 u48 48) u93 93) u112 112) u124 124),Z1591,Z1591⟩,⟨(R u113 Z2511 113),(R Z7410 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1094 u93 93),Z5043,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1884,Z6332,Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z325,Z3735,Z325,Z325⟩,⟨Z1212,(R (R Z5385 u48 48) u112 112),Z1212,Z1212⟩,⟨Z2082,Z6676,Z2082,Z2082⟩,⟨Z2833,(R Z7731 u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4102 u48 48) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R Z5587 u90 90) u93 93),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨(R u107 Z2272 107),(R Z7127 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2999⟩,⟨⟨Z921,(R (R Z4706 u48 48) u112 112),Z921,Z921⟩,⟨(R Z1624 u93 93),(R (R Z5781 u48 48) u112 112),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2529 49),(R Z7430 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3244⟩⟩,⟨⟨⟨Z167,Z3578,Z167,Z167⟩,⟨(R u70 Z1131 70),(R (R Z5244 u90 90) u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1955,Z6406,Z1955,Z1955⟩,⟨Z2758,Z7619,Z2758,Z2758⟩⟩,⟨⟨Z348,Z3811,Z348,Z348⟩,⟨Z1254,(R (R Z5432 u90 90) u93 93),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,(R Z7787 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u92 Z599 92),(R Z4326 u93 93),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u14 Z1525 14),(R (R (R Z5633 u48 48) u90 90) u112 112),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u109 Z2321 109),(R Z7201 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z969,(R Z4815 u93 93),Z969,Z969⟩,⟨Z1754,(R (R Z5831 u48 48) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2576 49),Z7464,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z3313 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z981,(R (R (R Z4833 u48 48) u90 90) u112 112),Z981,Z981⟩,⟨Z1772,(R (R Z5846 u48 48) u112 112),Z1772,Z1772⟩,⟨(R u49 Z2591 49),(R Z7478 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z176,Z3595,Z176,Z176⟩,⟨Z1150,(R Z5258 u93 93),Z1150,Z1150⟩,⟨(R u70 Z1979 70),Z6426,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2768,(R Z7635 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z353,Z3821,Z353,Z353⟩,⟨Z1296,(R (R Z5440 u90 90) u124 124),Z1296,Z1296⟩,⟨Z2177,Z6801,Z2177,Z2177⟩,⟨(R Z2866 u64 64),(R (R Z7793 u64 64) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4352 u48 48) u112 112),Z618,Z618⟩,⟨(R u14 Z1531 14),(R (R (R Z5645 u48 48) u90 90) u112 112),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u109 Z2326 109),Z7225,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1008,(R (R Z4894 u48 48) u112 112),Z1008,Z1008⟩,⟨(R u107 Z1830 107),(R Z5994 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2646,(R Z7508 u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3656,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1172,(R Z5300 u124 124),Z1172,Z1172⟩,⟨Z2021,(R Z6478 u88 88),Z2021,Z2021⟩,⟨Z2787,(R Z7669 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1330 u28 28),(R (R (R Z5500 u48 48) u112 112) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2216 43),(R Z6848 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2916⟩,⟨⟨(R Z773 u80 80),(R (R Z4495 u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1580,(R (R Z5701 u48 48) u112 112),Z1580,Z1580⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7269,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,Z4996,Z1056,Z1056⟩,⟨Z1869,Z6226,Z1869,Z1869⟩,⟨Z2677,(R Z7545 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3708,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R Z1199 u88 88),(R Z5343 u90 90),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2056,(R (R Z6598 u64 64) u94 94),Z2056,Z2056⟩,⟨Z2817,(R Z7699 u94 94),Z2817,Z2817⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3884,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1399,(R (R Z5546 u48 48) u112 112),Z1399,Z1399⟩,⟨(R u107 Z2239 107),(R Z7070 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2962⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4676 u48 48) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5757,Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z7417,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1100,(R (R Z5049 u48 48) u112 112),Z1100,Z1100⟩,⟨Z1889,Z6350,Z1889,Z1889⟩,⟨(R u113 Z2720 113),(R Z7598 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z332,Z3765,Z332,Z332⟩,⟨Z1217,(R (R Z5398 u48 48) u112 112),Z1217,Z1217⟩,⟨Z2094,(R Z6708 u64 64),Z2094,Z2094⟩,⟨Z2838,(R Z7774 u94 94),Z2838,Z2838⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4234 u48 48) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1484,(R (R (R Z5605 u90 90) u93 93) u124 124),Z1484,Z1484⟩,⟨(R u45 Z2306 45),(R Z7142 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z933 u90 90),Z4774,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5797 u48 48) u112 112),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2550 113),Z7440,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R Z4849 u93 93),Z986,Z986⟩,⟨Z1779,(R (R Z5856 u48 48) u112 112),Z1779,Z1779⟩,⟨(R u113 Z2605 113),Z7484,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z182,Z3615,Z182,Z182⟩,⟨Z1154,(R Z5267 u93 93),Z1154,Z1154⟩,⟨(R u70 Z1985 70),Z6440,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2774,(R (R Z7652 u88 88) u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u16 Z361 16),Z3826,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5457 u93 93),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2197,(R Z6809 u94 94),Z2197,Z2197⟩,⟨Z2871,Z7809,Z2871,Z2871⟩⟩,⟨⟨(R u109 Z657 109),(R Z4370 u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u14 Z1536 14),(R (R (R Z5658 u48 48) u93 93) u112 112),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u45 Z2335 45),(R (R Z7237 u64 64) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1023 92),(R Z4901 u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1841,Z6120,Z1841,Z1841⟩,⟨Z2651,Z7514,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,(R (R Z5305 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2038,(R (R Z6492 u64 64) u88 88),Z2038,Z2038⟩,⟨Z2796,(R Z7675 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1381 u28 28),(R Z5507 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2224 43),(R Z6852 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R (R Z4535 u48 48) u93 93) u112 112),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1584,(R Z5716 u93 93),Z1584,Z1584⟩,⟨(R u49 Z2495 49),(R Z7292 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3185⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1071,(R (R (R Z5007 u48 48) u93 93) u112 112),Z1071,Z1071⟩,⟨Z1876,Z6300,Z1876,Z1876⟩,⟨Z2681,(R Z7567 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z3715,(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨Z1205,(R (R Z5349 u90 90) u124 124),Z1205,Z1205⟩,⟨Z2068,Z6613,Z2068,Z2068⟩,⟨Z2821,(R Z7703 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z3955 u48 48) u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u92 Z1445 92),(R (R Z5561 u48 48) u112 112),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2244 43),(R Z7095 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2989⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4696 u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1616,(R Z5771 u124 124),Z1616,Z1616⟩,⟨(R u113 Z2521 113),(R Z7422 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z158,Z3564,Z158,Z158⟩,⟨Z1108,(R (R Z5203 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u109 Z1918 109),Z6384,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,(R Z7602 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z336,Z3774,Z336,Z336⟩,⟨Z1221,(R (R Z5408 u48 48) u112 112),Z1221,Z1221⟩,⟨(R Z2100 u112 112),Z6780,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2843,(R Z7778 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z557 107),(R Z4262 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1490,(R (R Z5614 u90 90) u124 124),Z1490,Z1490⟩,⟨(R u45 Z2312 45),(R Z7171 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z954,Z4789,Z954,Z954⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5809 u48 48) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7454 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z4861,Z992,Z992⟩,⟨Z1784,(R (R (R Z5866 u48 48) u112 112) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z7492 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z187,Z3620,Z187,Z187⟩,⟨Z1158,Z5275,Z1158,Z1158⟩,⟨Z1990,(R (R Z6457 u88 88) u94 94),Z1990,Z1990⟩,⟨Z2778,(R (R Z7656 u88 88) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z371 16),Z3830,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1314,(R Z5463 u93 93),Z1314,Z1314⟩,⟨Z2204,(R (R Z6820 u88 88) u94 94),Z2204,Z2204⟩,⟨Z2878,Z7833,Z2878,Z2878⟩⟩,⟨⟨(R u14 (R Z696 u6 6) 14),(R (R Z4426 u90 90) u93 93),(R u14 (R Z696 u6 6) 14),(R u14 (R Z696 u6 6) 14)⟩,⟨Z1572,Z5671,Z1572,Z1572⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7247 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3464,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u92 Z1030 92),(R (R Z4932 u48 48) u112 112),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1853,Z6162,Z1853,Z1853⟩,⟨Z2661,(R Z7532 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u70 Z276 70),Z3682,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1191,(R Z5310 u124 124),Z1191,Z1191⟩,⟨Z2046,(R Z6572 u94 94),Z2046,Z2046⟩,⟨Z2807,(R Z7680 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u14 Z471 14),Z3876,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1385 u28 28),(R (R Z5527 u48 48) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2228 107),Z6858,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2947⟩,⟨⟨(R u16 Z783 16),(R (R Z4571 u48 48) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1588,(R (R (R Z5733 u48 48) u93 93) u112 112),Z1588,Z1588⟩,⟨(R u113 Z2508 113),Z7405,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3196⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1090 u93 93),(R (R Z5037 u48 48) u112 112),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1881,(R Z6314 u94 94),Z1881,Z1881⟩,⟨(R u49 Z2699 49),(R Z7573 u88 88),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z321,Z3721,Z321,Z321⟩,⟨Z1209,(R (R Z5377 u48 48) u112 112),Z1209,Z1209⟩,⟨Z2078,(R Z6652 u64 64),Z2078,Z2078⟩,⟨Z2828,(R Z7717 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4031 u48 48) u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R (R Z5578 u48 48) u112 112) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨(R u43 Z2251 43),(R (R Z7117 u64 64) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z905,(R (R (R Z4700 u48 48) u112 112) u124 124),Z905,Z905⟩,⟨(R Z1620 u93 93),Z5777,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2525 49),(R Z7427 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3239⟩⟩,⟨⟨⟨Z164,Z3572,Z164,Z164⟩,⟨(R Z1121 u6 6),(R (R Z5230 u48 48) u112 112),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u109 Z1931 109),(R Z6400 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2754,Z7608,Z2754,Z2754⟩⟩,⟨⟨Z344,Z3799,Z344,Z344⟩,⟨Z1225,Z5414,Z1225,Z1225⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6788,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2850,(R Z7783 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4296 u48 48) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u14 Z1522 14),(R (R Z5622 u90 90) u124 124),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u109 Z2316 109),(R Z7193 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z960,(R (R Z4808 u48 48) u112 112),Z960,Z960⟩,⟨Z1731,(R (R Z5828 u48 48) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R Z7458 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R (R Z4884 u48 48) u112 112),Z999,Z999⟩,⟨(R u107 Z1818 107),Z5972,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2633,(R (R Z7503 u88 88) u94 94),Z2633,Z2633⟩⟩,⟨⟨Z191,Z3639,Z191,Z191⟩,⟨Z1162,(R Z5289 u124 124),Z1162,Z1162⟩,⟨Z2009,(R Z6464 u88 88),Z2009,Z2009⟩,⟨Z2783,(R Z7662 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u70 Z383 70),Z3854,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1324,(R Z5478 u124 124),Z1324,Z1324⟩,⟨(R u43 Z2211 43),(R (R Z6828 u64 64) u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2889 u88 88),(R Z7847 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z750,(R (R (R Z4451 u48 48) u90 90) u112 112),Z750,Z750⟩,⟨Z1576,(R (R Z5693 u48 48) u112 112),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7263 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3491,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1042,(R (R Z4947 u48 48) u112 112),Z1042,Z1042⟩,⟨Z1862,Z6209,Z1862,Z1862⟩,⟨Z2670,(R Z7536 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u70 Z286 70),Z3688,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R Z1195 u88 88),Z5333,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2050,(R Z6586 u94 94),Z2050,Z2050⟩,⟨Z2811,(R (R Z7684 u64 64) u88 88),Z2811,Z2811⟩⟩,⟨⟨(R u14 Z477 14),Z3880,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u92 Z1393 92),(R (R Z5539 u93 93) u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2234 107),Z6865,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2957⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R Z4654 u48 48) u112 112),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1592,(R (R (R Z5745 u48 48) u93 93) u112 112),Z1592,Z1592⟩,⟨(R u113 Z2512 113),(R Z7411 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R Z5044 u124 124),Z1095,Z1095⟩,⟨Z1885,Z6334,Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R Z7579 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z3737,Z328,Z328⟩,⟨Z1213,Z5386,Z1213,Z1213⟩,⟨Z2085,Z6682,Z2085,Z2085⟩,⟨Z2834,(R Z7732 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4103 u48 48) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1467,(R (R (R Z5593 u48 48) u90 90) u112 112),Z1467,Z1467⟩,⟨(R u107 Z2277 107),(R Z7138 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u43 Z3002 43)⟩,⟨⟨Z922,(R (R Z4708 u48 48) u112 112),Z922,Z922⟩,⟨Z1625,(R (R Z5782 u48 48) u112 112),Z1625,Z1625⟩,⟨(R u49 Z2530 49),(R Z7431 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3246⟩⟩,⟨⟨⟨Z172,Z3579,Z172,Z172⟩,⟨(R u70 Z1140 70),(R Z5247 u93 93),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1964,(R Z6414 u94 94),Z1964,Z1964⟩,⟨Z2760,(R Z7622 u64 64),Z2760,Z2760⟩⟩,⟨⟨Z349,Z3813,Z349,Z349⟩,⟨Z1255,(R Z5434 u90 90),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6793,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,(R Z7788 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u92 Z605 92),(R Z4328 u93 93),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1526,(R (R (R Z5638 u48 48) u90 90) u112 112),Z1526,Z1526⟩,⟨(R u109 Z2322 109),(R Z7206 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z970,Z4816,Z970,Z970⟩,⟨Z1755,(R (R Z5838 u48 48) u112 112),Z1755,Z1755⟩,⟨(R u49 Z2577 49),(R Z7467 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z3315 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,(R (R Z4835 u90 90) u124 124),Z983,Z983⟩,⟨Z1774,(R (R Z5853 u48 48) u112 112),Z1774,Z1774⟩,⟨(R u113 Z2602 113),Z7479,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z177,Z3596,Z177,Z177⟩,⟨Z1151,(R Z5262 u93 93),Z1151,Z1151⟩,⟨Z1981,Z6430,Z1981,Z1981⟩,⟨Z2769,(R Z7637 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z358 16),Z3823,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5442 u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2178,Z6804,Z2178,Z2178⟩,⟨Z2867,(R (R Z7795 u64 64) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4356,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1532,(R (R (R Z5646 u48 48) u90 90) u112 112),Z1532,Z1532⟩,⟨(R u109 Z2327 109),(R (R Z7229 u88 88) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨(R u92 Z1017 92),(R (R (R Z4895 u48 48) u112 112) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1833,Z6012,Z1833,Z1833⟩,⟨Z2647,(R Z7510 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3658,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1173,Z5301,Z1173,Z1173⟩,⟨Z2022,(R Z6480 u88 88),Z2022,Z2022⟩,⟨Z2790,(R (R Z7672 u64 64) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z437 65),Z3862,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1333 u28 28),(R (R Z5501 u48 48) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2217 43),(R Z6849 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z774 u80 80),(R (R Z4496 u48 48) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1581,(R (R (R Z5712 u48 48) u93 93) u112 112),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7270,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1063,(R (R Z4997 u48 48) u112 112),Z1063,Z1063⟩,⟨Z1870,Z6227,Z1870,Z1870⟩,⟨(R Z2678 u124 124),Z7552,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u70 Z296 70),Z3710,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1202,(R Z5346 u90 90),Z1202,Z1202⟩,⟨Z2059,(R (R Z6599 u64 64) u94 94),Z2059,Z2059⟩,⟨Z2818,(R Z7700 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R Z507 u78 78),Z3885,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1404,Z5547,Z1404,Z1404⟩,⟨(R u107 Z2240 107),(R Z7073 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2965⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4693 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1607,(R (R Z5763 u48 48) u112 112),Z1607,Z1607⟩,⟨(R u113 Z2517 113),Z7418,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3211⟩⟩,⟨⟨⟨Z139,Z3550,Z139,Z139⟩,⟨Z1102,(R (R Z5050 u48 48) u112 112),Z1102,Z1102⟩,⟨Z1890,Z6352,Z1890,Z1890⟩,⟨(R u113 Z2725 113),(R Z7599 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z333,Z3767,Z333,Z333⟩,⟨Z1218,Z5399,Z1218,Z1218⟩,⟨(R Z2096 u112 112),(R Z6739 u94 94),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2839,(R (R Z7775 u64 64) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4235 u48 48) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1487,(R Z5608 u90 90),Z1487,Z1487⟩,⟨(R u45 Z2307 45),(R (R Z7144 u64 64) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z934 u90 90),(R (R Z4779 u48 48) u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u92 Z1658 92),(R (R Z5802 u48 48) u112 112),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2551 113),Z7442,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,(R Z4850 u93 93),Z988,Z988⟩,⟨Z1780,(R (R (R Z5863 u48 48) u112 112) u124 124),Z1780,Z1780⟩,⟨(R u113 Z2612 113),(R Z7485 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z184,Z3616,Z184,Z184⟩,⟨Z1155,Z5269,Z1155,Z1155⟩,⟨(R u70 Z1987 70),Z6442,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2775,(R (R Z7653 u88 88) u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z362 16),Z3827,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1306 u93 93),(R Z5458 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2201,Z6810,Z2201,Z2201⟩,⟨Z2872,Z7812,Z2872,Z2872⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4402 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1537,(R (R Z5660 u93 93) u124 124),Z1537,Z1537⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7239 u94 94),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1024 92),Z4925,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1849,(R Z6124 u88 88),Z1849,Z1849⟩,⟨Z2653,Z7517,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z233 65),Z3677,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1188,(R (R Z5306 u48 48) u112 112),Z1188,Z1188⟩,⟨Z2041,(R Z6497 u94 94),Z2041,Z2041⟩,⟨Z2797,(R (R Z7677 u64 64) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨(R Z1382 u28 28),(R Z5509 u90 90),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2225 43),(R Z6853 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R (R Z4536 u48 48) u93 93) u112 112),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1585,(R (R (R Z5720 u48 48) u93 93) u112 112),Z1585,Z1585⟩,⟨(R u49 Z2505 49),Z7398,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3186⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1072,(R (R Z5016 u48 48) u112 112),Z1072,Z1072⟩,⟨Z1877,(R Z6302 u88 88),Z1877,Z1877⟩,⟨(R u49 Z2682 49),(R (R Z7569 u88 88) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨Z1206,(R (R Z5358 u48 48) u112 112),Z1206,Z1206⟩,⟨(R Z2074 u48 48),(R Z6626 u64 64),(R Z2074 u48 48),(R Z2074 u48 48)⟩,⟨Z2822,(R (R Z7704 u64 64) u94 94),Z2822,Z2822⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4010,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u92 Z1447 92),(R (R Z5567 u48 48) u112 112),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2245 43),(R Z7098 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4697 u48 48) u112 112) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1617,Z5773,Z1617,Z1617⟩,⟨Z2522,(R Z7423 u88 88),Z2522,Z2522⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z160,Z3566,Z160,Z160⟩,⟨Z1110,(R (R Z5217 u48 48) u112 112),Z1110,Z1110⟩,⟨(R u109 Z1924 109),Z6386,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2748,(R Z7603 u94 94),Z2748,Z2748⟩⟩,⟨⟨Z340,Z3793,Z340,Z340⟩,⟨Z1222,(R (R (R Z5409 u48 48) u112 112) u124 124),Z1222,Z1222⟩,⟨(R Z2101 u112 112),(R Z6781 u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2844,(R Z7779 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z558 107),(R Z4270 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1491,(R Z5615 u90 90),Z1491,Z1491⟩,⟨(R u109 Z2313 109),Z7189,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z957,Z4792,Z957,Z957⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5810 u48 48) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7455 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,(R (R Z4863 u48 48) u112 112),Z993,Z993⟩,⟨(R u43 Z1789 43),(R (R (R Z5867 u48 48) u112 112) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),Z7493,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z188,Z3632,Z188,Z188⟩,⟨Z1159,Z5276,Z1159,Z1159⟩,⟨Z1996,(R (R Z6458 u88 88) u94 94),Z1996,Z1996⟩,⟨Z2780,(R (R Z7657 u88 88) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z372,Z3831,Z372,Z372⟩,⟨Z1315,(R (R Z5468 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2205,(R Z6821 u88 88),Z2205,Z2205⟩,⟨Z2880,Z7834,Z2880,Z2880⟩⟩,⟨⟨Z724,(R Z4430 u90 90),Z724,Z724⟩,⟨Z1573,(R (R Z5675 u48 48) u112 112),Z1573,Z1573⟩,⟨(R u109 Z2360 109),(R Z7257 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,Z4938,Z1031,Z1031⟩,⟨Z1856,(R Z6168 u64 64),Z1856,Z1856⟩,⟨Z2664,(R Z7533 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u70 Z277 70),Z3683,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1192,(R (R Z5322 u48 48) u112 112),Z1192,Z1192⟩,⟨Z2047,(R Z6577 u94 94),Z2047,Z2047⟩,⟨Z2808,(R (R Z7681 u64 64) u88 88),Z2808,Z2808⟩⟩,⟨⟨(R u14 Z472 14),Z3877,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u92 Z1387 92),(R Z5529 u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2229 107),Z6859,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2949⟩,⟨⟨(R u16 Z785 16),(R (R Z4572 u48 48) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1589,(R (R (R Z5738 u48 48) u93 93) u112 112),Z1589,Z1589⟩,⟨(R u113 Z2509 113),Z7406,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,Z5038,Z1091,Z1091⟩,⟨Z1882,(R Z6316 u94 94),Z1882,Z1882⟩,⟨(R u49 Z2700 49),(R Z7574 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z323,Z3722,Z323,Z323⟩,⟨Z1210,Z5378,Z1210,Z1210⟩,⟨Z2079,(R Z6672 u64 64),Z2079,Z2079⟩,⟨Z2830,(R Z7726 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4032 u48 48) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R Z5579 u48 48) u112 112),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨(R u43 Z2252 43),(R Z7119 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z2997 u90 90)⟩,⟨⟨Z906,(R (R Z4702 u48 48) u112 112),Z906,Z906⟩,⟨(R Z1621 u93 93),(R (R Z5779 u48 48) u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2526 49),(R Z7428 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3241⟩⟩,⟨⟨⟨Z165,Z3574,Z165,Z165⟩,⟨(R u70 Z1127 70),Z5234,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1939,(R Z6402 u88 88),Z1939,Z1939⟩,⟨Z2756,(R Z7617 u64 64),Z2756,Z2756⟩⟩,⟨⟨Z346,Z3800,Z346,Z346⟩,⟨Z1226,(R Z5420 u93 93),Z1226,Z1226⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6789,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,(R Z7784 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z589 u28 28),(R Z4318 u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1523,(R Z5623 u90 90),Z1523,Z1523⟩,⟨(R u109 Z2317 109),Z7198,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z967,Z4809,Z967,Z967⟩,⟨Z1742,(R (R (R Z5829 u48 48) u112 112) u124 124),Z1742,Z1742⟩,⟨Z2574,(R Z7459 u94 94),Z2574,Z2574⟩,(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3437,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1001,Z4885,Z1001,Z1001⟩,⟨(R u107 Z1819 107),Z5976,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2636,(R Z7504 u88 88),Z2636,Z2636⟩⟩,⟨⟨Z192,Z3641,Z192,Z192⟩,⟨Z1164,(R (R Z5293 u48 48) u112 112),Z1164,Z1164⟩,⟨Z2017,(R Z6466 u88 88),Z2017,Z2017⟩,⟨Z2784,(R Z7663 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z386,Z3858,Z386,Z386⟩,⟨Z1325,(R (R Z5483 u48 48) u112 112),Z1325,Z1325⟩,⟨(R u43 Z2212 43),(R Z6830 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2890 u88 88),(R Z7848 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z764,(R (R (R Z4452 u48 48) u90 90) u112 112),Z764,Z764⟩,⟨Z1577,(R (R Z5698 u48 48) u112 112),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7264 u64 64) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3176⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3495,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1044,(R (R Z4961 u48 48) u112 112),Z1044,Z1044⟩,⟨Z1864,Z6214,Z1864,Z1864⟩,⟨Z2673,(R Z7537 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u70 Z289 70),Z3694,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1196 u88 88),(R (R Z5335 u48 48) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2052,(R Z6588 u94 94),Z2052,Z2052⟩,⟨Z2812,(R (R Z7686 u64 64) u88 88),Z2812,Z2812⟩⟩,⟨⟨(R u14 Z478 14),Z3881,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u92 Z1394 92),(R Z5541 u93 93),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2235 107),Z6869,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2958⟩,⟨⟨(R u16 Z794 16),(R (R Z4656 u48 48) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1603,(R (R (R Z5746 u48 48) u93 93) u112 112),Z1603,Z1603⟩,⟨(R u113 Z2513 113),Z7412,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,Z5046,Z1096,Z1096⟩,⟨Z1886,Z6336,Z1886,Z1886⟩,⟨(R u113 Z2714 113),Z7584,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z329,Z3739,Z329,Z329⟩,⟨Z1214,Z5389,Z1214,Z1214⟩,⟨Z2087,(R Z6688 u64 64),Z2087,Z2087⟩,⟨Z2835,(R Z7771 u94 94),Z2835,Z2835⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4104 u48 48) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1468,(R Z5594 u90 90),Z1468,Z1468⟩,⟨(R u45 Z2298 45),(R Z7139 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z930 u90 90),(R (R Z4746 u48 48) u112 112),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1627,Z5785,Z1627,Z1627⟩,⟨(R u49 Z2531 49),(R Z7432 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3250⟩⟩,⟨⟨⟨Z173,Z3589,Z173,Z173⟩,⟨(R (R Z1143 u88 88) u94 94),Z5248,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z1965 u6 6),(R Z6416 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2762,Z7623,Z2762,Z2762⟩⟩,⟨⟨Z350,Z3817,Z350,Z350⟩,⟨Z1258,(R Z5437 u90 90),Z1258,Z1258⟩,⟨Z2155,(R Z6794 u88 88),Z2155,Z2155⟩,⟨(R Z2861 u64 64),(R (R Z7790 u64 64) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4349 u48 48) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u14 Z1527 14),(R Z5641 u90 90),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u109 Z2323 109),(R Z7215 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3105⟩,⟨⟨Z971,Z4817,Z971,Z971⟩,⟨Z1756,(R (R Z5843 u48 48) u112 112),Z1756,Z1756⟩,⟨(R u49 Z2578 49),Z7470,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z3316 u112 112) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37968 ok37968)
