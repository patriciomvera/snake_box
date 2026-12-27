import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s39040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 801734202898137130) (lf 57349)) (node (lf 3959660571) (lf 13087752250) (lf 3959660571) (lf 3959660571)) (node (lf 117111478853765) (lf 112160789856286) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345441489) (lf 130856850292846) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 40133852209157) (lf 3277113) (lf 1153055656032239652) (lf 40133852209157)) (node (lf 8412526040113556504708) (lf 7526983229984559317008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249052440094493458444) (lf 123157382692916) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15503777959) (lf 1152998479547695112) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794827) (lf 3228003) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289920812058490978322) (lf 94568201519128) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132506252353737) (lf 131955623329876) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 9002677717688710758412) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190509587) (lf 864780748853870616) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126004372998078634) (lf 1008905279020367900) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8120967257) (lf 1004407179635572744) (lf 8120967257) (lf 8120967257)) (node (lf 8523833451) (lf 7231871352502177021966) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1597575) (lf 3391763) (lf 1044932980823097394) (lf 1597575)) (node (lf 10551960982613777367054) (lf 15033983072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 8265006123018195828766) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 140752454991910) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3522881) (lf 828760191729549360) (lf 110511187370117)) (node (lf 15637717129) (lf 116557896908816) (lf 15637717129) (lf 15637717129)) (node (lf 100948774286038799349235726) (lf 9371810779537410097204) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255299691) (lf 765699906710355976) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671480967) (lf 3441009) (lf 10671480967) (lf 10671480967)) (node (lf 64324987412501) (lf 139648178307096) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 954865383637680186) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 7231862344203410636812) (lf 16175145169) (lf 16175145169))) (node (node (lf 810731505810817156) (lf 105564055535644) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956063) (lf 918836583665713180) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 122604942131212) (lf 1007699) (lf 1007699)) (node (lf 2056437) (lf 8560226076996030562318) (lf 2056437) (lf 2056437)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 1098992669026058320) (lf 4630683653)) (node (lf 106113677910161) (lf 1080966176089964602) (lf 106113677910161) (lf 106113677910161)) (node (lf 128106595147973) (lf 12081004596) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 130856849883184) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 3391821) (lf 140753863868464) (lf 10403029131)) (node (lf 102815948431499) (lf 8855446040869469945872) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523155985) (lf 116560715481146) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974477) (lf 7674593206973476683784) (lf 1974477) (lf 1974477))) (node (node (lf 10035389073414974177288) (lf 3219847) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025317) (lf 7822320290746845429784) (lf 134702591025317) (lf 134702591025317)) (node (lf 778329) (lf 8855365002464456196160) (lf 778329) (lf 778329)) (node (lf 13724918087124272316468) (lf 1153019370537369612) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 711652314142883974) (lf 864780749256523806) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362592313) (lf 954875276826345500) (lf 4362592313) (lf 4362592313)) (node (lf 2056395) (lf 1004407180038225934) (lf 2056395) (lf 2056395)) (node (lf 141304358887615) (lf 9002749779680795328532) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1543626759) (lf 3195179) (lf 140748494602276) (lf 1543626759)) (node (lf 417827) (lf 1080980471888609364) (lf 417827) (lf 417827)) (node (lf 7181279307) (lf 954865387127341114) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 1071979320820219984) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797112474236461066) (lf 3424599) (lf 1153049060707205182) (lf 9887797112474236461066)) (node (lf 12819161231) (lf 7379409281792660979736) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192721) (lf 123158724870216) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541573198) (lf 7674728314962298044424) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 936828446616682632) (lf 13087408144) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526453) (lf 927828389891653660) (lf 12953526453) (lf 12953526453)) (node (lf 1728711) (lf 8855446073854818779212) (lf 1728711) (lf 1728711)) (node (lf 8523800691) (lf 9002677718788222386190) (lf 8523800691) (lf 8523800691))) (node (node (lf 119307817394325) (lf 123158389948512) (lf 119307817394325) (lf 119307817394325)) (node (lf 581699) (lf 954857689606422558) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 140752454844436) (lf 1826911) (lf 1826911)) (node (lf 1157564758318907584) (lf 1153055654958497812) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 97867272699952) (lf 155655)) (node (lf 12550660251) (lf 13087801408) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 131951999451166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191888) (lf 1004396186398179364) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9740205143286557491204) (lf 3277117) (lf 1153022670817132582) (lf 9740205143286557491204)) (node (lf 1324114368157466630) (lf 1080958478233501712) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13758980293) (lf 7379535397975390371892) (lf 13758980293) (lf 13758980293)) (node (lf 66527500755017) (lf 639585917098639368) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9961593097067841052678) (lf 3178857) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 133602810945683) (lf 8855247886883911794712) (lf 133602810945683) (lf 133602810945683)) (node (lf 8855446076609906966728) (lf 15033368672) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856716849) (lf 765699906978791436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190509573) (lf 954870333587488792) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227823600260169882) (lf 12482723868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901657) (lf 1004417075240370184) (lf 8120901657) (lf 8120901657)) (node (lf 13946306040905086091322) (lf 936826793187737614) (lf 13946306040905086091322) (lf 13946306040905086091322)))) (node (node (node (lf 1335443) (lf 3375385) (lf 855785095008075832) (lf 1335443)) (node (lf 88521357582479) (lf 16107724912) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729259987013) (lf 9371846796239801221150) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 1004410480452206634) (lf 1876131) (lf 1876131))) (node (node (lf 13490069641) (lf 3260741) (lf 140749836845104) (lf 13490069641)) (node (lf 127554490237064) (lf 139647641436176) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912858300559) (lf 9371846808334429126708) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925323) (lf 855771899257929736) (lf 1925323) (lf 1925323))) (node (node (lf 7600770206283894702214) (lf 3178869) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325255864357) (lf 7600896311467144855576) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 7527172407557188288576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8255348851) (lf 1153011673955860492) (lf 8255348851) (lf 8255348851))) (node (node (lf 954862087250813060) (lf 112163272884252) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953575611) (lf 102262634922012) (lf 12953575611) (lf 12953575611)) (node (lf 1007643) (lf 1004417075508805644) (lf 1007643) (lf 1007643)) (node (lf 2007261) (lf 1153049057485979662) (lf 2007261) (lf 2007261)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 140753058922600) (lf 11074084997)) (node (lf 123705863905425) (lf 918839888039215168) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455598217) (lf 1008905284121002036) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 140752455090226) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3539277) (lf 1153025970157371442) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 864774695634042904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 139650460008506) (lf 62128917192783) (lf 62128917192783)) (node (lf 1876141) (lf 882780298319101960) (lf 1876141) (lf 1876141))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098979476296319140) (lf 918817894920978456) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 680007) (lf 9371900858127027437632) (lf 680007) (lf 680007)) (node (lf 16443662549) (lf 7674701295563557027852) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330428896601853558792) (lf 954852741804097566) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1441187619047669808) (lf 954876376337989660) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321749) (lf 1071979316391034894) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 140747420860436) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 1153019372147982372) (lf 10134560903)) (node (lf 1466531) (lf 123158389522528) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 1080973873275338824) (lf 13893214411) (lf 13893214411)) (node (lf 7449927751) (lf 1099005867393450088) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 3391835) (lf 9003056050843736145988) (lf 95117487743109)) (node (lf 104465014505614) (lf 8264852997332330070040) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912858316945) (lf 113263388508236) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735783) (lf 1153035862943596552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 1080971122617221136) (lf 1204243) (lf 1204243)) (node (lf 105565532881048) (lf 86869471903772) (lf 105565532881048) (lf 105565532881048)) (node (lf 2023647) (lf 8855446078252865290324) (lf 2023647) (lf 2023647)) (node (lf 66528440393833) (lf 882793497424855054) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 119307817394313) (lf 12080930868) (lf 119307817394313) (lf 119307817394313)) (node (lf 1663171) (lf 98966650126366) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 14161281072) (lf 778271) (lf 778271)) (node (lf 3219847) (lf 828752502127525924) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 114359947362352) (lf 1106053)) (node (lf 1946378253) (lf 13690830915) (lf 1946378253) (lf 1946378253)) (node (lf 5302198343) (lf 7527109338470707314718) (lf 5302198343) (lf 5302198343)) (node (lf 9445746397715736690848) (lf 1071979317867429924) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9731907719) (lf 3244351) (lf 140748897255466) (lf 9731907719)) (node (lf 12416508069) (lf 7379508356586416799760) (lf 12416508069) (lf 12416508069)) (node (lf 14027432077) (lf 837768494790950964) (lf 14027432077) (lf 14027432077)) (node (lf 13282196226605860044900) (lf 8781289765007005958152) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731956871) (lf 3162479) (lf 9731956871) (lf 9731956871)) (node (lf 1089970077883973778) (lf 105563317338136) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8855446076609906933904) (lf 17046683768) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1657386792661942320) (lf 882793497290637324) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 83418980840616371454885892) (lf 89620801110044) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362510365) (lf 13825064988) (lf 4362510365) (lf 4362510365)) (node (lf 15101272265) (lf 140752454746120) (lf 15101272265) (lf 15101272265)) (node (lf 2056379) (lf 9002812826777043746830) (lf 2056379) (lf 2056379)))) (node (node (node (lf 872488965) (lf 3490073) (lf 936853186835775550) (lf 872488965)) (node (lf 8191075032088930599054) (lf 1597560) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 8855364983772758523934) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 1099000916034355242) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3375433) (lf 1044942872669356080) (lf 1006739467)) (node (lf 58827831861259) (lf 7527136352371890192400) (lf 58827831861259) (lf 58827831861259)) (node (lf 8191291231262545068174) (lf 9371900851529957670964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 1071944681372106760) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 3375481) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 837753101628162072) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 9371846814931498893376) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 828739301008605196) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910023) (lf 139648916504604) (lf 1677910023) (lf 1677910023)) (node (lf 17114341567) (lf 105561169854492) (lf 17114341567) (lf 17114341567)) (node (lf 2056413) (lf 140752454778892) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902398014) (lf 936836693356052500) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 1153012775078117412) (lf 13221601413)) (node (lf 1008894837821472912) (lf 1144019869408149568) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443769540) (lf 13423181896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 1098994319904112696) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 1153029269094957112) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 954846689523630104) (lf 11611185293) (lf 11611185293)) (node (lf 62127843418185) (lf 116561118134336) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 140746615554056) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 3506559) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 954846691940007960) (lf 1515577) (lf 1515577)) (node (lf 581655) (lf 918844283200045128) (lf 581655) (lf 581655)) (node (lf 16443547829) (lf 1153029266142167052) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330573028832560988168) (lf 1144003926154002462) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 141300197695649) (lf 116556286296092) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241820701) (lf 122606285127700) (lf 6241820701) (lf 6241820701)) (node (lf 17249067233) (lf 9002839851673342902292) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 7674701308757696561188) (lf 13355835527)) (node (lf 1315106069256880132) (lf 774702708455309328) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893197963) (lf 123156846018656) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 720652915320127496) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 3408225) (lf 1153049061915164752) (lf 918813498284261508)) (node (lf 130854635749518) (lf 810742501127651352) (lf 130854635749518) (lf 130854635749518)) (node (lf 132506252353743) (lf 13691191372) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 6124958620587021942796) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 734173610880778264) (lf 10134659219) (lf 10134659219)) (node (lf 4228341787) (lf 109962706092060) (lf 4228341787) (lf 4228341787)) (node (lf 2023575) (lf 1004379691844468744) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466164312) (lf 1098966279539032078) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7969822190145161576596) (lf 107214464286772) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55531042054213) (lf 7600869293167915466782) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826975) (lf 122607895838776) (lf 1826975) (lf 1826975)) (node (lf 3326211) (lf 1071946882005975076) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 17181179952) (lf 1597573)) (node (lf 34636696838159) (lf 14228676692) (lf 34636696838159) (lf 34636696838159)) (node (lf 5302181895) (lf 9371783745845017919518) (lf 5302181895) (lf 5302181895)) (node (lf 876647) (lf 1004410480183771174) (lf 876647) (lf 876647))) (node (node (lf 13490004103) (lf 3408193) (lf 1153025969620500522) (lf 13490004103)) (node (lf 15637880999) (lf 105562780467216) (lf 15637880999) (lf 15637880999)) (node (lf 1695823) (lf 7822284277342989189172) (lf 1695823) (lf 1695823)) (node (lf 15638241481) (lf 7674512142180183867400) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892722831) (lf 3285391) (lf 13892722831) (lf 13892722831)) (node (lf 3825639475) (lf 116558433779736) (lf 3825639475) (lf 3825639475)) (node (lf 1745107) (lf 8855301948771138011194) (lf 1745107) (lf 1745107)) (node (lf 17248952559) (lf 1098966279404814348) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516071190661) (lf 286748) (lf 99516071190661) (lf 99516071190661)) (node (lf 173727132581916) (lf 983068) (lf 173727132581916) (lf 173727132581916)) (node (lf 761931) (lf 122606285062156) (lf 761931) (lf 761931)) (node (lf 16846315707) (lf 1153025967741452302) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3440925) (lf 936856485370658884) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 17047249022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135164195684672269221896) (lf 954849990474891294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1597603) (lf 116011630624816) (lf 1597603) (lf 1597603))) (node (node (lf 2885804043) (lf 3244363) (lf 1098992666072973360) (lf 2885804043)) (node (lf 10994736881380117200906) (lf 8265060158517142978576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 105565599039546) (lf 1712209) (lf 1712209)) (node (lf 1925293) (lf 738665108900970504) (lf 1925293) (lf 1925293))) (node (node (lf 26939175837705) (lf 3473785) (lf 26939175837705) (lf 26939175837705)) (node (lf 99517816152213) (lf 7600923333064909127704) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 8855355995265201438784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 1071933684510490636) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 10940039198) (lf 10671562903) (lf 10671562903)) (node (lf 140200551866527) (lf 1008916274136809500) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826971) (lf 1004396184921784334) (lf 1826971) (lf 1826971)) (node (lf 141304358985975) (lf 738671705970737172) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 882795691481890852) (lf 7231862348606289805445)) (node (lf 1008911880453030032) (lf 1144026463994478627) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560262142083443769480) (lf 15033794656) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 1044957721847988286) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559941) (lf 3424597) (lf 1153049060304551992) (lf 15944059559941)) (node (lf 16040419495) (lf 6641539518842936737816) (lf 16040419495) (lf 16040419495)) (node (lf 62127843418129) (lf 139650862661696) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438324303) (lf 9002839845076273135624) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114909770817677) (lf 94567664214032) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524816023577) (lf 837756396002066460) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827033) (lf 9371954905720602493000) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 1153035863212032012) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929289) (lf 1409187) (lf 88520954929289) (lf 88520954929289)) (node (lf 1153027620231119008) (lf 1144046255204073500) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843421) (lf 1004407180440879124) (lf 1843421) (lf 1843421)) (node (lf 17248952545) (lf 8781587009179482718228) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13745036271623) (lf 3326259) (lf 8781532974780047196196) (lf 13745036271623)) (node (lf 15369347237) (lf 918813493921284112) (lf 15369347237) (lf 15369347237)) (node (lf 44535388872717) (lf 109963242962996) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 7010393326728413020168) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 167133284016144) (lf 927836091439497240) (lf 167133284016144) (lf 167133284016144)) (node (lf 114912724066449) (lf 131955220676686) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773452495) (lf 7674485122781442850828) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013756563) (lf 10939990040) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 864790088797028380) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 1004392885984198664) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543862660726840) (lf 7231862345302922264590) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269787) (lf 1144021519816441908) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 9371756724247253647390) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 116012436684880) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 855775199403425830) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 855777398426681386) (lf 90117)) (node (lf 3959676955) (lf 12885426211) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 113260301500446) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709622460577) (lf 17181179987) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 40133852274697) (lf 3178813) (lf 936839987327270950) (lf 40133852274697)) (node (lf 161630826807302) (lf 810742500590780432) (lf 161630826807302) (lf 161630826807302)) (node (lf 12249052438445024641036) (lf 131953475846196) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9076870068535266164902) (lf 720654014831771656) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961376916589078724614) (lf 3260771) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 92487031319405306755432466) (lf 98966247473176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085524113) (lf 14228062292) (lf 123709085524113) (lf 123709085524113)) (node (lf 1974385) (lf 1153002877862707212) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 878307490654584856) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998078618) (lf 1080962874132037660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288921) (lf 936823494854443016) (lf 6510288921) (lf 6510288921)) (node (lf 8523833403) (lf 828740400520232974) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1204363) (lf 3178773) (lf 1071954578587369522) (lf 1204363)) (node (lf 88521357615255) (lf 16107044899) (lf 88521357615255) (lf 88521357615255)) (node (lf 15503843527) (lf 9371810767442782191646) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 122606955397162) (lf 1892581) (lf 1892581))) (node (node (lf 13490004101) (lf 3547567) (lf 140749434142768) (lf 13490004101)) (node (lf 15637880969) (lf 123154966773776) (lf 15637880969) (lf 15637880969)) (node (lf 100949364644900102929465358) (lf 7527172400960118521908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960491) (lf 87970057420808) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955783) (lf 3457393) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639461) (lf 7084387477402337886232) (lf 3825639461) (lf 3825639461)) (node (lf 51132995510293) (lf 9371900854828492554298) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248952529) (lf 7674584201973245181964) (lf 17248952529) (lf 17248952529))) (node (node (lf 954846693886673028) (lf 107215269134364) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705567) (lf 954865381221548060) (lf 69823216705567) (lf 69823216705567)) (node (lf 679963) (lf 950363984375562252) (lf 679963) (lf 679963)) (node (lf 2105589) (lf 9002947934765865107470) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 140751448309840) (lf 4630814725)) (node (lf 123705863954577) (lf 1080971125435793466) (lf 123705863954577) (lf 123705863954577)) (node (lf 110514274869385) (lf 837768498280611892) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 134155384815664) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3440973) (lf 9002839868166017318962) (lf 11476770955)) (node (lf 129205167038635) (lf 810731499300290584) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412361) (lf 123157785346106) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974445) (lf 7674611221371986198536) (lf 1974445) (lf 1974445))) (node (node (lf 10035389090457605750796) (lf 3277179) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702591025301) (lf 8265042148516679974936) (lf 134702591025301) (lf 134702591025301)) (node (lf 729159) (lf 9371873836529263165504) (lf 729159) (lf 729159)) (node (lf 112434528969722038816768052) (lf 7674674273965792755724) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1253401) (lf 918821190502735902) (lf 1253401) (lf 1253401)) (node (lf 4362592305) (lf 1008918473160097820) (lf 4362592305) (lf 4362592305)) (node (lf 1663131) (lf 1004410478573158414) (lf 1663131) (lf 1663131)) (node (lf 140204578824383) (lf 1153011674492731412) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617368583) (lf 3244331) (lf 6789203550022498926628) (lf 2617368583)) (node (lf 1351843) (lf 1144030866671910996) (lf 1351843) (lf 1351843)) (node (lf 5167996939) (lf 1080966176693944378) (lf 5167996939) (lf 5167996939)) (node (lf 7047274567) (lf 140751650029648) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797112474236461060) (lf 3490135) (lf 1153052359242137662) (lf 9887797112474236461060)) (node (lf 16040583335) (lf 7526983234382605828120) (lf 16040583335) (lf 16040583335)) (node (lf 114912858317001) (lf 131954818023496) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584176538450182222) (lf 8560226073697495678984) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 936836693155233932) (lf 837759150552727568) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 106115288703129) (lf 954849988058529820) (lf 106115288703129) (lf 106115288703129)) (node (lf 2023635) (lf 1080976068808933452) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 738678309348737038) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094446217) (lf 139649520484387) (lf 101715094446217) (lf 101715094446217)) (node (lf 614467) (lf 1080958479173025822) (lf 614467) (lf 614467)) (node (lf 794719) (lf 122606553661476) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 747687708834709540) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548871) (lf 3293453) (lf 101165807632432) (lf 548871)) (node (lf 12550627475) (lf 13422362659) (lf 12550627475) (lf 12550627475)) (node (lf 8412670170696942895236) (lf 10604183582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8302034753247350751392) (lf 122606552743972) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9740205143287027277830) (lf 3309885) (lf 1153025969352065062) (lf 9740205143287027277830)) (node (lf 1368199) (lf 98965710602256) (lf 1368199) (lf 1368199)) (node (lf 14027432133) (lf 7600896326860307644468) (lf 14027432133) (lf 14027432133)) (node (lf 66528037642341) (lf 7010402333927667777544) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 87420906365067) (lf 3211625) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213598867) (lf 810731503863889944) (lf 133603213598867) (lf 133603213598867)) (node (lf 8265082710607389065360) (lf 139653010145376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129454063665) (lf 87970325856268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 1080971123154092056) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362559541) (lf 12885426204) (lf 4362559541) (lf 4362559541)) (node (lf 15101272277) (lf 1044957718224109576) (lf 15101272277) (lf 15101272277)) (node (lf 2089211) (lf 1044913185855242254) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3408153) (lf 936849888300892216) (lf 1597587)) (node (lf 105014166282383) (lf 983075) (lf 105014166282383) (lf 105014166282383)) (node (lf 40136939708425) (lf 8855355976573503766558) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 1004417077522071594) (lf 1990887) (lf 1990887))) (node (node (lf 13490135177) (lf 3293509) (lf 936853181466918960) (lf 13490135177)) (node (lf 1044936279761125512) (lf 7527109330774125920272) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 131405666967695) (lf 8855355988668131672116) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925291) (lf 882793497022201864) (lf 1925291) (lf 1925291))) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (node (lf 3557072917) (lf 7822257240352062128152) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632852) (lf 7600959383852160712768) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 7010510422517748121612) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 113260637044764) (lf 1237015) (lf 1237015)) (node (lf 106115691405471) (lf 918839882200645660) (lf 106115691405471) (lf 106115691405471)) (node (lf 104576584825608356753915930) (lf 1044957718492545036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140754267570396) (lf 1153052356020912142) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 140753461575790) (lf 13221568645)) (node (lf 123708011454617) (lf 954870336271843392) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107668906181) (lf 98967590207540) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908965) (lf 1004407182856798264) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 3359055) (lf 1153035865762168882) (lf 13624270987)) (node (lf 95119232770189) (lf 900803493189877784) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412305) (lf 109964048269376) (lf 53331750412305) (lf 53331750412305)) (node (lf 15369609389) (lf 936823494652854280) (lf 15369609389) (lf 15369609389))) (node (node (lf 88520417992845) (lf 3408255) (lf 88520417992845) (lf 88520417992845)) (node (lf 1098979476296319124) (lf 9371864807339775852568) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 679959) (lf 9371954901322555981888) (lf 679959) (lf 679959)) (node (lf 16443662517) (lf 1153025967607234572) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330573011789929414664) (lf 954870333990141982) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691389089) (lf 1008919572671741980) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321741) (lf 1099000914155307022) (lf 6510321741) (lf 6510321741)) (node (lf 9445881518900173848766) (lf 7010564470111323176980) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 7010591500505180471332) (lf 13355786375)) (node (lf 1351717) (lf 1144037463741677664) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 1080976072298594380) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 140753058463827) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 3539291) (lf 1153049061109858372) (lf 112709673787525)) (node (lf 130854635782310) (lf 8855148807692109463576) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085573321) (lf 116561923440716) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 1153049057083326472) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 1144021517400522768) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 1144001175226662940) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 1008922872817385556) (lf 1826967) (lf 1826967)) (node (lf 66528440393785) (lf 936836692953399310) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 119309428072601) (lf 12080144436) (lf 119309428072601) (lf 119309428072601)) (node (lf 1613893) (lf 6862999530218191224862) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 14966587440) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 855774099891798052) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 127554087092272) (lf 1138821)) (node (lf 1946329101) (lf 13691805772) (lf 1946329101) (lf 1946329101)) (node (lf 6912811079) (lf 8264979101420431556638) (lf 6912811079) (lf 6912811079)) (node (lf 843877) (lf 140752454975524) (lf 843877) (lf 843877))) (node (node (lf 110510650499207) (lf 3277119) (lf 1153019372550635562) (lf 110510650499207)) (node (lf 11208532105) (lf 8855247882485865283600) (lf 11208532105) (lf 11208532105)) (node (lf 14832738501) (lf 9371783757939645825076) (lf 14832738501) (lf 14832738501)) (node (lf 13282160193960349040712) (lf 9002650693891923230728) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 113809185431687) (lf 3211631) (lf 113809185431687) (lf 113809185431687)) (node (lf 8929061900174174208146) (lf 109961363914776) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8855446076609772716176) (lf 7379562422871689527354) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488242360368) (lf 936836692819181580) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99516071190675) (lf 107212987154460) (lf 99516071190675) (lf 99516071190675)) (node (lf 1423172670513905692) (lf 14227767324) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 15101272217) (lf 1004380791624548364) (lf 15101272217) (lf 15101272217)) (node (lf 17114816755) (lf 7674674275065304383502) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 1044939577892864062) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 17046683683) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 9371873817837565493278) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 140752455024682) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3408201) (lf 1098986069003108400) (lf 2885787659)) (node (lf 1342104577679573002) (lf 8265006115321614434320) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8781650092566125297806) (lf 1008905280631341108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 1098966279136378888) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854089) (lf 3408249) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973740197) (lf 9371783742546483036184) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 7600977398250670227520) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 855760899175481356) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563219) (lf 139651063988252) (lf 2080563219) (lf 2080563219)) (node (lf 140200686117023) (lf 1144019866924613660) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810587) (lf 1004384090293698574) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 1071944682177413140) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 7674611236765148987428) (lf 11074183301)) (node (lf 1008911880453079192) (lf 1144021520621748288) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7969930299079227113608) (lf 13691617356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007269) (lf 140752455139384) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 3539279) (lf 8560226100085774745656) (lf 1155085)) (node (lf 95119165653132) (lf 1080947480969052184) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535388905489) (lf 123158187999296) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574827) (lf 7674647250169005228040) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114909770817679) (lf 3539327) (lf 114909770817679) (lf 114909770817679)) (node (lf 35737953542169) (lf 1008889887468552216) (lf 35737953542169) (lf 35737953542169)) (node (lf 974871) (lf 8265069196502723313736) (lf 974871) (lf 974871)) (node (lf 16443416757) (lf 8560226075896518934540) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330573028832560971784) (lf 1144021518340046878) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115624272032) (lf 1144030862041055260) (lf 106115624272032) (lf 106115624272032)) (node (lf 6241755165) (lf 1004396185324437524) (lf 6241755165) (lf 6241755165)) (node (lf 17249067201) (lf 1153022669609173012) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 9002866882067200196644) (lf 13356032135)) (node (lf 10773348927598900822020) (lf 83572547584016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634004080183119200394) (lf 1144037462198173792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577798375) (lf 6051162634893771505672) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401546) (lf 3440993) (lf 1153052362060709992) (lf 918828891648401546)) (node (lf 62126769446929) (lf 11543969816) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085573265) (lf 139651667968076) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773485263) (lf 639588116121894924) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403094675) (lf 878288798956634136) (lf 10403094675) (lf 10403094675)) (node (lf 8254906427) (lf 116559775957020) (lf 8254906427) (lf 8254906427)) (node (lf 9076798002143725928598) (lf 1004380791356112904) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872496543863466164280) (lf 140748226936846) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7969822186296669536392) (lf 1144013269854748707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412128261) (lf 7822230222052832739358) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843297) (lf 122608298491966) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1098968479770247204) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 828760198708920370) (lf 1138823)) (node (lf 10551960965571011592206) (lf 15033172003) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217785703672605851654) (lf 7527136360068471586846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 1004417077253636134) (lf 942183) (lf 942183))) (node (node (lf 84122371432581) (lf 3440961) (lf 7674728333653995716650) (lf 84122371432581)) (node (lf 15637733513) (lf 109960827043856) (lf 15637733513) (lf 15637733513)) (node (lf 61028331806735) (lf 8265006135112823734324) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175145161) (lf 1153002877594271752) (lf 16175145161) (lf 16175145161))) (node (node (lf 10671480971) (lf 3342703) (lf 10671480971) (lf 10671480971)) (node (lf 3557187621) (lf 123155503644696) (lf 3557187621) (lf 3557187621)) (node (lf 1728707) (lf 9371864826031473524794) (lf 1728707) (lf 1728707)) (node (lf 16175194321) (lf 140748226920460) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108257235077) (lf 1335324) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 17046683676) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 1004392886252634124) (lf 1007709) (lf 1007709)) (node (lf 16846250171) (lf 7674728318260832927758) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483134469) (lf 3473693) (lf 140750643003460) (lf 2483134469)) (node (lf 88521357598865) (lf 918836589504331834) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135754527527676485877768) (lf 9371900839435329765406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 122608700391472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885902347) (lf 3293515) (lf 140751447654448) (lf 2885902347)) (node (lf 12550774955) (lf 8855355968876922372112) (lf 12550774955) (lf 12550774955)) (node (lf 44535523156041) (lf 109963645616186) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772262573) (lf 7231862342004387381256) (lf 15772262573) (lf 15772262573))) (node (node (lf 44531361882121) (lf 3506553) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 7822284261949826400280) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 9371864829330008408128) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528306159701) (lf 140746883989516) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893319) (lf 10603749406) (lf 10268893319) (lf 10268893319)) (node (lf 17114325151) (lf 1080973869248479260) (lf 17114325151) (lf 17114325151)) (node (lf 1728715) (lf 122605076348942) (lf 1728715) (lf 1728715)) (node (lf 141304358985967) (lf 6567779561946705330196) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1105927) (lf 3227943) (lf 936838887815643172) (lf 1105927)) (node (lf 303139) (lf 1144026468625399884) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 16107536496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 1071979319612260414) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 3473749) (lf 1153052358839484472) (lf 42333143965709)) (node (lf 12819193999) (lf 86871619387416) (lf 12819193999) (lf 12819193999)) (node (lf 62128917192777) (lf 112163608428616) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291535) (lf 1153022668803866632) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114909770817673) (lf 9663963152) (lf 114909770817673) (lf 114909770817673)) (node (lf 1405158271937314840) (lf 864777994168942620) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1777863) (lf 1080973869785677896) (lf 1777863) (lf 1777863)) (node (lf 8121147507) (lf 1153049057351761932) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715631349911) (lf 1409091) (lf 101715631349911) (lf 101715631349911)) (node (lf 140750441873568) (lf 810742501530304542) (lf 140750441873568) (lf 140750441873568)) (node (lf 14832804045) (lf 1004410478975811604) (lf 14832804045) (lf 14832804045)) (node (lf 17248952513) (lf 1153035863748902932) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 40133852209159) (lf 3178809) (lf 8560226089090658467876) (lf 40133852209159)) (node (lf 12148056197) (lf 774706006990241808) (lf 12148056197) (lf 12148056197)) (node (lf 12249052440094493458500) (lf 112162266251316) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040911047) (lf 7231754255613330292744) (lf 16040911047) (lf 16040911047))) (node (node (lf 17043571204107) (lf 3539297) (lf 17043571204107) (lf 17043571204107)) (node (lf 1369155863667154960) (lf 954857689203769368) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 132506252353741) (lf 13825409102) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 8781289767206029213708) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 10201096216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 900818886352863260) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 1004393985495842824) (lf 8120901717) (lf 8120901717)) (node (lf 13872496542763149099064) (lf 7674584203072756809742) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2080612379) (lf 12482723875) (lf 2080612379) (lf 2080612379)) (node (lf 117111747322053) (lf 102265185058846) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 122609506451536) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3383707) (lf 936839992696242214) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 882798996190953514) (lf 155653)) (node (lf 10671579283) (lf 12886237248) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 116558836432926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345441441) (lf 17181696160) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 9739988966106397196292) (lf 3195197) (lf 140748628820006) (lf 9739988966106397196292)) (node (lf 161635054706722) (lf 11543904272) (lf 161635054706722) (lf 161635054706722)) (node (lf 12249052440094493409292) (lf 12080578612) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1908841) (lf 6051171642093026263048) (lf 1908841) (lf 1908841))) (node (node (lf 9961593089371192508422) (lf 3309923) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 102816485367955) (lf 7084360455804573614104) (lf 102816485367955) (lf 102816485367955)) (node (lf 132505178546321) (lf 139652204838996) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913489) (lf 738678309214519308) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998013082) (lf 98964099989532) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120901705) (lf 950373879711924232) (lf 8120901705) (lf 8120901705)) (node (lf 8255332411) (lf 855761998687109134) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1335435) (lf 3195157) (lf 1098976176351641650) (lf 1335435)) (node (lf 88521357615247) (lf 16107462768) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893165191) (lf 7600959365160463040542) (lf 13893165191) (lf 13893165191)) (node (lf 1990885) (lf 1004403883382341674) (lf 1990885) (lf 1990885))) (node (node (lf 10268844169) (lf 3178821) (lf 936849882931986480) (lf 10268844169)) (node (lf 101166211170440) (lf 131951059927056) (lf 101166211170440) (lf 101166211170440)) (node (lf 100949364644900102929432590) (lf 7822320306140008218676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958123) (lf 801728703729385480) (lf 1958123) (lf 1958123))) (node (node (lf 13892706439) (lf 3482023) (lf 13892706439) (lf 13892706439)) (node (lf 3825639445) (lf 7379535382582227583000) (lf 3825639445) (lf 3825639445)) (node (lf 64327135043605) (lf 1008908579166224442) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731804368) (lf 8560027917512914272268) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 954862087250813074) (lf 109964249595932) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1432179870104240158) (lf 1008908577555300380) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1007691) (lf 1004407179904008204) (lf 1007691) (lf 1007691)) (node (lf 17248985309) (lf 1153035863346249742) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 1071984265401319528) (lf 9463472261)) (node (lf 123708011454623) (lf 102265521111098) (lf 123708011454623) (lf 123708011454623)) (node (lf 119311039013061) (lf 864790096044884020) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564549) (lf 17181696048) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3457357) (lf 1153022671622438962) (lf 13624254603)) (node (lf 12550758539) (lf 10200776728) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434569) (lf 131953878499386) (lf 62127843434569) (lf 62127843434569)) (node (lf 16174915757) (lf 828737101985349640) (lf 16174915757) (lf 16174915757))) (node (node (lf 10035389090457605750792) (lf 3416479) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322458773) (lf 7600977376260437671960) (lf 134702322458773) (lf 134702322458773)) (node (lf 974937) (lf 8265096213702441074752) (lf 974937) (lf 974937)) (node (lf 13724904574675183108148) (lf 9002839847275296391180) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301641) (lf 918841536971112478) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356228145) (lf 1080976068271767580) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056347) (lf 1004417075643023374) (lf 2056347) (lf 2056347)) (node (lf 9445881521099734106334) (lf 828743699055116308) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617434119) (lf 3260715) (lf 7010564478907416199204) (lf 2617434119)) (node (lf 1368227) (lf 1080987068958376032) (lf 1368227) (lf 1368227)) (node (lf 5302214667) (lf 1144019870012129344) (lf 5302214667) (lf 5302214667)) (node (lf 7047274535) (lf 1071984262045827155) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 3539287) (lf 8781587035567761784900) (lf 95117487743115)) (node (lf 16040386703) (lf 7600770210677578252312) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573325) (lf 13422755912) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735787) (lf 8781587002582412951560) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 936836693155233928) (lf 878307490117713936) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416622745) (lf 1008893184392282140) (lf 12416622745) (lf 12416622745)) (node (lf 1728663) (lf 8855446074954330406990) (lf 1728663) (lf 1728663)) (node (lf 17114783975) (lf 87970460073998) (lf 17114783975) (lf 17114783975))) (node (node (lf 119309428007061) (lf 139651064365182) (lf 119309428007061) (lf 119309428007061)) (node (lf 1614019) (lf 94568604172318) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 122606687879206) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 90170691289124) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 104464342564912) (lf 155659)) (node (lf 12550627467) (lf 13423370312) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172895966150788) (lf 139648580960286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005191840) (lf 1004407181514620964) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9740205143287027277828) (lf 3326269) (lf 1153052357631524902) (lf 9740205143287027277828)) (node (lf 1892519) (lf 6862999522521609830416) (lf 1892519) (lf 1892519)) (node (lf 114912724033677) (lf 7822257255745224917044) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500738633) (lf 7231763262812585050120) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731956875) (lf 3228009) (lf 9731956875) (lf 9731956875)) (node (lf 837768498751226002) (lf 9371756720948718764056) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855378520966094717072) (lf 16107110512) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1657386792662138960) (lf 828750301762093068) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 83417800140907063963435012) (lf 107212585238552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362559517) (lf 13422362652) (lf 4362559517) (lf 4362559517)) (node (lf 14564368585) (lf 1071979315988381704) (lf 14564368585) (lf 14564368585)) (node (lf 2056435) (lf 140747018207246) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 1098979474886524984) (lf 7158066364012550996100)) (node (lf 105014032031895) (lf 1335416) (lf 105014032031895) (lf 105014032031895)) (node (lf 57729259986953) (lf 918821193455861790) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 1044957720505810986) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 140750239547440) (lf 7379382255801213173892)) (node (lf 127555698213000) (lf 8855274904083629555728) (lf 127555698213000) (lf 127555698213000)) (node (lf 131405532717199) (lf 8265096207105371308084) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846282987) (lf 936836692550746120) (lf 16846282987) (lf 16846282987))) (node (node (lf 9346855575561) (lf 3342709) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852171301) (lf 8264979098121896673304) (lf 7852171301) (lf 7852171301)) (node (lf 102762974708232082422267924) (lf 8265042170506912530496) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896947) (lf 1153012773467504652) (lf 7986896947) (lf 7986896947))) (node (node (lf 1677910035) (lf 123156241842204) (lf 1677910035) (lf 1677910035)) (node (lf 140200686117051) (lf 954868679756480540) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827037) (lf 1071979316256817164) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 738678309751390228) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 140753864228980) (lf 10000375941)) (node (lf 123708011454609) (lf 1008911880586788928) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595131529) (lf 12483657786) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 1004417078461595704) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3440975) (lf 1153055656971763762) (lf 11476885643)) (node (lf 11611234469) (lf 918817891967795224) (lf 11611234469) (lf 11611234469)) (node (lf 62127843434513) (lf 112163071557696) (lf 62127843434513) (lf 62127843434513)) (node (lf 1679533) (lf 1044909887320358920) (lf 1679533) (lf 1679533))) (node (node (lf 114908697059469) (lf 3441023) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098977826827436180) (lf 8265096191712208519192) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778263) (lf 9372026958916594040896) (lf 778263) (lf 778263)) (node (lf 134706483601589) (lf 7674728317161321299980) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330573028832560988180) (lf 1080953531370700830) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 141300197744825) (lf 1080977167783411740) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321693) (lf 140752454795278) (lf 6510321693) (lf 6510321693)) (node (lf 9408965512754617893054) (lf 9002812830075578630164) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 9002839860469435924516) (lf 10134610055)) (node (lf 1315079680977813508) (lf 1144046259834699888) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13758980235) (lf 1008922876307046484) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 140753462091886) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552868493) (lf 3318163) (lf 8781695128555888640080) (lf 112711552868493)) (node (lf 130853293572238) (lf 711652312061558808) (lf 130853293572238) (lf 130853293572238)) (node (lf 132505178595529) (lf 123158993305676) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 720654015100207116) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422740499) (lf 89620398440472) (lf 3422740499) (lf 3422740499)) (node (lf 4228341811) (lf 98967589650460) (lf 4228341811) (lf 4228341811)) (node (lf 2023623) (lf 9372026969911710318676) (lf 2023623) (lf 2023623)) (node (lf 66528440295481) (lf 1044923084010487822) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6789122479188201341064) (lf 13087703092) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 46734412161093) (lf 7379508364282998194206) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 97867272970290) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 882795697656070180) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 130852622024752) (lf 1204357)) (node (lf 10478164980977407000588) (lf 13826023502) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4899528711) (lf 8855274911780210950174) (lf 4899528711) (lf 4899528711)) (node (lf 876645) (lf 1004396186532397094) (lf 876645) (lf 876645))) (node (node (lf 10268778631) (lf 3350935) (lf 7674674290458467172394) (lf 10268778631)) (node (lf 15637733541) (lf 9371756716550672252944) (lf 15637733541) (lf 15637733541)) (node (lf 13758931085) (lf 7527136372163099492404) (lf 13758931085) (lf 13758931085)) (node (lf 16175145191) (lf 1152999579059339272) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671497359) (lf 3244399) (lf 10671497359) (lf 10671497359)) (node (lf 1089973376418857106) (lf 112160387203096) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 696403) (lf 7527136375461634375738) (lf 696403) (lf 696403)) (node (lf 1657386792259289136) (lf 1044923083876270092) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 117108257235091) (lf 11544059932) (lf 117108257235091) (lf 117108257235091)) (node (lf 173727132631092) (lf 15033171996) (lf 173727132631092) (lf 173727132631092)) (node (lf 14564270233) (lf 950340894631034892) (lf 14564270233) (lf 14564270233)) (node (lf 17114816747) (lf 9002839848374808018958) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 1071961175657136190) (lf 2483101701)) (node (lf 8191210140627843104910) (lf 17046986878) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 8265096195010743402526) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 122607894986800) (lf 1925283) (lf 1925283))) (node (node (lf 5033271307) (lf 3424585) (lf 140750642249776) (lf 5033271307)) (node (lf 1342130966965346338) (lf 8855301925681393827856) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8781650092566125265038) (lf 9372026952319524274228) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974507) (lf 140748226887688) (lf 1974507) (lf 1974507))) (node (node (lf 44531361898505) (lf 3424633) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740181) (lf 7379562404179991855128) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 7822338327135587500096) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 882782497342357516) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080563207) (lf 107213927727134) (lf 2080563207) (lf 2080563207)) (node (lf 12819325087) (lf 918844280247222300) (lf 12819325087) (lf 12819325087)) (node (lf 1827019) (lf 122606285078542) (lf 1827019) (lf 1827019)) (node (lf 14093884494345342271550) (lf 1098966279941685268) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 1153014974101405732) (lf 13221666949)) (node (lf 1008911880453079184) (lf 918844288233209928) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560226109437932765320) (lf 13825835086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1876165) (lf 1004410481794383934) (lf 1876165) (lf 1876165))) (node (node (lf 15944059559947) (lf 3375445) (lf 8781587028970692018232) (lf 15944059559947)) (node (lf 12819194023) (lf 83570937004056) (lf 12819194023) (lf 12819194023)) (node (lf 62128917192781) (lf 131954281152576) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 1153019370268934152) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520417976457) (lf 878285499884830736) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023605) (lf 1143997876692516888) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038938879508502) (lf 8855365006862502707272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134705544077493) (lf 8781587004781436207116) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88520954929301) (lf 98967590559796) (lf 88520954929301) (lf 88520954929301)) (node (lf 140750441922744) (lf 123153356161052) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101305045) (lf 122605479002132) (lf 15101305045) (lf 15101305045)) (node (lf 141304358904001) (lf 9002893894868871446548) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 1153025969217847332) (lf 7305658333200028598407)) (node (lf 12148121765) (lf 94567663894544) (lf 12148121765) (lf 12148121765)) (node (lf 1679437) (lf 102266661453876) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 630578717843881992) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3473761) (lf 1153055660595642472) (lf 918828891447050372)) (node (lf 167130062790672) (lf 900814493675225112) (lf 167130062790672) (lf 167130062790672)) (node (lf 132505178595473) (lf 116562057658446) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718443) (lf 6789041407241773760524) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 107213927677976) (lf 12013707411) (lf 12013707411)) (node (lf 3959840811) (lf 12080021532) (lf 3959840811) (lf 3959840811)) (node (lf 1777753) (lf 1004384089891045384) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 6125057700878335901710) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969822190145161576584) (lf 1144013272338382900) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681079912863791333380) (lf 8855247890182446678046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 116011631378500) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 140748495519780) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 855781796473192498) (lf 1204359)) (node (lf 10551960982613777399830) (lf 15033720928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 7600923336363444011038) (lf 13893181639) (lf 13893181639)) (node (lf 942187) (lf 1044957720237375526) (lf 942187) (lf 942187))) (node (node (lf 9731907717) (lf 3473729) (lf 1153029268155433002) (lf 9731907717)) (node (lf 12416491657) (lf 112159850332176) (lf 12416491657) (lf 12416491657)) (node (lf 61028197523471) (lf 8855301945472603127860) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080992019110461640) (lf 738678308946083848) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113810124955787) (lf 3375473) (lf 113810124955787) (lf 113810124955787)) (node (lf 3557187605) (lf 131951596797976) (lf 3557187605) (lf 3557187605)) (node (lf 1990867) (lf 8265096210403906191418) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 6125057699778824273932) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136316053) (lf 548892) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356244511) (lf 864793387331960860) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 1004393985764278284) (lf 761883) (lf 761883)) (node (lf 17249034485) (lf 8781532962685419290638) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 1044949473497514064) (lf 4630618117)) (node (lf 106113677910169) (lf 927843788759089210) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485861384) (lf 1008893186003435550) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 122609505796144) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3342667) (lf 140753058463792) (lf 5033517067)) (node (lf 11611234443) (lf 8265069165716397735952) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412365) (lf 112162668904506) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974501) (lf 7674584199774221926408) (lf 1974501) (lf 1974501))) (node (node (lf 44533509398541) (lf 3539321) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573461) (lf 8855301930079440338968) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 7822347334334842257472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528306045013) (lf 7674647252368028483596) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546515) (lf 13087522846) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287689374) (lf 1144024264971190300) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2056403) (lf 1004400582968360974) (lf 2056403) (lf 2056403)) (node (lf 141304358985919) (lf 6789140490831622602772) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1071946878650023972) (lf 1006706695)) (node (lf 319523) (lf 1008922875703066708) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 1409144) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 140752455188542) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887580933094851559428) (lf 3539285) (lf 7674728344649111994430) (lf 9887580933094851559428)) (node (lf 16040583339) (lf 6862900447727854010392) (lf 16040583339) (lf 16040583339)) (node (lf 53331750363153) (lf 113263120072776) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541573222) (lf 7674701293364533772296) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 720655664502898824) (lf 10939924496) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1405189058732695604) (lf 900806791724777500) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 2023641) (lf 8265069198701746569292) (lf 2023641) (lf 2023641)) (node (lf 8523817079) (lf 1153052355886694412) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954912905) (lf 1597612) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 11544018974) (lf 1597507) (lf 1597507)) (node (lf 1810645) (lf 1044957719029415956) (lf 1810645) (lf 1810645)) (node (lf 17248821441) (lf 1153049057888632852) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13745036271621) (lf 3211577) (lf 8781587017975575740452) (lf 13745036271621)) (node (lf 15369412773) (lf 6641539514444890226704) (lf 15369412773) (lf 15369412773)) (node (lf 100344237589254090412032012) (lf 113261777895476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 7674476113383164837896) (lf 16040911015) (lf 16040911015))) (node (node (lf 17043571204103) (lf 3162467) (lf 17043571204103) (lf 17043571204103)) (node (lf 11289668610479358230546) (lf 1008900884732313624) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 123709085556881) (lf 139651802185806) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911055) (lf 1152999579327774732) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 918833285130780700) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 1004396184519131144) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 8781388847497343172622) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 12483584058) (lf 1946378259) (lf 1946378259)) (node (lf 112713432342661) (lf 105563719991326) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457315920) (lf 127558315409512) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178761) (lf 140748629737510) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 936842191719497770) (lf 90119)) (node (lf 10671579275) (lf 12885450816) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 123155906297886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345375905) (lf 1004393987374891044) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9740205138888510980100) (lf 3244349) (lf 7674674288259443916838) (lf 9740205138888510980100)) (node (lf 1324114368157466630) (lf 1008900884195442704) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14027432139) (lf 139650057355316) (lf 14027432139) (lf 14027432139)) (node (lf 66528037642343) (lf 6124958618387998687240) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9961593097067841052682) (lf 3342691) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 133603213615283) (lf 7379508360984463310872) (lf 133603213615283) (lf 133603213615283)) (node (lf 132506252353681) (lf 131956428636256) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913457) (lf 747685508469276684) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801155093) (lf 918841536568459288) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126002723126591642) (lf 1144013269854748700) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973286937) (lf 936823495659749384) (lf 5973286937) (lf 5973286937)) (node (lf 8255266875) (lf 882783596853985294) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1597579) (lf 3277077) (lf 140749435043890) (lf 1597579)) (node (lf 105014166282395) (lf 16107044931) (lf 105014166282395) (lf 105014166282395)) (node (lf 1646665) (lf 8855337962174994251806) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 1004407181917274154) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 3227973) (lf 1098979471933243440) (lf 110511187435657)) (node (lf 127555698213028) (lf 9664659472) (lf 127555698213028) (lf 127555698213028)) (node (lf 100949364644899552838074382) (lf 8855337974269622157364) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056427) (lf 828750301493657608) (lf 2056427) (lf 2056427))) (node (node (lf 13892837519) (lf 3506545) (lf 13892837519) (lf 13892837519)) (node (lf 7852204085) (lf 7527109335172172431384) (lf 7852204085) (lf 7852204085)) (node (lf 102762974726248130400632900) (lf 1144016568390189114) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 8781388846397831544844) (lf 1990771) (lf 1990771))) (node (node (lf 954862087049461892) (lf 112161125400604) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1432213955031851066) (lf 1080966172666970140) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 614427) (lf 1004410478438940684) (lf 614427) (lf 614427)) (node (lf 2105565) (lf 8781695092272004923406) (lf 2105565) (lf 2105565)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 1099005863165591656) (lf 10000343173)) (node (lf 106113677861009) (lf 900825483422728227) (lf 106113677861009) (lf 106113677861009)) (node (lf 128107132035269) (lf 954862088592457780) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1004410480989077554) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403045515) (lf 3490125) (lf 9002866889763781591090) (lf 10403045515)) (node (lf 15772115115) (lf 837753097467166744) (lf 15772115115) (lf 15772115115)) (node (lf 44535523123217) (lf 12483231802) (lf 44535523123217) (lf 44535523123217)) (node (lf 1876173) (lf 855758700152225800) (lf 1876173) (lf 1876173))) (node (node (lf 10035389090457605734408) (lf 3359103) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 828761849185206420) (lf 8265060162915189489688) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 729111) (lf 8855392024062220468288) (lf 729111) (lf 729111)) (node (lf 13724918087123332661300) (lf 1153022669072302092) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 31337759285257) (lf 927831144039825438) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543153) (lf 1144026463994478620) (lf 4362543153) (lf 4362543153)) (node (lf 9224371956932425629850) (lf 1044957718626762766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 1098959680723877908) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 9002812838871671652388) (lf 9597689991)) (node (lf 1400995) (lf 123156242038880) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 1008916279237279816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986864231) (lf 1071984269629177960) (lf 7986864231) (lf 7986864231))) (node (node (lf 112709673787531) (lf 3359067) (lf 1153035866970128452) (lf 112709673787531)) (node (lf 16040583311) (lf 7822131139562495524888) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595533) (lf 139651399532616) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194347) (lf 9002947931467330224136) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155217544) (lf 900827137522073616) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12953526425) (lf 1080950779503951900) (lf 12953526425) (lf 12953526425)) (node (lf 1827015) (lf 1080977168320561230) (lf 1827015) (lf 1827015)) (node (lf 139654554599654) (lf 855771899660582926) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 101715631349897) (lf 12080021539) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630403) (lf 1144008873956327454) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 122606956314666) (lf 1040479) (lf 1040479)) (node (lf 3195139) (lf 801730904363253796) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 107762877497392) (lf 77978150488493595035746308)) (node (lf 837756402512576650) (lf 13690830883) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 7084387480700872769566) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005126304) (lf 1004417077119418404) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 84122371432583) (lf 3162431) (lf 936842186350526506) (lf 84122371432583)) (node (lf 15503515783) (lf 7084360451406527102992) (lf 15503515783) (lf 15503515783)) (node (lf 14832771277) (lf 8855274923874838855732) (lf 14832771277) (lf 14832771277)) (node (lf 66528037642313) (lf 7674485120582419595272) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 87420906365063) (lf 3342697) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376486105250) (lf 102264782405656) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 8855446076609906966672) (lf 139654083887216) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792662138928) (lf 855771899526365196) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 83418980840614172431630340) (lf 1144021517937393688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959857181) (lf 13690830876) (lf 3959857181) (lf 3959857181)) (node (lf 14564368537) (lf 1099000913752653832) (lf 14564368537) (lf 14564368537)) (node (lf 2056427) (lf 7674647253467540111374) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3473689) (lf 140749837697080) (lf 1089541)) (node (lf 105014032031887) (lf 983107) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874309) (lf 9371864810638310735902) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 1071979318270083114) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3211591) (lf 936856480001851440) (lf 1138699)) (node (lf 127555698196616) (lf 7379562399781945344016) (lf 127555698196616) (lf 127555698196616)) (node (lf 8781650092566125297862) (lf 954862085102796852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 1044923083607834632) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 3252619) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852171285) (lf 8855274908481676066840) (lf 7852171285) (lf 7852171285)) (node (lf 134704738771093) (lf 8855337980866691924032) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896691) (lf 1153014972490792972) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080579607) (lf 131954482479132) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 1080969471201902620) (lf 12953575583) (lf 12953575583)) (node (lf 1810635) (lf 1099000914021089292) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529118) (lf 87970862727188) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 7674593222366639472676) (lf 11074117765)) (node (lf 864779649745617040) (lf 1008913531800387648) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128107132035209) (lf 12886310976) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 1071979319209607224) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3457359) (lf 9002866893062316474424) (lf 13624500363)) (node (lf 11611234445) (lf 927825091356753944) (lf 11611234445) (lf 11611234445)) (node (lf 53331750395977) (lf 113262583201856) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080992568731861164) (lf 1071931485487235080) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 88520417992841) (lf 3473791) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098979476296204436) (lf 8855392002071987912728) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 974919) (lf 8855355999663247949896) (lf 974919) (lf 974919)) (node (lf 16443547861) (lf 8781532961585907662860) (lf 16443547861) (lf 16443547861))) (node (node (lf 84628054252196339615170568) (lf 1080971123556745246) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 141300197744801) (lf 1144027563506122780) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241820749) (lf 116009215361044) (lf 6241820749) (lf 6241820749)) (node (lf 17249067249) (lf 1153019371074240532) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11208351879) (lf 3260721) (lf 1153022670682914852) (lf 11208351879)) (node (lf 1315106070263537698) (lf 5829855753602429288464) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15772278987) (lf 116559776251988) (lf 15772278987) (lf 15772278987)) (node (lf 6912794663) (lf 5239505895649074839560) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 3375457) (lf 9003056057440805912656) (lf 774698310208405636)) (node (lf 130854635782286) (lf 9371657641756916432920) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858284177) (lf 131955086458956) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114734831) (lf 6051171644292049518604) (lf 17114734831) (lf 17114734831))) (node (node (lf 82814444134824463330082835) (lf 107212584484888) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228341803) (lf 1409052) (lf 4228341803) (lf 4228341803)) (node (lf 1630359) (lf 1144030862041350228) (lf 1630359) (lf 1630359)) (node (lf 66528306077753) (lf 1071944681774759950) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7969714099905612644488) (lf 98966986227764) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 55530505183301) (lf 7527082316872943042590) (lf 55530505183301) (lf 55530505183301)) (node (lf 2089183) (lf 116010826072120) (lf 2089183) (lf 2089183)) (node (lf 3293443) (lf 936838893184614436) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3440913) (lf 134151156957232) (lf 1335429)) (node (lf 1302559) (lf 14228414548) (lf 1302559) (lf 1302559)) (node (lf 6912860231) (lf 837756400163045406) (lf 6912860231) (lf 6912860231)) (node (lf 942181) (lf 122606686961702) (lf 942181) (lf 942181))) (node (node (lf 110511187370119) (lf 3375425) (lf 1153022671085568042) (lf 110511187370119)) (node (lf 12416508041) (lf 102264245534736) (lf 12416508041) (lf 12416508041)) (node (lf 8117504253868195217548) (lf 7600923348458071916596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257865) (lf 720657313366704136) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 3260783) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 113259898847256) (lf 1482805) (lf 1482805)) (node (lf 679955) (lf 8265006138411358617658) (lf 679955) (lf 679955)) (node (lf 16175194345) (lf 1071944681640542220) (lf 16175194345) (lf 16175194345))) (node (node (lf 117110136283283) (lf 13087637532) (lf 117110136283283) (lf 117110136283283)) (node (lf 173726729928732) (lf 16107044892) (lf 173726729928732) (lf 173726729928732)) (node (lf 778333) (lf 1004384090159480844) (lf 778333) (lf 778333)) (node (lf 17114816699) (lf 1153022669206519822) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 140750240350270) (lf 4630585349)) (node (lf 8191210140627843072142) (lf 17046683715) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877828) (lf 8855392005370522796062) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 122608297689136) (lf 1990851) (lf 1990851))) (node (node (lf 1812062219) (lf 3457353) (lf 1044949469739221040) (lf 1812062219)) (node (lf 1342130965958639626) (lf 7600977371862391160848) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092016033906830) (lf 1144013269855305780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1925325) (lf 6125057697579801018376) (lf 1925325) (lf 1925325))) (node (node (lf 44533509398543) (lf 3449251) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025331) (lf 7527136356769936703512) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 8265060184905422045248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 936825693676109836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 10603487262) (lf 10268893331) (lf 10268893331)) (node (lf 17114325179) (lf 954873077803057180) (lf 17114325179) (lf 17114325179)) (node (lf 2056415) (lf 1004392886386851854) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 140748226986004) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 828752495148138532) (lf 13221798021)) (node (lf 8265006124671624741008) (lf 1144024269602144328) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8560262138234951729288) (lf 14228488276) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1876133) (lf 1004417078864248894) (lf 1876133) (lf 1876133))) (node (node (lf 42333143932939) (lf 3391829) (lf 1153035866164822072) (lf 42333143932939)) (node (lf 11476983951) (lf 1143997876691763224) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395921) (lf 12885884992) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574799) (lf 7674674271766769500168) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697043081) (lf 107212047613968) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279119897) (lf 10603446300) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777875) (lf 9371900862525073948744) (lf 1777875) (lf 1777875)) (node (lf 1103514964915290292) (lf 9002947933666353479692) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094462613) (lf 1409059) (lf 101715094462613) (lf 101715094462613)) (node (lf 140750441922720) (lf 1144037459110920220) (lf 140750441922720) (lf 140750441922720)) (node (lf 15101305037) (lf 950360686377500692) (lf 15101305037) (lf 15101305037)) (node (lf 141304358772929) (lf 8560226080294565445652) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122313) (lf 3227955) (lf 7674728330355460833316) (lf 1122313)) (node (lf 11611185285) (lf 9663905808) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 105565196386356) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 6789032397843495747592) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401540) (lf 3490145) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 167133284139057) (lf 918828892184739864) (lf 167133284139057) (lf 167133284139057)) (node (lf 123709085556937) (lf 123159127523406) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943823) (lf 7010402336126691033100) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 10200834072) (lf 12013723795) (lf 12013723795)) (node (lf 8254873643) (lf 837768490630152220) (lf 8254873643) (lf 8254873643)) (node (lf 6510288981) (lf 116009215262728) (lf 6510288981) (lf 6510288981)) (node (lf 113643491687329514818043960) (lf 738668407435853838) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7969822190145161560200) (lf 1144013269854871604) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681115941660810297348) (lf 810734802398773278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 122608701145156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 91270202916902) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3358995) (lf 936846589766008882) (lf 1335431)) (node (lf 10551960982613777399822) (lf 15033172035) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 7822284265248361283614) (lf 15503794375) (lf 15503794375)) (node (lf 876611) (lf 1071979318001647654) (lf 876611) (lf 876611))) (node (node (lf 10268778629) (lf 3506497) (lf 1153035865225297962) (lf 10268778629)) (node (lf 15637880997) (lf 113259361976336) (lf 15637880997) (lf 15637880997)) (node (lf 100949364644900102929465414) (lf 864790092555223092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1925227) (lf 747685508200841224) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3408241) (lf 13892706443) (lf 13892706443)) (node (lf 7852171315) (lf 10201530392) (lf 7852171315) (lf 7852171315)) (node (lf 1728659) (lf 8855392020763685584954) (lf 1728659) (lf 1728659)) (node (lf 17248952553) (lf 738667307924226060) (lf 17248952553) (lf 17248952553))) (node (node (lf 117110136283269) (lf 1597468) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956091) (lf 900822184887795740) (lf 69823350956091) (lf 69823350956091)) (node (lf 680011) (lf 1004396184787566604) (lf 680011) (lf 680011)) (node (lf 2105595) (lf 1153029266276384782) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 1071971071261786192) (lf 2483200005)) (node (lf 123705863954585) (lf 1008913531397734458) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455614661) (lf 9372026940224896368670) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 127558314950704) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3375437) (lf 140753461166128) (lf 9597722763)) (node (lf 15772000427) (lf 8855364976076177129488) (lf 15772000427) (lf 15772000427)) (node (lf 62127843434573) (lf 113262180548666) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175112365) (lf 8781388844198808289288) (lf 16175112365) (lf 16175112365))) (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973625493) (lf 9371810764144247308312) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 8265069192104676802624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528305913909) (lf 9002812825677532119052) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671546503) (lf 837759151492251678) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 927853678659469340) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 1004403881503293454) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 7010501419716539875348) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 1098968476816900132) (lf 2617319431)) (node (lf 352291) (lf 1008922877850550356) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 17047060606) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 1099000917779185732) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3359063) (lf 1153035866567475262) (lf 9887797105876965343236)) (node (lf 16040419471) (lf 7084261376612771282968) (lf 16040419471) (lf 16040419471)) (node (lf 62127843385361) (lf 116561655005256) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995278) (lf 1153025967338799112) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7674566190327676371080) (lf 9664225296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1405189058262892568) (lf 918821190502694940) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1777815) (lf 8855365009061525962828) (lf 1777815) (lf 1777815)) (node (lf 8121147495) (lf 7674512145478718750734) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349909) (lf 102266125443130) (lf 101715631349909) (lf 101715631349909)) (node (lf 565315) (lf 837764099294576670) (lf 565315) (lf 565315)) (node (lf 1810637) (lf 1098994317488193556) (lf 1810637) (lf 1810637)) (node (lf 141303419248833) (lf 1153052356423565332) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 40133315338245) (lf 3227961) (lf 1153035864822644772) (lf 40133315338245)) (node (lf 99517413499013) (lf 86871082516496) (lf 99517413499013) (lf 99517413499013)) (node (lf 12248998395249496195084) (lf 116560312827956) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577781927) (lf 8781280757807751200776) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 3195235) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289920815357093109794) (lf 1080958478770372632) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 132505178579089) (lf 123159530176596) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718415) (lf 7674512144379207122956) (lf 17114718415) (lf 17114718415))) (node (node (lf 46730922074131) (lf 837759151089598488) (lf 46730922074131) (lf 46730922074131)) (node (lf 855786745484361882) (lf 927840484519739420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288969) (lf 122604673695752) (lf 6510288969) (lf 6510288969)) (node (lf 8523833459) (lf 1153011674090078222) (lf 8523833459) (lf 8523833459))) (node (node (lf 1946378251) (lf 12482797626) (lf 1946378251) (lf 1946378251)) (node (lf 125908377215173) (lf 109961766567966) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890896033) (lf 130852622024787) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 93469226172458) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p39040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25647608ec304be0c840058ed304f2218443187e90fda216443b91c50c360c061808282a38b25640058ed304f221843f4885912033b04761825f050909e64ac8ec304be0dd48cb400ba38a09d413c80af004e008c00989591d823b0c12f82631b0a36248e6828722ce002c747830d0622032c063836b0f320e1439387310b8e0acc1738ee710c63b943f686a3120218843228ee10912177420651cd84ea2564761825f04c621643f48861232e0dac18651c592b23b0c12f80af0c320adc42f87e51d963b043328ee3053e3b5c1e3888304ea008c1908263238a0c328e4c6a31dc9470e8e18eac8fc71f8c00749599d96256476b83c723921f9442b91cd236a3b028e6d1cd059a316c14a8ee31d960b643838ee4a39b0b3476591cd0186032473e81611d1e04bc54251cd8d561c0c16683211d96098c164836b05ee21ac3f488850729472643491c91d96030c0648e7d1d1e472e09782f4a393220c16682630d560b248e3c321238b0dac1ca4a839cfa0c847658e8f02c204bc54151c3879e3ba28dcc20b070546de12e82fe92b346e435591b706663b4c1b68edd067e3a640b5827506d60a7c77182911d82199412e8ecb04c60b248be82db015e030c42c8e8f02c239f43f48063025e256401c91c18fce003a8dcd1b706d6098c16686570d560a0400982c8a36f0b348db8ed306660c8413186570502013c02991b91cf946fe76e83c3072946f63f2885722f946ee4978886a3733a641098b6ca36f46dc1488ec104ba0c8413182ff23161cac74c8ee700a60d1432d82cd050146de1488ec1053e3b8c33288750fd221648be51b584ba0a14141866b00c63b9416f8e8ea36714842928ee123630f948d7c49508190fe61ef86450a4a0fe2249c58d0a75122624984890b8d46b649f887290670f0c1b783928ff31fe441951ab9cfa0c841098398a3530f9420651a787be0fe43a288a9234b2464495519d85c63b728c2c80722df25044354321a34a45bc8c2836b062e098c190865b0502005402991771d320c747694321a2de46141318ee7234e469418b826306423a64029919ca2d7098c8b551a5a2de461413191a5234f3b4c1b58317061e0c3439881751dce0cbc74c51a5859a3b0c8b783752309468e772919985ce3a3a8b8c93f10ad45be18b826304ba097c1308ec11d863b4c1488ed722de0c941938e991dce05d48cc516f84ba3b041488ed704c23b4c18b826322e23a6402982810cb645ba8ccc2bb22ed46168c28ed323320c6476b5199a3460b348cc91a3a30a3b4c8d18053063a3a628d1d1851da60c5c13182810cb60c7c773485b8fda216a8cfc263233b195c14049078c421fcc4835185862e098c8c28e9900a64674140862521f146768c28e9902ea014c18b8263233a3b0c8cf91a31dae0a4414f8ec11dc6465c33290f910c2218c31b87270e621e643f487ed1dce2164480863f050e459c005805b1d1e188401686a3041a3b941738384a347461474c831704c643e4398916ea3431a9c35485c6a33f461474c8175062e098c1865199a3323b0a8ced1851d3205d418b826305760c328cdc857127e21a28b8c317232245c28c2c32f23094666148829f1d823b8c332828510b21fa44309197a32646561688e7ca32702cc159519184c6196c3988281002a0c428c7c859231b2504430518b82d60bf28c4c21301660e4c159917b1105461e3f488590509461677387a31dd1460e1f280570cba10228c0c7c10fc145fe1f280570cba102a8bec25d050945ee49f885ea2f321644a0887486030024180480b91da202a453c92f114d45de3988312a2eb24bc42751738d66033c1645171865e3b9a8b7c3271dcd45b63f689010c4145ae186830f002a189414051698baa162c305516784be018c14351659026458e4a4883ea2c31cc419d8756a2bf0cdc1b4515d9d7a0cac74c445b80be116a8adc2ad054a194434e5159819e171a375c63b0dd61b3a8abc5590aae031c06585c6a2ab1d743bc9153879224d449b889a8c0717ac30286030f8a17042575151924a22da8a7c5eb0b22140c305514d8bd614642c58572a29717ac27284690961447e2f6911e9c73112c22085729b4b38ec71c85729b47368c6d28572a2931ab43805147870e1e6e3cd87990c75451688782392287081c016445b8cca0a2222ac45b0ab611528a0c3e50a6a196420646ad8d5e1ab42e3513f8b2a07ca89ec59503e944ee4789139928a235a89bc5d10a5244d610a913391b244c649b8838a25f173410a85f7225b20dc4a288f0a257117c23e48d188e212da3fbc7f711a115362a9854d0f6144a62f6841d08d2138c258512785760bba892c79122470aec1c251218bd613ac88fc41d0969447620e911b8bd613ac25851198f2e1f2288bc5eb09ee175c304511585be0e12889c1d1222320fc4a48828870317a41018783043e07de3d8884711f225420f6c1f70abe07b21bfc3810b8a0dfa887c1bd040a08e2886c64d0d391ade35b86c70c75442e17984d901b6050a884c6b90d9218ea4f8c209046527be4f889ef0c75165e05281ee8a8314542a085970a55441e2f185770b9217e2882cb1f19ae0d4c64251038b96135c23e51018bc613842c185fca1ff160c2fa50fd818203142e350fb84be0dbc15a50f982ea0c42790c25b04e139ee790803b006a39ea790cf2100623aea87bc04d01e1) (ReplayFast.packedGroup 6 0x3a6401f885f10ae3b04765825b0c2a1864143800700c63a3c34f836b0f823b0c1bc8edd22ba0f0c13987e5909e24bc3e1c88707291f0612d82b28d3f05d474c80231d9609a418787311dce002c75e833100163af401f825b0c2a09cc427892f110e1a7c3368ec30d463b9433782b28cdb0b6c16482cf1dba39f410983c3073119462c685728c3f096c136432180160c6c75e43018c863c82032c0552281002e76589591d86097c0058291052a3b5c7718065078e0c0476e836f232e217c3f2886905ee0bd43838ee505a239f409782e51d1d0c0603291951d96002c1488ed7078e0a5477189591d8602cc190885f0fca21a417b870706010c8600589591d86097c30f82b680cb256476180650c3a185400582951dc60a4476b83211d960f1c3288edd06de3ba43d183951dce22343b787410fe624b2328c00b12b23b0c032861f8d460c061718ee480cb002c14a8ee300ca198477283010ca23b72032c00b052a3b8c1488ed71d960f1c032861f06763b9c31f876f06023b743288ee50e0e0bdc348886d125e2432328c2e300150c064ac8ec306de0c0230fc9591d863b4c1ba83019d96002c14883011dad0ac6106820b00590196765800b05223b5c1e389591d860c8462280651da60dd4621827987520dfa032cecb00160a4476b83c712b23b0c12f832100ca3b741b7827880cb0c843e0400b86420194158833318820b4476586511d5a0f0c76e89591d863b04032829f1dc6199430f8d870fca21a4005825f1cfa02cc15b88610fd22164489828722ce016c747822b0cda3b9438382f90dbe04ac24c81288cdb3b04032829f1dc619944ac8ec304be187c73e80b3056e21843f4885922ce3a3c7658651078619b2328c9591d863b04032829f1dc6199430f8d870fca21a476582f505ee1c1c772865105a239f409787c30fe91946032829f1dc625647618ec10cca187c6c387e511060ac419991c722d5187e03282b10666256476183211d96098c32b861f0502013c02986511cfa3a6476e825f06de0f0c8c4461f92b23b0c3518ee50c3e0ac47608065053e3b8c332825f05a239f405987c31dba0b9c747806322ce21648e687e902d205d43f387fa8f8709dc03282b106663b0414f8ee30cca002c4ac8ec304be0c84765826306de0f0c8cb918910c23a643f4817521f2216431b828700b600b2158cec100ca0a7c771866512b23b0c12f8ed30562461c43042b19d82019414f8ee30cca2564761832106ea0ac2328c9591d86098c3518ee50cae1942158c25f056a0acc30e8007001a0a1c8bc830280cb25647608ec304be0c8403282b11da60a1442c87e910c221d41ba91b70c3a0ad2158c9591d86097c76080651dae0ac476e828510ae1f944418ecb078a0c841b7839485633b5c76583c70561194614082e7009e2a0a158c2b106421f0419d86508f83319462246519b12098c1568651120219c4352871705621f0c36785df0f821eaa3e1c5c10f1a1f0c31d870107ce0b9c25847c1855a19c43e0870105ce44a48ad49018562019476b800b12b23b0476183211d963b9435189011b0e1f94434888305ea04ac8e18c4504f60ce474c80ef2355361e12f885710be0a1c6c1c007056d31961d4916a92030f1c76542b180ca25647608ec304be0ac414289591d863b94351825f10b21fa443082b7016646523f6c3c705ed0ac64ac8ec304be24048cb8c6505621fb2632c26304ea2564761825f1202465c1b5830d02ea3a6476b8ecb05a239f401c83c70426319417a918501b9201e4a0880698cb3b2c0979198920301944ac8ec11d8621843f4885922ce46623fdc00f00723a623f6c9591d86097c48040658fda3b043358ee512b23b0c12f8065000e02e41418e8f10b21fa443091970cdf0dbc336c2e71db90196760866b1dca18644ac8ec304be0adc43087e910b20a0c0318e8f05ce3b7476089591d86097c30c82b710c21fa442c828300ca217c3f2887b10d219ac336866f055a1a1476b83211d96361c6c183c505ee0d741ad85890aaa237c3fd891d0e191fb6760866b1dca18644ac8ec304be1fb415a82b706de02e43fad1991db91fb67658ed7078e3b043358ee50cda19bc30c89591d86097c1908d871b06217c43087e50fd221ec42c835d06b60a0c2c480650aaa23843fa894d1d5a1fb41b783771dd21ecc76e87c1079e3192480c2b701724662419c5df0f551fb67658301878e2564761825f064209e615a885f0fca220c1ca400b80161fb430d8300801709e4769800b0046004c131833305021894188430184f23b4c00580131d823b2c1318ed7055a1944140833906763a6477383c71202217c3f28869110624a417a87ed0c2619ac77288331d1e04bc73e8321060120ce4ac8ec306423b2c05f82e71cfa3b7410988328fdb3b2c76b82791da6004c131800b055a194414083c712b2240442f87e511060ce474c87ed1d823b0c8b38e8f017e46aa480c7ed015e25647608ec304be0acc15b836f0c321a8c76e916723451fb613c8ed3001602bc00989591d86097c1908ecb04c6215c42c87e50fd2220c4948861056e185430e865705020ccc19c833b1dae3a6477383c723560c068d9874484f302bc4ac8ec304be09e442c87e910c20dd41594279815e09e44ac890084f325647608ec304be0c8430c861b056e218443187e90fda216443b83008017)) (q (ReplayFast.packedGroup 6 0x23ec10e8849914621228eac5d709fa182a8e9c5c50f5547461969068a39f17342c18e99239b07348e4c8f3238f24dc416485f9292217a8e2c5d923871e443d546818d02251a8dfc5f1076a27c28ddc5f10c3b0ed430e51b78bde0ecc11985c50f8d43ee87d883ea36b160c2f1820322f208728d9c7950f2618ea8d7c04d0342008c07a51ab8a3a1e4c39b51a38bde1e5c1dc87cca33b14642ed853aa333146429d519787f614da8cad029078e40328c5c0d302b9462628c853691ef23e447b518782ea0c328c2c831105545e688881cca2df06bc6c2516b8bde0eec3e351698bb21eaa8aec6f50df618ea8a0c08308711ba637787c48dcb1b94374863a9dc7179c77150fb929223ba42fc5e710bd3b8e2fc88ef1292217e41f894710bd3b86103810b046121ce2be851510e53b7647b88f9113d3b5e4778ed39292251a761c12d04293b06163863a9d33160c2fc4e8f883a11626c3d13b0a5536162f4839d040608726c1c43d11af235c632c9451165236649b88d8988b1744449c5150aee14ac89d910690e714ac0e6886191ae2514415485f843a154c3d84857876e1f1a427c8d7128a2102423c6710f8920de47c88469063251441b47e98eea1f0647b88f912751cb641f86819292225a33fc83f129220d230ec1b913e10f162f5916886bb104421c4321840e08ca138c04304e10bf62ed83fb0a710a161ac858903a109b6238911c82db021c42b893f0ff905a6340867f0ae503de02680f480130a1476581691dba03dc769800b1d7a096c19080091d8205b4771826d1096213449f894110be21cc43582fd060600343e08ec305b23b9438383c305ed0bf6190800b1d7a09b4425893f10e6217c14280f71da6096c30e918b1d320c840048ec1078a04ac1428ecb00163af412d82b51d860b5c747812f1cfa013406182cf01dd05b619080091d8205b414c8ed682db05a476e8ecb07861a14190828501ee3b4c0058ebd04b609b4425884d127e2504439887d05fe462c17e835b06ba1cb4395816d0b121dc40e587e79276103647c8830878b3b2c0b48edd07860f12004c00b1d7a03dc769828504b609b4425893f10ae21cc141800905f90f1619083c510da24bc427826c878b0bd4765432181ee0c84769428582d23b7407b836d1da505a607b8ed300163af412d82851d820b5417182e11d863b94747861b10c624bc4278168850b03dc769800b1d7a0c6c1428ec300163af4136828710963a3c49f82e70fcd0a1616e8ee50cd645f442b893f109603dc769800b1d7a05a618d826c81ef03dc760840d109624fc42f885700163af412d91b5050a0a0c76186191b0503de07b8edd081a212c49f885f00163af412d82d505c60b844308ec281ef05a476b8ecb078a03dc13487e91d860b5c74788930d3e39f2449c8931d951a7e355869e8fd31034425893f10be311417287e8988b1fd47724893825e1034441c2f50fcb45bc42640f780163af4765840d02d23b5c07b8edd078a0dac19187e4881b05a476b800b1d7a0c8c13640f786d605a476b800b1d7a096c1bc8ec3064609b4425893f10be220c0b48ed700163af41918ec304da212c49f825b05c6103476040f381e6004c07b4865912624644324a83a376213a496c269125921867728e8f0c371a8c495426d80163af412d826c850f018c12d861b050e184c30c826f121a24aa30dc25b10ae216449f8941109621841378615125509b61c9826d0c363b9a036c06d0ae5180e2ad855d0c05222648c888892b31e2c3d5492d82ea0cf48bb492b81720ada489c5d50a7524368bd884a920309a419b8731062122ae47688aa911b45c44254883a3920ad243ac41f08b11fce0ba804d034119b6210802c82d305a43368ecb02d20b6416a8ee51dba1fcc38382991dc51fee05c87c08fd33a3c05c87e88cdb3b0c336884b127e217c3f480b91d1e0b941708ee51dba1fd635190fa8fe719b41e1884d22de0bda3f4c00b1d7a096c15b87c10d460dbc8ce8ee482d305a449f884b0cdb002c75e83931dce09a4398833700163af412d861b04da43e48ae461b8ca6002c75e802f008600fc01d8ee11d3239f41f28535235d0e4e12d8647065a09ba0b4cec104d2215c42f8169062e0cd419b8e991dce0e4c336861b1d851f9e772866b0d46361a30dc00b1d7a096c01f826d10a22464495861b056e1864142461b80163af4323825b000e02cc1438e7d0c3619943a28ee30a4a192c7708051236519b6355800b1d7a096c765803f04da213c497888710121a7c73e82130cde3a3c064866c8d3f030c16782c88cdf02c409780dc8727002c75e825b1d963a6401f826d109e24bc4438ec106d610341c98ec282d33b04765826902d20c3418887311dce002c75e864706d6096c2068ec306f23b741e1832d0fca09ba206c85f10ae0ad41598619000e0a1a1c9c36b06f246fa0b4c85f1d823b2c134800b1d7a096c0118015005605a40bc81751d3200fc34f8393061e189431887350e623b9c323833104e6214448c88270cde0b240058ebd066200fc6c28d89059e39f410981910a4214947708489081919be0058ebd04b6217c7618d87056a0adc33580b91dca19bc747418f8a4a063a1c9c36b00163af474c803f04b60ad476183791dba45741e1826d109a213c4a0892f10d6221c17a83930256084c73e82bb01dd1a7e0058ebd02ea) (q (ReplayFast.packedGroup 6 0x86e2f4821a844317a411047b38bce1eca3d7c5e70f5d1ede2f387b6894f179425344a58bca129224fc5e5093d128e2f284a284e7096c13948af91f222ba40dc8f910351fae49787ea900324bc400487f925e21fa470c94111c123ae4a091c0910b2504442482592822092426c9411099231649288c49033249440c48b9926e22e2460c937126922ee4a288ba8fe325143f848bd928a230244ac949117905be4a4816e903f225440f48e9912a246a473c895121d22b644a88ac88cf23b4233481191da2042401c8ed10051e2648c8788904f24644134621927e18823f1c93f0fc5239649f8910911f24fc447480d927e20323c4c9430f11188647e862091c7241431048e191fe18822d5c8eb0b5522f647385aa917723a42d5455591ca155245cc8e10aa922be471855488cf22ec23348219172119a40fc8bd08cd106e457841a82df207c0b747f1904205ba007c7f1001d1fae3f5800ea5531d7491fc783040648fa923c6650513097414445f58bc617d210ec5e9043949162c185f78bc617da8cbc58d0bb6465a3dac5e70f6947e62ee9244908f17bc42351d58bd647528fbc7d923f147d63c59246864317c4190518784d2461a8c8c5ef23e90fe62f591f6808301041fc461b84be186a8b0c65b22c145de134917686770cec8c851198bde4462468c5ed11a10a061318280880b0f94202440b87ca102a39bc51d0e6d05ee28f817a8c1f17ac307460d8bd61832305c5eb0c1518262f586088a7f146429f45398a3214e229ec5190a7911ce1f48472880f0f9420352a7818243da204c3e5081112c62f684b08c2317ac30842c984ce0b22259c5ed096512be2f684ae896b17b425a44b78bda12da3e6c5ef0f991f162f787c48f9317bc3e44ebd80163af2189c26906250c561348314862309a4188430d84d20c32187c269061d43e613490f8846f17c411b42318be208c2119c5f1046508d62f882348f8f17bc3e347cb8bde1f2a94cc591253146ae3b191aa8d3f099c34f517384ce45ca88bc591222d443e2f8910ea54b06dc0f742398be208e2951c39b25194a8610d85a709414a7e22f847aa1ff160c2f181d1239243fa8dac1af2369491628c874f2489211e3b288468dcb1d3c3a486e4a53b1ad4907529b83e207d40ca921a9dc317c477052998bd6175c27b860a918f23e446349038bd6240a94bc411225610e4632cc6511814a56368870c90af17bc3cb885691af235c21b4e998bc63a6245bc9250a9e22dc21d52938216043c01645f98bc617e2948c56f08b14a3e0e887e70ef14a362f481af04391a0634083c8a5171e3c3c6863a916b24dc45a5289a3920722451c6bd251120f6451883ca49b176492651d38b66474a8fcc5d923f14a2635a863aa4ab1e2c92a46e98f9e1e2c37452878f160eec92352858bd617643ec860ca5071de449889479292179c4a387b0a3e717ac8f946e98bde1ba243bc92f10ed4a062e6878304020e8c771cee30a8e15140fb51f98bd6090c8fc527f8b021e0c1d18ee2a3e3163c8f8527d81a6120293dc8cb116114a628a8528a4f317c42ec8593047e183229bc45f09010ffe29b919707fe1b3a396c5e90e5920fe2f483c9112e226c4a48937107e24d410e92778aa61de293ac3ed21d549ce208843aa4e3232c40952358ba648d2937c71524db24d449b8920a4d709248a7526984c60d22933c3ed086d1fbe00788ed0fdd496e3c8925aa4cb17340fd91d78bd2475a8f8c75323e1498e325863aa4c306bc0e6453b8a32177429d525f88da171a92ec0a70a0a059292dc3b7248d496654280db18a5495e28a817d0a5549561cd9246a4a715bc0f752519f92077c854524fa2a220ba40ec8a31039232e4a488ca83a719c438041c983a6151c0e4524d8fb2482230ec5eb047e1872923c5ef248d492e28a857b03161cfc2e8852aa32f14648cb524981b613040a142fd8a320bf2923c7cf0dde1f22491c9251245490e2f19242a48b0ffc29b44938a3217743a98492a3fb15f48fe51f18a3217748f844ed89da447a921d20d23f549063c1923f874607de2f381f6a45b162491651318396174c06d882d905a44c410a523da43a1dd291dc7390f5548e691b834b0e9a1d5431d5237833e065c016523581b60852919c7db07a948c623485c68fd31604883873f0fd148be0cc802ca45b07343f38774a45717440c281af10e548a68f2877083ef07dc10e52278b1e07c2902c5ef0fa64812912c4690a251cb610e872d0791488e2c7919ca44303e48c5521f814e44f290ed1391265486e04d808f005948663ed83daa42f1cfc3ba52158a2a0fb429352138dea483a6c3c5150b92441c39f8d86a4233b4c49848df9292237c2aa520f8ec61d9431d520d9dba0f2229dc58f0a75482e39c8774a41317ac28085910c11228645188a0a40f253c467c925119d48163c587c6a407020c0e852018ea647fe2ee87aaa3fb06140e651fb8b0217342fc51f98a0e183a88ad115234547de3ee91f293e317c41dc89f0a3eb1f448f9c5d90c1947c60ce853aa3df16148f6c68f0ef117d62bf84db0be947ae28e85c6a3d343f401651e78f1a1eaa8f2c54f0875240e2eb84fb0c11220644086211232240a8f1c39b07a9478604181caa3b717c48ed51df840a00b28eec57f09ba17da8edc3ab13e13a662e68e98a3b3045412c49138a32244a8ebce99035e) (ReplayFast.packedGroup 6 0x8e29edd10711e6471c1a881cd274a317427092bf27b30d8462053d7a20e17440c288f1227214ac39c88f3238e22f412087d307660f543e9878b06a207343d593a50bbe138492c93d5121d478e1288c590ba2441c478913923c614ac0c28af2a3c72bcc0958c4f030a4e9449283510f86317c3e98bdd23c649923e1d10711e6471c0c281cb11e244e42e88529006e249447791630bc6145462e8bdd24961dac0fd821b11be0174215808710024eec3e153d58b4e080462691c30bbe49642408c52a7a7049c25b48a587ea1b543698621114944b68968e98a7a313c43788724a79f16bc30453cd86ae1fa2273c4e709654f2e02591a8a7930fa42e353c788521dda9e2c8e7001d4f0e1d483d4a78317242fb53bf8ae208e2979c4e125e54ef61d89204a777080c1d187831dc54ee63ae8774a76f0264051802ca76b1a5c34c863aa7674cdc62653b185160a929d7c6530ead4eb647188ab07e94eae3cb83828d631ac431d534b81fe4d2c251534f80ee071c9a753a981fe05029d3c0ff04354cde1019336a74b06bc542824117b92bf657e8afb0b0631b257ec57d0aee2bf29d1c8ad10a91bce37c86f30c754e8632a8408a73f00b49cec207023a08c29cdc68f0b0a1d742f3845f08221b5c24f88cd119e4ddc4a785a10f5d4e660fd821ca623114c9888458a5db03fc97653978a4e4b442425395918e25429c9c527243b48743b8539187da3c42986c8cd129a4c329bbc8c1116a22e43bc843b03560d449bb538f840e046c118538d9092087a457c8af12754e2e45c894ca6a74d4c10d5389884a04948a543299e860ca4791538787da1a3c7a891451eb54e168b68886a7071e2c2ee858f23321b96372929d0f894e0689685f8a6ff24ec47b85f8a6fb1b0435e8408a6f71e5c3e653798ada11629bbc07703e94dd620e84aea6e716942405371918222d4950529d8d7a4a729b7c55d0ae207ba9b6c051080d4dae20891dca6d317242bb84cf07da4b3a96ad2d50a554d9e11c892f823604840164463882224ba230c46308c21fba9b2c28b00e94d8e87d85f6a6c302940f6535f8ab615bc0f9481f903e003a9aec1ab04354d6e32e91a8a6b315c40fa534fa69e14a29abc8cf11e94d560dc81f4a6a715442505351897a47729a7c3eb08ad4d3636b84a5094615449a5c5a704354d261f5873923114d1e4188214a68b47248e753438ada12da989c0db26254bce04192f2928b0fec4a253418736087299fc3eb08f94cf6467894f0f69360e1f685cf1b0614a299dc0ff070148f691e852aa6731b443d7533787464a3299ac05108114cce39a90f8a663127c90387aea65f06bc07f81cb265b471c97d532b8aa643fa994c57104654c9e20880ff264e4bea959d2b30a554c9e45a843aa5ef161c39c853f07d610f497b8438a64b06bc2c4845f01fe086c42188451182471c46781cd094205f42a7920b23314c8e462883aa2d71e2c8b553158eba4c52497c0ff125d4c86056931f803a068298ec7970f8d4c6e4678844a4af1ce492b531986ae073498bc5530ee94c5636b87aea627174c41888bd042a169c23e53118d3246a2235c46b0c754c3e925873f24794c3624f930b8b4a1eba984c5a90f614c1e1628384a60b028c2008452926f162c49b44838b4e120a981c75d0f5d4c061048238a5ff011c05652fd8046068297dc843119a24ba97cc40f22954bde2a8876f03a14bd62a88438a5e7160c347843d087615442a781cb0a4a1dc2978c7830d5b1d743d844ad8d5a12b423952ef883a12c2976c41109414bae470890aa5d3012c20352e7928202b2972c68f24514b8e383843aa5c302a434d816702ca115402880bf01e94b7e08c8164a5bb06bc0fd821aa5b744ec29352d98b9a17e40fd88ef22c6086a33fc67f04354b5e76b85f8a5ab44e447885f8a5a70fb4294847b25a3231446d52bf8b921cfc95f52cf8a5244e447885f691af173c1f688d70a511fde24f870d0fee249a966c1bd00594b2e2e184b6a593160c2fe52c780ee072a962c65908114b0e23484ae8fcb3c843f282faa583169c25052bf8bee44ec29552bd837a05ea95dc53f23060d3a3f7c7ef11c515563b58554a573193c20452b78b1a466295ad1c71182162493b91fca56721840e552a1a5421dc2958c68f08794916460924525360fac39c853ea55f015c32e8280a55b1e2c3e352ab8f8217f2950c54f086d4a6e347877aa4ff458c47785fca48b22d4460868f086e153c3bc51fb8f161f128eec45f093d473e2e69244a38346248cc819f0811469e02a8408890f121c2e351938dae127a8a2c64f080944de13e827b23511bae375872482ff00cc0bf912f810e252647587fe928b10742284943a3923a624a0c047009614e2035c06b0ae524fe20f863a926f1754304493588f6127c46588be925f1794950492b8b1e4a6a1ffc51907fd1bae35286ea924b178c8e7491b8c8a469a48cc5f12289244628a9136921f178c8974905840649fa449c5c911250e061d1838091ff178c8ee42718c9209c247ec5e323f523e612e892a91db097c8c9421f8bd2087a141c25d050517f62f185fc85ff098417f430384c20c0a15bc25f056d0ace12f82b2856b097c15a42b984be0ae21fac3df07e90fde1ef83f68a5b1454296426f84b609ba250c5e5094114ae28a852a8a4f145429345fb8bc617ea3d8c5e70f61)))) (q (q (ReplayFast.packedGroup 6 0x2a2c0978fc8a75f32141228ad50bb22e6458f93af0f220e3c66353afa7961eac39c8d0317a317444394b51a40a1e2c3b193af0f552b565a88bd1030e2b525a8c18303162d423efc7dd0fbd4b3639a8310995f06fc96647df8fbe32bc5cc519389a2117c2089192a5a7134422f92d2995f0d841b394130fbe2c7ca059425195d506608a8234a8170d9ca0987df28422c7a9dec5d728312d3e1c78c168fbf0d9c1a8941f285a50f43ef8b2b169e0fe42ae93bc969f062c2e8873f169d2cae1c78b2a969f15eca2247df8fba1f7ca16836706c250d45a7943716821a3c2ec940b238550d6a1e941f031617442bd8367285a51041a89435288b4f8c91e544389e6183a7e5c31b1f95510639c91c48fbf1f7ca1fc3a907ad50f6a16943b86ce2b128dbc7d7236d50e68ed855f07f150de2c883f8a86b1e5c1d687c70aba0fe2a16d42d1726504ca0f87dd030e3edaa19c1af16ad50c63ae8b9aa85f0ebc994c115046d46de994860d0aba157c8db48af915e1de2a16d41f28261f74a12542b8b22140c22c53298b6616c41d9932928530ecc3e35427a82650960c18fb6a8470ebc11b44fb8bae13eaa0fc36116ea1f74a0f941306ce0d845819421830a3edaa0fc36118fd50761d583d6a817502c824541b83f64a32a0cc4fd0c1d505e2ec860ea82b11cc2e353978b9e0fb49cb541386ce0d840d25411a2ea2022a07c69b0a0a1152a06c1710381502e325869d0eaf18ac3ab540980a6501e32d8280a78f33243ae93c6a80702a422a53ff99fe1cfc64047778b024ffa296c5150a5a235446e913911be1fe449981cf085a1dda9facb2d265e2caa9e3cc7519864fd46605179835e45e4946454180aa46a2296c5150a8214b4a0181cf10521fe446f893d278d500e2158433280550163ba87790e7e1a3c63c540391be24c43bb54018b3617e29ffc57b0b122d329fec5cf0a5519ce33a86730ae54fee38082eca5a34b4425853f98b9214aa9fbc4d11b0535ae5a885831ad54b4617384aea3a3196c3ab50cd917a1202541c5cf09024b44295439984de2a0c1cc5025a04a0c7c8e85025a19a42027f3cfe720494fd639f932e8fd31fa42fb4fe7863e3f9a9f8c65727e14fce34282a8a7e30b44140532f8b9248f2812d32f20494fbe2bd873f0b9e48f29f6c3ed0a514fae3ae8d04a7d31d7491e53e78eea4f963e085f6a7c71d7459053db8eba342a9ecc5891182471c3bc855303994f5639990f8a79706bc60553a581720aca997c31b1fe53f9e1968fe69c93384c18d8e48a19b0c6c86652b38752448a8c6c2bb05a544ee161863a89f713ec3074c6b8b221832634c4332075318e8c6886a95ef3bb474181391ec92bd627085fa9513160448741a98352315a4acd3cb08a122960c18924835322945b78c4f035209344ac8aff0fbe493457a8a710d7a1b0457b80f3080a036c1f68f5092b3313c0d48b6f114a25645444afd8eba06bc0fd924092b30914126932f0bb21f7c122824d17ba2a14761873912b2317a544c57d030a091412685d115122f8c0fd81af1d861ce42ec87dd2386318c9ea93371082210c41891c7042a072c06d808318d6445c63441a983522bca3f4c94711dd1f0e89d924a83534acc57e8b6f0f864f6a0d2c1a9002a06923e1cc59189e1f0c3f48c5d0eba441c4778ed307aa0e6c1d587b10f063132951c4d701b6243a3f4c35127c2154c62e87e927b11f0e627825102564e949f083510f864a8c5ee53e1830a24929eec12722514f6e5b792b3114a313c62d8c5927ba4f6a9efc8f3220d4f769438c5ea7b74f6c5ee52a383f606142e8852b11aa458c95183d4a7b706bc0c29265124a4ece1cd835107a94ace4528c4f0fb6316a452cc57189e22949d98b6e9d8706bc0fd857d030a1744959852b11aa23748b1883d1d86086a9d9d3b315e54f5e2bc92d2a767091412693d5265f2f742be81850fba17642e881af150a4cbc62880832566072c39c91c72386210c9d953d5848a2f741268a8527aa1e2c62f53d5835e15f40c287dd0bb217449978c51010648ec959532f835e07ec2c88609265e13ac10a8c5501fe19fa997d2590bae445c3048c51097213940418c5508224cba452c8a518ad4ede0c183571249478e06d80d5115b0fd4007c8ad001d207e1ef8ed30ba214541008783042a22543d7803d016a11dc40f48a595fa2dbc8f188a515e54bce146812705e13b06064802c914b313c62c81850482174488388f111e623d441888bd2272230445a91c7124614ac294873907be19149eb8c5f150a13849ef8ec113ae31749ea873b0ede4bcc10a870d01b2036c4524ec1a7be090488388f3238e2a14270818527b64f5c62f85d111e244e429585290c8a0f7c45a88c1106223bc76985e30a2a0f3c4eb8c5d257e1cec979875d188231447608c4d04021e0c10a88950f5e036c06a86d7269f1b54369916d10413b064ee89d9030a17443c8820907060e1418383051d824d3c0d593dd04720ab406493b6a69f14540e588df081e4d3a760c9dd13b21a5c34c8ec0a69f01dc9a782ad0abe4f729efc241220e23cc8e38a85030a4f6c9eb8c5f0ba223c489c852907be20c447785e3039a07240d58553035a06c403b807d13ae317495a868527be31341d593dd05594f7e76985d10a2a08043c18215112a1ebc06d80d5103f1b5c369881ea7bb1e44104838505ae) (ReplayFast.packedGroup 6 0x85ca0f85810b9617e447991c7039a05f426792ab248a1d643ae85b1190e2dd43e3839b24c951ee21e9469264a0d841a8947b290231e4955875d0fa6321aa40c361042e0d9c581941f079a10f4a3493250a5a0d4417e948118f50bf62c682fd02fa24945ba54818b1a085ca0f85810b9617e447988c1238e07340be85dd23321ce43ba87590eba481464352ab8b02136c95591eca8ff248c388547da19a23c2a3dc3610fb6320a893c6ff224d51de3e98cb6a64b0d8464249458d3616344a2443d86c23214a3b824506c22fa41b0843d03f62dd221ec52d0baa162ca3e817d0a720faca3b83d1049a09141b3836106a210f294bc845119e210c2f4947a887b24dc25c858b0baa2c0c5ba8a8b0b12507c21e8c832412240c2788c7918f631f404180db0ba64a5a21ec9370972162c2ea843d18f2445c2758c7b264a31f221ec5890d1e020c0e8924f087951f6296947707a224dc126824506ce0d841a88b0316ea2fa4545941f039a07ec414882b22c620c410d923501fe31ec2728c7ca8f703fc20888b90b3e12829a3c84101b6174c9a341cd8b120732a3cc5a5093d51de29694758b160fe2a37d18928de4662a39c20904a151c68cc918902ea51be02a81a0a8db16c42d98384846b090411a546b8a0a1a6c22c46ef8dde1f2c3e4855d0eca16c429c91990cb246ca11ac235252551a61b08c80a8cf036c2698140a8cb11c40165463896a12cc2b785c3047151862c682fca8b3136406d8f368d531aa4239542f8b1a116211ac3af022a50bc11a94590abe16cca2fc04d00a214e2a2ec68f21e54a4e95e92928dcb1e2c3725333870a4ccc1bf545b85160ba2949d29322874af411b8235037e450aa2cd2bd285e04540df823502ba081c04e802ca8af483c3e55455821a04440165453813a024401653f1809e4fc29a2d34523f951463e3944fa4261f22a26c5830bf1512e05481648fbf1a4c47388548a5b1f7c1b383610a5a2c0aa24c241285d50b612894298fb650faa0ec2412839509e36192e0a84b1a6c392481f8f061fa2296c52d0fbe0d8440f8c80a827082411a54058b6644929efc55f0ade115a40fc7df06c2207c642529d91e6473a574c2d90551207e1b087df18fe160c2f187df28260d841a885c913ce2dd40c2940f17d24a74643875d27c23a640d581ad036223bc47888f3106244e48e392b50a520724342843307d601dc63c845515d20f443ed91db1906207c63a4ae99f6e09047e48a8b02722ba4781849118f54a761a8940f17d206144f489ed0b92160c3e9878b076650a43e4855d0ada1d649ef88c1238e23640e4852900ee0fac94e86a51906483ca02864b08ad503e0d793e0a7ff109408984b08db31e0436c87aea75f02a422952d586c22dd256ac6431e42223414447dfa5aa2b541b3852d0eee4ebc3ef873f0b92061c2959139126623743fc93188fbf0d9c3ef8ac4a7eb02a4a0753af8fbe2e4a96ac7df17314af610281bd0465478e2e492d4987b14140b34bd1840a4af256ac7df0a5a2e523efcc3d15aa1f7c296836706c20d4458d8cff27fe06bc0c18bd0987b30f42e683670a5a2b543bb85f911e244e49258b18987b1f7c1a88afb835e229256ac7df06ce0d4456a8afb163e06bc4924afb8a5a34223efcafb06ce1f7c56a852d06a2478c61e93cb1249478e29687df06ce2b5457d83511a12340c1c78cc718ba478c8ed81ab1249478e1208aa715d21b346784b2b871e349a57dc7df06ce2c7a574c5770ba2135c06d85f7121e23c42d390cc95cf03648f147df8a5a0d9c1a887770fbe0f441e68ae9275e2b9c3e9835106ce14b49d78b2b0f2208249598afaa75f1ddc39f85d1031648f43e993e295d3060c574873f0ba2492c91e913911e23a643e993da95d3060c1c78ae9124a06ac60291db19812ba661a8d1d0412449463647df86a20d9c29687df15d20f2ca134ae98eee4ebc9f18b2b07562ba457385cd0e7e50b2595cb2b27c61ddc39f818b071e4fd29d7c3b3075a0e3c56e532f8a0a4b827edc8f11d311f7e9d787df06ce2c623efc3670a5a4ebc1eb93c7071e3f6c61a87df1a393f6e1b08367282614b499793af07ae060c9e39425025609445a892050f161b0c2d985df0ae21f2411c8d0109c23f6ca22c4ab0a1d50969d783d715420904602540b808a03c29f4c4bd08be128a9e3c3bf03514ebe99783670a5a0d443bb873f0ba2062c91e875924094cbe1a883670a5a1ddc1b09413275e1cfc0c593c716364f8c99753c7a49644e449988dd0ff2062c39f877726314ebe3bb8351077e2c6460281831f6e0e3c9e381a90fbf0824892452d86ce0d841a887df07960f4412293af281614b4a22942515b63014606858903061cfc2e893e8a88b50949d794450b1206bc0c181cd105220ac8b19139249634149f585d9266e33048e194478e7248b2a22d3e316324c3e2bd930ea85b062c91e452da8160d441b083670fbe0f449d78245285a2d5c2f48b93158a2e6c2bd873f030e50cc3ae88730a5a173c5c69117171d502e1b0940b16e9510615d837ea8170d841b3940b160550f62e087c8a8170d843ef8245283e502c63f54358dae1ed2a16c3610fbe0f2c1e894258bb22d42a10c20b0621507e0d78be8a81706142e8835106c20d9c3ef83d1275e162412281cd105220ac8b1883117d20d84a0987df07a209340fd821b042a)) (q (ReplayFast.packedGroup 6 0x363c6ed8e5f067a391c1ba83029b1f12542048d7500ca39a49028d8e9aeb35d42268ddc9b4b096c436886922ea45ec138861f04de000c01f863d0c2a191c16782b70a8338a46e98e31092a14d42a04d979b42537c3618d969ae3187c6b8826e9b2f0c5c2f785eb1b2e09bc429884d115621ac6d88da5077e1f826d2c5ed0bd60bdc17a8709025636a4288850f0916109c23a8da700860fd26cbc6471b5e1e8c6d84d718c8e36bc3218dab0c92369c01a803f1ae252e46cb4da19baa537c18b8da11c6e538c7118da5109645c48bd94eb1c820b8c1738e17050e36eaa75c6a30c360adc6dd800705c2539470b54e780c653926eacdd529c70b3c6d04e438bda17c460185ed0bde0e8c67e4dd5a9be0c5c6d08e2306de3694425917122f61fd472082b50566186400380b9051236ec1728e169b4b096c2b385690ad61564138861f0726369401f8e43092a01946ea54b98a6a52e2a6fc2751b36537ca7194e71c2253a633885ed0bde1a9438b8700a9cf3824a7483bf1c1653ac70694e71bc553ae36885ed0be20e6c3fa82ef05d645ec05f806f10d204a409582f4a9d317bc2f58e130e3e1f82a72c66b0511538e13a8d9b29ca538aa73c3cf1c2553962db85b9256617ac2f88361054e0abc132828d008a378c0aa825103ba0d3c1a386530e620c54011802b01e21aec31d54e384ea17bc2f58e1329c31b0c3f054df84ea0b3c6cd54dd80c6491aa6dc1fb0b9a0852a6cc1f304a5535e47793c18aee4f02a6ac5eb0be20952a69c0670251534601d861e8c1b164c30654cfa21e0f3c11854cd869214d41a3407380e601bc2584b518fb62d42a65c6612993190c3ef94c780763c82a62d1830812012c15754c38892460aa60c2f923360a22a0cc3af283147562c9824923a952fe20884c3094150661209418a97b091c1e94d5b8b0215fc6ad54bb8ae21f1417187c69aab1cc4188443d808a052421e4d4f9aaa353c2618d5e9aab12f42678d54a9731134327804b08154ea626093a8a26714ac8999234a72f15e49cb54b78afe130c2fb54b582e6031c01654918afe17f2a46c5430aa217dc87d821c929f132436b894f0f5e15142a785f726ae127a4a7c94f12a2233c47b849f0a8617daa34c57f09b61fa2902c04b0c9e11342044b518d56195c16686ce85970b2c02780f493bf26bc34789a4932b1f4ca488995291a48141f286330aba1f4ca3489df16a151a6a3487d306c60f52a34c995291a00640158027004248142ae878b0fa652d49009468a96b1f4ca4d8b50a8ff1604a3f85fca95f248c47a547fa8fe23d24cad4af132952ce2ee85df235152be1338263002e0094a57826704c609943e983d705a6052c17454b1884e1a724cac26704d20dfc3e983d5132a003aa57c2d30d9a03c2a46c7d307aa14b43c587d30bba4804a4654ad869e52ae0ba8314a953004400e81a2a94f160426a93e6a94b27f4500920ea947124428754a1803e0084907549f801e0f52a4ec64304dd526e1b083d4a1330dd484c5259a4b22dbaa4cc81d11f5525e11e8232a92b036c0a349df8a7248143e983d707aa077c4ef549389ca1822125c24b07f152462ee948f8a5a0f52a46d2050aba1f4c3c587c916a25224909548ba6c6086a4efc55d0bba277ca44c5dd290f1d3c32a918893bf521c01389dea7cb4f943bc54878bba483c3a79488a907008c0d349df8aba520ca43920f004251a24cac9df071e2652a44c55d28de462432a9487805200ac9075485809a069aa41c0170032483aa40c5d50b161832a3dc7ad27c62c7aa34c1a1005a0f9429c52d58b0217e2007c36106ce2c0c00792d4a89f172c2fb479d8f3a171a11ac5cb09aa17da007c361046a003c545532b8bba14fa97ac051087925160998f72887b02fc078400f887a51a474c88f1117a1734296836106a232144a292f518f6036c00783eb0909003e29085cd1d3223c447989e713d64bd463d800f02fa23042ee932a801f036c418800f26254bd674c88f3238e22d446085cd0b064bd24a2c4b909c2135c26e84cb190631ec63c894518f94bd62ed92f5265605f40e681c90aa6020c3ba8c790e72465a97ac58307d60fec63c808325ea43fa995c5830a7214fc2c6873918f21dd4041932a801f471c0e6821527b207240d681b103fe190403e8083001d507e3c885c6a64b0b5c154400f801e0fda975d2eb0d25482e132826305512216029853e8dcb1a149ef42fd80a6015c29c42358dca0bf4296836113da27a45f483b304691b9621e94690b060bf4296836106a232145f48b75190e3a643ae88f311821dd439c94490abe06ac492817d0b6317748cc44ff8dca1eaa17ed47b264a085c21e94690a5a0d9c1b083511606507c27f8c790b620bf463d45b198f2172c2c683510bba47e42d88c8707621e2c4f489ed289e48122d8c5810eba4eec2fc8c7511e6470c460920a89ff0d845ba852d06c216c463d843d28d20d9c5818217283e4c942c0835103f6249474c817d11de23cc8b191c70436074407c807701062a2c27f816101da310227fc5db0b0212e427f9245190516c621e946906ce0d845818217283e51ec99285810a5a0d441df85cb099e17e487f88f30106471c54581cd02fa16c4a408b7503f60f5c1098885248342ec0ac8f3a910b320c4f489ed05f621ac3778885190e1d749208394a9030e6c9328b748b63) (q (ReplayFast.packedGroup 6 0xb74a688db51bca35d470046179cda373471094e72336472a284c39b057a16dc2dc861525660efc00285eb0be209d41b0949b07a6353c30b86e105b2382c7088db7239621b44358801100e35cc28482509ae736346c782ae8a1336dc0588e0b025e034c2f685eb1ae60abc6bc81610e3e00c402e808701be109c23a85089ae717b40ad8e0f0936390c65f4d4f8bda17c416b82a5029e534a370c317000a5344426886b10a6202c01d861506c20f4ca4d8275057a16dc2dc92b3077e185c16c8d73055e35fc8e58e411c7e1b846a78d8f83ba1e8c1a746e19c7e198438186c50d7e1c8ca6486e1084e012c2044d4f816217b42f585f11b1e037c23a82510152056c71e87051a9e126c6b24d8f8bd617c409582509aff36ec6e38dc905ef1c1c17b4d73862e5344426886b10a6200c405803b05361c7c6c68d7f1b7635cc09c82f49aff17ac2f88d7f04a1363614d856b0ab207cc0c98199121a362e3d183489aff02c406985ed0bd604ac0b082f501be35fc23a805d010e362621385088c2f0a9ca7482f08c2b001406982750c2e0b4c30a82bb0ff5185613a800501a617bc2f882d305760ef430a4d7ba9a235d644694e68c2b185472e4d5387860f0471a490d84d20a2ca5586370059239e2f585f111cb0d941294617800a09d430b94d502560c5c30a8e451c26220ca684877909a21ac17c87030fc11fee2f887fb10ab0e841cf8bfa8ff717bc2f88cc9073a30323fad41101b91b867058e3d1c7e38ec21794ca8dbb394c1e38e448c2f381430ac5ef0bd653822f0cdeb078e37c2285cdeb078637ca05ece41078e393a05dc05f29c90016a6f8275062e368400280bb006a187c425884d22e245ec43580bd0bc236b4a74850b1b55178613a94df1b42001405d8317006a187c425917122f6213443582cf0179150602f828886ef17bc2f587e0817b01dc12d82d3017a0ddc2a094e9055115062f685ef0bd617c470f805f0512186415a836b06de396c1de83bf05ea0bdc095813f0e0617821bbc5ed0be20ddc05f806f025204ac17282e105ea0f0c72d43778bde17c41bb8dc902661fec17a836b06de0efc1de8e5a86ef17b42f786a50cfa1c04381871b05f204cc09f8dc4817b38bca748e2d08b6385417182e51c4e36e41e1813305e902ee0028da129be09d418b854105a602ec7178d8d06ee02f46e482871c3e17b42f785eb0be20a6c733864304de212c426917b10d61fec1b5836f1cb60ef41df82f70e061c2c2f0d4a31cc102f62f685f1017902ee2f685f129d202ec7168d8b0bc202f46e345e1a9d20a1c70e82e30bc23964434836f22f61fea05dc64304de212c426917b10d602ec6be86151ae60a1c3fd8d7b06de0b8c6c046158bd61854381870b001212440a694448c2b0bdc1e182e71b0102ee321826f109a21ac2f685f10bc2185c05d80bd817e02f205dc64304de213443580bb0c2a0bda30bc5ed0bd6124438d81570a1d02ee321826f109a21ac05d82f90c2b1c2c7158dc5050e386a2f0c6a50bda17bc172867d0e021c0c38d82f705f202ee09580ba8a830014a6f8317059e36b4a748dab0c8609bc42591710a17142c16c8d9c8a171994144806305be364a1bbc1551c0105268de884a800b365c167800481770efc2f585f1078e052409b8db5017636fa0a4c5eb0be237ec72680bb83ce095a002c31729be36846cb8da5000a212c429917122f6239445588030a82185432480430176052428584310bc212441bb45e19c561a8c30d87f5056e371472b800729ca0b8470d450b8bda17c41fa847506ee142c0958133027e371405f812900b601bca728e1a8a170be40438709000e38ac227c6a3056d0dde2f685eb0a12142c381812b05f1052603b85ed0ace17ac2ac842708a6115c24887210a1e04ac0ac814d010e01746da40bb8c2a010c3248da50292109c3ef80ba82930ddc1fa85e10e12052424880ed089d17861bb85ed0bd60be4095850b089e131c26e8d650d8a3572285c5ed0bd61244285444f8bda17c422743778bda17ac2f8847502920be4095850b06ee113e7158d890d46186c15b8dc5015e534a1bbc5ed0bd6135c26084d31aa505262f685eb0be21c0c38485091c563624351861b056e371405780bd8292534a05dc615084e0fdc1fa85150b9e178422786a30c360ad415b80bd0176185c3848481117e0ddc44a46178bc2159c2ac82f90dba12e430b84508dbb120445f88cb112a1e0c37086dd0cd2128230bc5ed0bd6135c260869b1ac9113e6be8e2d089e38ac38482f7078e0a8c71246158c2e1a8c7144541800a0c5c02884950caa102421388550fbe1502002c3170c3e001413745418caa014424a84090c2a1a8c8d883170bd617c4425885122f6209c15b80af000615046ba819d01e204ac17a82f9077e1c241298dfd240a111c6c44855862e109c3ef86150d4600d442a890d0c3d18567168d8f0c291f7e32187070cc21f7c1374855884e0c5c01a861f10a6215440188e710ee190c38386610d2521de43b8e2d1b1f111c7158709027e0be243bc42700a20adc0578007010e18f609580f08c2f38a430d82b70fea370c0038e5529ca0b8470c454180a212548d884090a42150430acd7d089a38b22a0c2b5056e02bc006819101e204ac1c682f4800b191c32186490c2e185431e8317005e000c0028035007e150415b886310ee) (ReplayFast.packedGroup 6 0x372270ac64f2351384e2ca80ab03dd384684f83752195383e2bd9216957b136426a84bf1579383628a85cf117502364cf899b0059022e045800101191dce3b985450ef5360e268868f1b051b961f586e49c170d949b04e09869e0d1c39883149c0f047c4684e05937226f40164dfd8376025c0f74df786ca07b26f9c3b5282537c68f9855d22d537ae08c84ef25dd37963ae87830dae4cc26f1c78b0f8e51442ae94889bbb1d8c1884ddb8b2213ac3054dd9873e2e6a6eac6d7097e1c426e9c50528953746279860b0ab6157c25885c30461372e2e793ec9b930e7c6064dc78af24fda6e2c57f23d912b62d784ac9b87160495f4d838af2360a46bc57911ad35ee2bf929a8bc30d9c2f04d6b84ca35ea410c1bd299d1fc63bb8d6a8a2f163498244678a2e1fc20b7c51702dd0f8e1f1846688370f8c41043e187c2106a373c6590dcd37062eb94929b7f06e4a4b42cb81860b2a138c25b04e136f62bb85c9259d36a60dc8da88ddb162c376424b8b26092a6ddc245236d0d161a294089b7316348fc4db78f060e7c3564db58f2248026d9c307235536c625a84b3084a51926d6c5f509b636ae47a89230e2936a611e91da8ca31464328449f8986104424f4da58b8e12b606584ac926b117c49a48e789ae121447393c09b4708242f887910bbe171a6d0c2090461367e22f94be9b3b46546cdc3c10786402a6ccc3b11329365e1f283e70b1a4eba6c9c3a907a535fe2c585d5231135f61f483e709e604642584d7987ca0f9c2c88503275d35c607c807702b926364c6868f1309354e2e594a68f3b0f941f4851b0bba1e748c44a758752083a4f0c3a30f6226d62a9821c932f006401386c101e925d62e584bd08be51f49e048e7918a23d2472c3e507ce029c2ca845290ef296c52b83ed14c5208e1ac81cc8ff709d41a4471d8eba4f3238cc5d30b0e061496946ed8baa14e2373c53508151b762c991908bc315ac2ac80a9048e07d22dcc36107a516b62fd90fb043d159e2cd85a923ad142e1d18c4c86830ea434f400580720014627433380a219548d8416b81224ec205ec6ed0dce18ea01cc3330bc20ccc6d086dd00720efc6d5815502b20d040b580bd0e3a126e17182ac831b09a4133838682d70ccc6d083bf093605ac16a8da5055905ae2d686d1093605ac01c85b90b6e0e1c1348307031a009c05f82ed051a228a0c6c16b0b6e16e41c3830504d20ccc01c818d1b5605540a582af0ace142a0c6c5ed0be200840c6814b025106362f6818c893716b4199871f0db906360c6849b142916b61998a750db90cde4cb8975136a49944f04333877e17ac1b285f104a605ac01c80050b7216dc2f78e050fc21b0419b804f066603d40618386866f00e42f585ef077e0d942f882531c0a1f842d683370d821af42ac800510461c8c97091c126da1c6438f83171bd6378c6fe8dfb1c0237dc21787de866f208c09585eb0bde0efc1b285f104a638143f0870302d616e42db83370ff60e0c1c38de505ba0b6c6f58e011b6a19ac03194c090470efc2f585ef06ca17c41298e050fc200e400286c101e5116e12e845a8acf159c2b593648ff716e42db838305aa0e1a2b4c01701e905ae1df85f10bde0ef40b5450b809e00b21a0ce3d078e3932181c5cb277505ae0b583bf0ff637ca0b5c3bf0bd617c44728da0807300e42f0816b0072142c1df818d1afe36a46ce85b90b6e0c0c19c8d78860735fc17082a4831b36fc1e38dba82d7354c01cc039000a16e42db816b07060cd44738d991b2e37420b5c16b00720efc18b85670ad217bc2f5856b0ab21fec6f98da31c1a535401d812b1c6e397443b861e82d700e41df80050b7216dc199833f070636c201cc50b077e0c5c2f785eb0be235c4199833f068235f46c98db51b7a36cc6e582530072084c0b5872b038606341de882306d646b41814d7d9ae20ccc1df85b90b6e35e62f785f1077a0b6c1c34d71877e142c18b85ef0be235e46c98d9b077a35c416d82e706d6212c6cf8dad22f60ad635182b49af335e42f585f11afa23946da4d7d80760c5c2f785f10c3e212c1de917122f60b6c17382e106d623b46f38e151c5e36e405d8d7c9af317bc2f88de31b6e0ef416d82e705c20dac7048e111c0e23b4431885b1b7202ec6bc4db98bd617c40f3814f04ad36c62b385690ad615643fd8da31bb2365e1098b6e8a17365c28588e7877e239a6cbcd970db936be40088629b570efca6a4da784064a326cbc50b01f20efca6a85eb0be2365ca6a85ef0bd6369a6d4c5eb0ad617c42ac94d89b4f058439187e09b4b53542f585f11b2d36866a98d9d9c6e0f1c7254d97814a094a543c08714f7200c429450b9c0a03e428581630e4629d61df83768a17366400285eb0be217842858deb073604bc53d8a75150e49941b28a709b1f16e42db91229b1b077c1294d81807602c43fa82729aff053ca6a471d8e3a0dda6bdc62d051e00b26bad4e10f551fee3fd85ef0be235ce5fe8cd9074632e2370c8b524e5185e0d7928e8a13056c3924005800a034c284861584ea0b4a284c615077e001418b82bd0a1209d41b086e105b60b5416e86171c1636ec70b8d7b1c811b866b98e368c2f185c3704d738bda17c470694d1109a21ac8e582f51b8204ac09c812900ce360230bc3bf05b60b5416e83cf0c2d353e8ba94d08dc30f4c6f182db05aa))))) (q (q (q (ReplayFast.packedGroup 6 0x551c6ab8bb724aa4992abfd5832b0a55fcac3c38d197556163918db4ab075604abf88fd11de23cc8b191c72b060d64589558383f62c4c977c1af25dd56062c08589168555fe3618b70a6bb4d749b4557d82fa034ca6d557b80ee05f40f65579882212ec21c535d82fa382a927c0f926b9073e0e7924f24e555de02681a2aaeb174c0fd88291056458c418821b042a03e40698162aae70af491b54f18ada157434d94f0aae3389c169533f88be4cfaab7c0a502cd444ea2a815c9c4706bc889821a80e302a434d8e2327e901b6038806caadb133c23d556b835e34549548d3aa7db13449f6556986ca3672ab3c0db07da2442ab2c1fb12215006a0086ac9c3f082c70f5563821a0572ab0c09f033207b2aafd307005945968b2821ea80b0edca0252ef8436074407c92eeaabb20a4142555b82fa4f62aacc3b71735555e2758cf8a4bf2894514925f236d55561db9440aaa7088407c8164aaa31924139554fa1fa11caaa6d45f01e1552e200894128be0bf402c536b89764daa991d32308f9552600b915caa8f16041d0875d035e391c2b3953b91de54ec0fb554586b245e2aa1c0ed02cd497e158925eaa831394305553f8b26182aa9ec3c30e2554ee2ce85f8a7cf16049f353178a8e4c5aa9cc35924c154de347858511821dec2a791eea5431344950553586aa31faa99c35506b22c0aa98d39b1a7954be1ce8c74aa5b0fb4a9452a18b9e0fb434792a0aa570d94a6755298af6173c29354a78376529aa93d1370b8d549679d8ed1025a3e32950c5852541548e20e84ef262154863a8874b0c75540e2c285cf07da149c3b7843692b3107427585912a0625629c9c57b2725547e1938770aa3b216c404551b8d0a1ce43b8526789a2499aa89d513167554660be834eaa2f16442758608a4fb49f416952a18a4e236c89c915112664a828a9d1530ee944de3cb9137070a1ace3598472aa2b1304895551387da4512a88c4c109414bb6269845f25d9244e2c58912aa1f164420e84eb08a519b61f3866c9c6f173c1f68e36aa1b10b445c550b86ae31daa84c791070a449416386cea7db173c34793ed11ae44e42a7893323dd45062699140aa0f162ca2f94c0a9e74a2ca79550586d240ba4acc4eb083a16444ac8e5caa0719543258450a693201c3ff477b918222d43bd9349086d4c261ac85890eba0e8498452bb883a4aea8b2d1650285451681c9145207922de30b88b7105d39662f48e588a93152445d4e5988be03fc2608e5904361524a80c8bb1081350673e8e810c0e39c2695cd410d1e34aaa7fc64b0d3953f61d08d0a82db116c02f816ca9f70e7466154f98ea21d2c8ae54f78e9e4662721d1631da6390aa7ac4ef223d512e045805f28961ff2a79c7ab0e924422a78c0a908b149b63b9926d0e1953be195906c9c5718b431b87671c5518d61328634a9db189c316869c8c5318a4317826504c61a74153523d8af648f2a75c5a508f930f60538c3ca9d314b41ed54e79da61ed29adc05726b5539620384052306012c32782aea9c7195420253098eea24c48b18ed326124a32a6fc27b069d536627792dea9ab014c8cf54d382fa533e13a834ea95b52b41a454cb82ea0c4aa64c12500e953062c58913258a1bb2a5cc44912821022a53c4210ca1528e35582c8a21b098c13382d2890b0abc9da910c88ff11fc2cc8484a92f3b4c356549399860e8c68550c5863a4312a3ec7532221443615782a50cee4432908d21123dd4ae622392b8a8cb05d419a8310a89f05d41c1544ba2e20a0aa22c52d07a5504e1bc82d2895312a42e352298b0a1a3c2689228928b3ad44a29018a82306bc916540985160aa29fdc0ff09414fde02891a8a79b06bc9d353afa09640643839048a1b742a486d870721b14dce2ac85c6a6db194c32a853ea60b108422c52ef80ee0592970c4bd289d4b6e21284b6a5a71d7473052cf85760baa95fc0c905e14aee70384b5254b0494016529b8b02172c39f919aa51f32ec0418a96a4df1f6c900525387464bc290bc4bd1a8147e63ae8d0ea3db320c8ebc5810bf223cc46091c7263146de5128a29005946c610d80f9096d466e26783ed25b617da8cac4b3096e107428951378bde1e5c8ac8384a22346642c692baa1f71e0c26787e8a197098c1a343ff8b1a0ffa13ec27d069d42e62e5944ca13f2c741ab8c829d1f25040f74e6d92462272734c35506b22c1a733ce4f0e2939860d7923e9cbf1a3c9bb4dc9873a332242ac8551b92306272ec59109d63a3a72dc3a10e5a151c8aa4e5988be03fc10d931b0941395e93787789cab39048054947835e1d744a38e47a2c63b4c7234e53a182405c30390b89c9f247448f8ed3117a1ec4725c59b26e5251e1ac8589126220a43ba832f10451cb63ae83a107921cb444b85a9128d391e1d08e438d5a16a49464681873e1a046db4e41a14a181c8544e3f873a06bc6d39111050938f68b18ed3043e16a43564e3b8b120d643bc46178b12185a71bc4850e2a231e46389269c6b38d43478cd49c6b16142e783ed0e7e4e4a718c7d1255938be22f84111bc938b63ae8cd88c6b18bc133863527f538ae1f3851b0ae538a62f785190bba1e2c87e4e2781ca03a40164e258b1e06549524e23a26e0aba70fc3051c3d38862ae85710b2d387e0db817a9c3b06ec03a4e1b8222386621093649c2f156c9294dc9873a) (ReplayFast.packedGroup 6 0x23043b9832d16e92d0e045815f113e2f1c81b83b720362d0c0268053231a2dba5a1c15f0116227c1db8595014e070c0958e211c2e4dec85c8b431d52512c7fc50b985320b9422b805102b9406e3c8901b034e05cca27501b8b2a1e442cb8dfd036e267c80d503786ca0edc6ce501b933602341589306978f057c8f88bc71c530d545ba4bc782be227c2ee8f67014e38945e3921f0376266c4cf802d1c52558a5e3c89f02be022c92d85dd178e3d9e2ca819b2a952f1e2c080a7076e53644cd899f172e2e4426485fd11e623046ab81d716de386c1589124913f2f1c6704897912e227c76988f728012f1e045815f1ece2f1c2c08e0b02fa2e342e688fd11e220c489c94db19be3144069852b0e720d9413a87fb282636727b3c15f23e22f1e5c68bb7872231e2155c365055525d60ae816701f212e4250408b978e25d40af808b176e37261c5838d16e92ede0538dc9071a2eda6e4c5810b9617e447791631b0a06ac1b2921e8117022c1c88b888117057c053808b197a2d04626408b82be31d42c085cb0bf223bc8b18e0b01160d4490f8b89035607ec1e0821c811731d48f885810b9617e466088f1227205f429483f327fa1cf439d80a7038604ac1b28ea701161ff43ff91ad109a0bfc139901b06723fa2652c3a11b912dee2ec87d90a0e183a0afc15f16f617648a78b1296f7057c2ec914f035e16241ac8f67206a40dc9848e47128e1ce44148b7b24c247f40be8913194940de6548391177940d63e895049ecf0d642c4815f0bb2453c7b38b8d03f645e40be818519be40ce3a989129fd70edc7344f678bb2453c1cd83a119ce39a68c8855d1c6136e639c891292eb561c5c647df83f6060c8bc415f92ea057c64083911729057e4ba8b1b02be25d40d7858906b21f7ca7e8d0b172a391c0fd882922f247f40be849319fd1f7e1ac815f12ea36e418b812b076e39a4054900d18b209d43ef4e69972a0f0c8058c592aaa0cd42498faf1c7f061467f4db992ea2f1a5c0c38b071a2e025e3cb9513570e3466147dfa0523fac75480350c3e214c401808700be01747fc8f6705320b9481987df20691ba628294f10dd125d64ba89ab16060e445624b4387863a8ca258ff696132b4c1c88b0892eb2d0c4d5897502bd2dde8b18e3d043e07ec56b497596ee23ec45088f3118223bc769858112ea35643f08bc71b2f0f1c80c4bc7978e0f249f18b21163a1de438387b49ab31b0c5794bc787422c824bacb7711e222f45e38b190152536458b8af3057609d45a082d3162a034c4ba4bc7876e496c3a98db90bba16342499197231236cc0cb819f07ca0faca8485c3041a2b144bc8b15163a17348ae92370cda135423d811108be12dc58b4b4393562d0a5e0c0f922512dde2c088fd220e17e456885cb0ea6465c5664b43961e0e345624b078d5a16a410e49ab82be2c1c5bb89ab0b020d64aa38b43217223f42fe8bc1178e12e48cb946107f61ce40be92610ff224f43b9868528052d0e2c083592a8e06bc47991c724c22d0c6ac88a527c232c26accb87030e2f4a5a1c58106b22c1c5a187e12a09319e6339036968723cc8e3926102fa17742c68539080251840d781d100ee23bc8b185052aa64bbc0b28167073607e405f912501e926ae2c08b430f220edc6ac90b911fa441c2fe8b930972365c5cb84c913561f345c78b910ada4b0a4d5cdb90dfe1bd437d8bbf135618ec3a491969ab30d642c081af11e623048e3926102fa355c6ac88a527c231fa6acc58106b223cc46091c724c205f46ab8b93030e2dd26abc3b70f2236e42ee858d233214e439c874907ca1dd43ac87cd22ba2df6134826706fd2dde0af8b0716ee2df43f0954717364994633c3c320312df62c083592a8e2df45e0850517712f0647e910717a52ee62c083592a8e23bc4799163238e4bbc0fd8b9a96fb06bc3a98493232e05f49308925238e2f1c47990b896ef2ddc85c88fd220e2e4c3a99197171d2dde1ac8581035e23bc4799163238e49840e8817d00ee124c5be8b76976f2e3c5a08b6e96fb06bc1ac93e1133226742c091c703a201dc93083b702562dbc89294d903f22e4410d805d020205fa5bbc3b7035e2e4c50b8a1903f6086c07c8c572aaa0aec0ae830505d20a2c7134b718caa46a2583c1af160e2dc41c58e3f071a361403b8b6d22c62d0447790b916f92dc65838359035e2dc44528b8896e32ddca979264968714143609426960f0d640d78b07073a38fc1c68d85236a01dc8b1817d11de124c85c910717822d045b94b07960e42e447e910717422e8c3a99196960f0d642c088f3238e49840be8493160d2d0627c9542960f0d640d78b8927c23302565c5dd256d057e670815f16822c1c1c88aca9683057c73481af176e2e320afcb412b022c4c0d7835902be4f845c6415f9686551c1ac81af171a07ec47e9265124a23bc479839b02fa458c8e3821b03a203e403b815f0fc236d46ab415f99be1e443a985dd0a7e466432a855d0f9a2dc4245849502bd2dc61f28db32a9210225a1c1af197636141c68b7122c623bc85c86cd17692d06ac08b4118ce2d0c5dc8359035e07ec8fe8185105245e4723839b23ea3562633cb13220e23cc8e388ef22c606bc1ac954723fa36145cf925b17792d065a08ce1171a39a46338391160d319e0d78bb7914a31e25a0cb410d86319a5a0d57f1682)) (q (ReplayFast.packedGroup 6 0x7ec0428285104a211c347883f12362c843ae8bb723de24c4499893922c63b4c5bb88bd22a208743da80f90aa21b5c384843b00ee05940ae84fd09e6034c7258b44923707ec2c2842d22f205f40c290331a09211e4128b7b108e2c240fd8585085a45e40c18cb4908f20945bd8b1d03f61614216917902fa06148198d6c904b2dec41284270d1e0e841cd8b7b194a36741e18c5f20260aec14c94ff0ce20baa412c3a11a1d0a16042815f0116109c14287030d1e197e3f08d9720921c0c817829905460a7c7fe8eb51fea017c01a83910c96187c34e884b0cbe45c41444285850a0d644234285810a057c0458285104a211e57986c316392096932842d1a150a161d08ca529fa2c8468788fd035e4f844528d05190e56145dc40858116109c3c582850e061a3c04287d12092063e42394fe810b022c142868f02be07ec2c2812b15860d541ac891b12ee25ec2e688fd09b623bc47888f322c620c446088b50782523410e821f087610dc2a981b5036600dc3b880850ffa1ffc3f188250162063ca6d4ac381160a143c5815f0b0a109c3bd838d1586330c58d839103f645e462c817d030a084c6408cff076e50143a98f0f0a7e4db436693349587022c0af878b050a1dec347842729f60e6c3818b4726f61d945614b478e061bec561c3c329fe404a3bdd2ab0eb21a3c0fd858511fa136c47a91b512460e6c94187cc850b057c1428b7b071a3fac6624285850a341c48d815f01161f3c92a877a92370d6458d477b8b0a109c81783690d820e346618db529c640ec3bd8b4707da2d323bdc1fb1c7e45e2142c15f03f6022c2c2842711fa23bc4799163238e1dec58e81af06b24f84930828504362294680817d00ee03e464185dd0ea614fc977815d26da014424584088ef7057c92a92651ab1057e045861302be1dec5cb891b158617648ea85930c1612e42798b9b171e4e6c5c84ac38ef62e5248dc6dd17291dee2f986130116057c3bd835106aa2b0c48d8ac78fc2365a48dcac70b0a500c477916326c205f4052891b16ea2e248f882031726087c5b7936901f22e3c5bfc0ed02b91dee0af8613011616145bf8b970d1e4aac26d94030a9e23cc460877b1af61cfc5c94b7f82be022c2c28ac32556500c2a9875d11de458c6c28b9b17122b1e81b8b748ef716142ee858f0ef52b0e3098b968dcf0154373415fa7fa2b14045815f173610b60d785850bd21d741d08e470b2e24c441485a30b5210b43bc415f8c26022c92e8ac3158e40d45628b95172e1a3c26d949111e64f6426d949111e623046bd92ab0a9e1a3c2c288b5086e14943ac83b726f61b4437f832f02bd2b4e26d85852825057ea4888ef1196057c8ee8b7e95870d541ac8ac2958f2b1c569903517012b4e563903517492b1e2c28b8315a62b1c3479276970716140d78b830d1e4aac26d854f292223bc4799163118222d49ec8d851af610dc0be85251746504e2ee924497072e9c1c58b82a4bb184c04593fd24ba109c5ca87d129024ef4a71903b17260fb45c7525da8262b1418b87ad0b0a49745cb868f09b652445b79559236a07e4892525d8b0a0e6c5cb868f2556136c3ac854f29224dec47986d10dfe230445a93d9172235ec21b925d0a4a057aa09c91b17122b142c28da722c623bc2fe84db172d500e26d85fc8fcf1f9c8f75401814a55bc0ae84b901f2524471e88eea7fb0d64562538b8ab612c29bfd18926fe4662309c6c316dd15068179049053e0a647fa8ffd006a017c04287fd0ffe45c44268f210c2615029bfc05526f910b614286ad085a4e2a983c539258a466295bc4cf2a054a0e368953ca4ef136c101839d236a524292ec411292223bc4659350a36b23bc4799163118249dc10e4bcd8eba2edc3bc859b26fd2ede3ae9282965f0e44647491b873a2e223adc38d165d165e1ac81af0b0a17a43ae8e47074207dc4988829251a16843bc82852a1a210a0afc58502be524447988c1116a1de42a7875b086e10ec01b891a82bf136c2618bcc8117022c2ec914f0b2e2edc0af808b0b261b745bd85d9229e182c27980a50b2e07ec1b281f50356339c3ae83a1043a21244a987b519c61b5c66e4b07871a227e1c88c748b2f022c2ec914f1719022e0af889f0b2e022c8da8e21160d47d60168dd3821a43f40ae4c3d814e1a6c9058595014e374c61e946b017e19b28dac595014e0d9490f856f28d642e63f0901b9b2e40ba70fc1931c3d022e2cb815f01162c1c81b8e2187223202583cb950b2f227c0af8597160e38841cd83a12ad23fe61c88c869c4323f4477916303f616042ca80a7043e087407c81ab02ca05740f784b901a62d060be890e960f16040538b0716862e6c3ae889716ea0d541e48b6f16822e3c2e585f911de23cc7698e3d11821ed407c877924ba1c1c5cb4b4387422e6a44bc581112d2c1e8f88b4306a2487c5cd8b9303560e8488388ef22c63b4c5834b43814e16541b2921f205e15bca3587e08b2f057c44f808b168640dc1db8d9d11fa23bc8b188f11062029c1db859702fa075c1c894db1c3627a44f680d3188244948c68e1784ee0ac22cbc1fb0b2a029c2cb8dfd035606dc10d80f902ba0e444f489ed1c4e31025e3c2bb05d12d0e0af808b206e38a40af808b113e2f1c81b85810b2a029c5a1921f03da15bc0db81a700aa014c9ef84531fd21a1425c85fd11e6) (q (ReplayFast.packedGroup 6 0x333259ac6850e192b4e66c928119711f9e14287e710492b0e158955e8fcf02143f38cd2949f06dc0c981ee8fcf057c2c085cd0bf223bc4789163106207ec1b287e7249e487a4bbc7590aa6153c10e8ccd07361f3436886ff26a2333a3f3c0a512ee382a30bd51f0ef115560c2852a82bf02140af85418d9a313a0e7c017005206820afc08502be17645bd914f039e2cdc59e8b3509a21a3c2a08b3f0aaa2ce427983c52a25155634784d108be104436b87f68a8317648a78b3516f62cf434784d10f161f448c8860f0aba13cc3e28b390da2117c20887f6839f02146668085050a057c5bd85d9229e15540e78ccb0b1206bc2f48cd509a21a3c30b875d0a82333c279914507da334230bc4d11a920fb438c914509e6350a0e7c28502be15542ec914f16f602142c58a4f039e34ec69c875d0fce185c64a47e78b120d5c0c187e724c1073e527815f0b160a142aa85d9229e073c30bc7531afe19548e041cf810a2dec0d78589078a13cc14285d9229e073c64b8d2b1a860d5c0c1875d24c22b0c30b41cf8bd202145bd81af0b120f142c582850bb212e42088b450d1e073c5698ca0839f16240d781ce968b16240d785e91a9a32743ae83570306498491688290e72237ca38831f1bd9073e1ab818324c2073c561c07715852b4e3ae8540949f057c2ec914f104b021466545558b1206bc2ec914f03f602142f4878b0fa2464473494810c1e380c2ae839b09e61f1494686d11082210c42288492272471c46788251a5234d469985d1030a47f420885550a5520962c48ccb26d634f40c28dca82bf02140af8b108ef70b94156415f850a02143bd815f104a334c2c48285010a3a64478913919a206146e58ccc904b0a143bd815f010a2d1a0afc589035e07ec042815f084e20945278a4d1a6e352c9548d1715a6326c1ab818324c245e4561839b012202741589125189d2b4e3c885dd035e1d4c6da87e10d7a1c8c3618ad300ee02749be853f02fa55d40e54ad3a38205940b39157266a03d40cf853e904b06bc04293b718ee07ec0d78e9911de458c10d80f90bba14645a2875303f606bc74c88ef22c6086c07c88f3238e23c4418815f0bba1624042956b104a2b4c0be853f07d62ddc5a6807703a20d44a3e4b779a9a4a0468c4b4d899e3a6447888bd0b9a02140ae816501a613d48958cb92502350a0afc589035e02140af8d371a9634b495480a91a2e2d346da87e10e46509a0afc1af010a4edc63b81fb035e3a644779163043603e42ee851902be2d163c88db50fc2001439186c302ca058c04e90fd01e9057e0fd81af1d3223bc8b1821b01f223cc8e388f110621624042815f104a2c260be84928ef716240d7828503f602143bd8b77161234dc6a2818507da372c48888d511ba034c8b187f9043635c40e54b09810a16240fd81af1d3223bc8b1821b01f223cc8e388f110622d1458492c6970702146694b77810a2ddc6694ad3899e471c45a88c10bba05f456981c725ee48a25c0c07723152dde0fd81af1d3223bc8b1821b01f223cc8e388f110624edc2c48085104a31dc5c08b76904b06bc0e5807710492e061a885dd02fa51f25bbc75324ca0e6c74c88f30bba1e2c0d7892502fa2b4c8cc855d0f8e1f3c66a477b850a02143bd8b4799a606bc14281fb010a2d1a3bdc0850ef6334a5a6cc9b06ae060c9308ac38ba607ec414882b22c620c410d922104291dee3bd808519962b0ca8581af1d3223cc4608589124a05f46ab4ac383f606bc74c88ef22c6086c478883115851dee042877b19a606bc0fd8b479d3223bc47891631062086c07c8ccb01522d164128b09830a33423bdc08519a602143bd81af03f63a6447788f122c620c410d8ccb18ee2b0e05480f9092625de0be8825a316536a3bdc1af06ae22941c78d168cbf13e4054919707f61d2422a86970d6d150626891930dae117c20888cd2662168445c442da33214fc2c69182850b02145c5415f9a624aa4689408b8b92061c39f91d6810b022c213815f010a10b4142868f07221504643865f0bb247542c98c7b0c1613449cd84f318f9197e381865e8a830e443c586dd0a823204052877b06a24d840be88248a830e441e0877b19010a16216808502be022c1c882850a822dec6414541990207ec2e688fd11e222f46438c410742500477180d301da31ec2678e4a850b0e4405281c30dba320c1c882850f9e0d443608c8120320f0c75a8427025620942a0821308663c6c81d86552669246e0ba884780a6069a216c08502be07ec0458585085a211c3818e0b032605f41b2956123e200e40528427042e3674314839b077a1e4480d87e10bb247542c981f5035615940dd821d1ba6210401691391432372c5094847885a022c0af808506ca366c705819302fa55848f88039014a109c10b8d9d104a0ef43c888470bb247542c98b7b19de53940fa8d0107da37d40dd8dd3236d211e683883f8d863162412c1fb11fa23bc47891631062087c91094da885b022c0af8085085a0e3436e80a506ca382c0be81fb0b0a367481b8cc3189a136c13a890f054a034c170815c885b02140af8365071a0a1481b8cc4850b1f3c80d4085810a0d541ac8b0302be02141ac8351071a0f1c587897912fa2bcc13a9019231a05ac3d18e270ff605d41a74085810a057c0458391050a2c0c1c8842d190d0a160af808b0b0a) (ReplayFast.packedGroup 6 0x430299ec1b9047a508a747c58f03363a3a99cc731061d4c6e0dc9448a6330174018812d010d4c3691b8912a5df0ee410487970bde549a973cda5277d10ee2a3855108754afe95f82c8a22b08243cb9114838b161c2a881c50875430e2c6954aa0db41b48338323218541b618c831b20d94b969638ed71b6d4b1e2c085fca563232c76984a2a54b16241ac87749b7305f46dc46a78d561a9c1c2529b8162037a94bc78b0bb21f443d55295877e54cc8825283837208f489e52718b96135c2fd5249a4e24922903c173034139760558e5c9ba30efc04247b7801e0da2251c4a50946153c98544a7822e374412185af0b6612c42b782308443088410f85510aa6169c2d484a7240e1eda866c45f098203fc2e980db03f6086c86688409fa306e411f82369f7b3f441968fbca4ff06148bc5277835e4eda92ec5cd0bf149560be81c725ed47261d091c8a36306ac2b791b09c7f049471f51c99da6458c8e44ba39196458c5d14e358996150e71a88ef0a85493e93f8da69c3714b41b44e19813238626f8c0a91c3532963e88df090ab329442a4dd184863742256c5c3095949162bb93f89a8b15dc6a24dcb8af2372a6fec5951bf920861028820a46316149bb51338ba244ca916c589263124360ba890ca453131c94b52218b0a4dc2231c4c708c51f2e9a187caa43b103c2a79339096d27861018ed322c61e0c4f0521787421b5c4da51ff89964734a6b51f5874234122a1c0ff099646d42fe859d0b32150c10f931b27f547a637f914490bf0e8442f51cd899638d28e4c21f044216a42a651b5899617ec71a88eea3271bf425b518b801210949735157a39a17f28a2c3b726f5432e47789b5a2c63b4c3d987b50b5226d281bc6d11aad40d62118e06a04f0a341565013a392072a72fc7910709391e77c81391f11034616280d09c7f11a496d427d86c209f271ac8cb22c603fc110821f0aa24b026e9c0ab1ba5384ea858b108acf159c0d785810eba390ca9d4d298cae09d436746db86ca34a2080c1010db61fba3b3c6790ecd383e26a8e4a9c071a1494a4df580a22dc26f6c3ed2561374e2ca93df03e536b628d93c89b3707741564d7b89c217f2697d4e711dd2abe6bd8aaf09c234ba6c3c68f0e1935ee26e84db156935c613490ca9ab3025c89f4d57823213a46a6c4690965352e0d788229a930d645874d478b02320c6c38d009a8b17242934d358a3e147418a4d3185e6316a696c4e1099633e2695c28b1c3934a6055913e9a3301dc0f944e788d2139a68bc5ed2461344e2018538993b03fc9a64c97a8c2465c0be9446987b1604347940309b623ccaad92449773047c9524baf8ada01d25d1c0ff17452e9604192e497474d2c2a884a489c711a4271937497070edca284b778996172c2fb88ef22c6232c14245418c761e6c8f5428588be03fc9a94085850a02142a04b478d1e36b2569c5cd2702536a4bad21d0a551f9e1b29560850b057c04285e90fce25d4142858515a634dc69a85d90b261b745bd860b0a2a34ec69c84b909e61d7469984110dae397c9864ad3850a25d40af808515a617642c986dd16f6182c71684b909e62d1c71a8d492a62351a5a3c15f15a6164c14286dd0bb2182c25c84f3010a25d45bb868f168e32846a48d43169b2d347054b7795a602145bd8cd4969b10440be88d6904b1cfc9504285810a0a142ec882492ef15940dd91e892eb02146668975010a057c4bb8ad3078a13cc1e284b90dba163c66c8cd5168f4e6c6674ad38fce2e0a4bbc7e7010a2dec6694975810a17741428825a29e332a3f3c085199a1f9c41285f3050a021494d8cd08f871f0c8834825810a33342f98285084e160404284cf0b9617dc47988c10fce20947168b8b0c2e1a143478cd5010a2b4c3c88e2d02be0294712858f0bba14642c0920b12ea1ce43ba8a0906a24d840fa819b0ad606ec8fa49758bba4dfa412c5810b9617cc14284cf0bee1f9c04288f3118223bc46591630f162e2c0fd882519aa1a3c4bb8616904b02140af85f3050a16042e584cf0bee2e2c05288f1106223bc46587cf208613d46678a09140a104422f93832afa25d23f3c0850be61f9c63b4285810a0a1466946e98dae4cf48ee4285850a02144128ccd0dd216043f380850b962d1c63b85f911e244e49258cd0968f172c0af87e70dd22d1c0428e2d014e16045d784d50bee23cc4608b79169a0d440f6817d17452d1e28293f5066655ba374c085199a0214716815f014e38942c087e70b961ba43f08b8b15a617e43c888f3118231dc8ff87391aaa1dd418c90268dd3057c2ee8f67014e389461e46e58f063832142c08519a6057c0528085199a16043f380850b961ba41428ccb168e17e447888310dca05f4a6d80d302ce12e45d146e58b96160437285f8968f1f9c0428baf09aa2ddc0be8b4717592e8e63b8dc319a12dde2c085cb09aa17dc372c15f010a4d8470983510dc92d367078bac8dcb23cc46088f1227231dc668873f2a521b943b94285810a172c2c08ccb169a05f414281fb0bf223bc4789163119620c4a6d80d302ce057427780f904361544667845f12e92d360af85dd0b1e172c2c0878b010a4d848cc83510e722e2c0fd85f911de23cc8b188cb118225dc3ba4b479b862de25a2c4d5242d1ba604286e919952cf62ae93588fcf021466987e702be47c40428cd126ba)))) (q (q (ReplayFast.packedGroup 6 0x1dfc46f8ac30bbe104c0178d131a0206043f7873d07e21a34910466399c633bc28984b10b5e117423e83eb07da14e468043e1aafa3a3c45e8831172e1734261954f1a1e1654ab785f711de23cc8b188c11a1a4cf46049281198a0ea41b3887d015607cc0d581bb036e4df49d380fd01f633e48948cef01b648d4aa791f9084e343c5cb8a25144e28a45118791158600bc1f08d010bba3d9a1f0ced30bce14540c088df11d60f8433186690ee21ebc29294ea90fb2e5c261887caafb1604686557587d605f49894e8f972e17344788e8f154a23fc67185fb2adf135c696912919dd3a3e12388f1172e17342fc85fb0afe12e467180a702c91b9689c8b970dca14a2261cb9703f608046048da9198910de1bf8437070901fe5cb8cd52a9e343c03f8cc509864a0460444c3972e130c5528a25145206e411e83af024e048408d8dbf257a34b401685b31d1e343468092c711e244e49258c8306ce0664704953d809207b221bc20b1aa901fe5cb8cd51b5230241d484c3154a03e42e68d0d0b0217e49bb88f111f606ac418881d06ce01fc342843719c61374ab784c3154a54f46d48c09075203e433f8791172e2894514837f070a05e4ab5814100ee542c0f98c830b1e062c680467f972e07ec33f556f972e17342c085f911e220c40fd887d82fa19fe91a95628c2f1b3462d4437972e03e49bb81ab144a28a42ca80ab03e60abc156805305ae01bc1588e5e80ff33546868b970b9a130c55285812a9e17e447988c11b52302407c9377035647e40e18a271446185c3b8877919060d6c43e91f11a0201fc671956f0db501fe2e685f911e622d40da81b30aa2137421d843700fe149447580d50cfd55be39c8b9726ee06d40d9858102fa0674ab7873d1a0155be6718b970b9a17e44789139106207ec5138a23246a19fc6778ae7232e14a4680537b82fa48d2261c0f9172e17342618115181216b41cd83672979130e9bd8ce30986046467c537b8bc2316a90dc1b904763b849bd921aa6bb4d742fd556b972e55a606d9563aa62316aab0c2851069554e1258d06aa9f3664aa98cd52ac22e5c1c88c832a9e54eaab0c78b172e1f341db953aaa9f1bec5128a2929f236ccaa7555f8722320aaadc38d172d556605281f2aaa71d8c3b28a251452553e8848c5aaa970fb48575549a7ea316a396c1af06b21cb2357c6af08e5550e08a8df2aa83138c1739128aa7b0aec62d553b871a3312a99c209198a2e5c1c6944919a91b964188201042a1b341d98cef1a1e11dc37253b383f64a349d99260a3b709048ed8cc504020ecc62d8d0f0f0622ec23b95318d9a33baa97d4db042a3024100824123b63312246c48d25e954a619c9186a2cf08243cb83b9070923e68b8917b22ce186447c4e2383f603fc711524988be49242504fa79f4e3e742198e90aa4f1d743da4e7b806e39eaa8fc3bb024e1f342e085c5096e15bc11c4de38fa2378aa89c3652a1b02ac89e5289a51217e2904c73f06ae48f2367c7530bba1f7481989371afe1eac0cf865509161e3c20492090d9d542e15782ad04f60a2c5615509825a072aa82c50f232e1442a7fc17d122553f606080f0a9f70e74663438984d2099c1c454f18a3a0c4aa77c1b90461539e02281eea9af3c2c0968ea2a9330e746625491aa9e171a4bbc26504ce0bb2254c1b712ed08be11784a887c7085491a80d507c5522e1038230a8d7005418a4fbd9f7a0cbca775063865a418aa25c31f20d907ae0f581db0ae5511e0dc823f1b41509e4658ed323ba153c3d754238eba1f021d6c3ad1329504e1d4949aa80b175caa046178b0217342fc88f31182185aa00c4d50bf54fe61cd86aca7eb08249fa5213a52e1f443298e31242644629fbc739252d4fd61da91249a9b13946a653bfa56223ba96bc58125ae36da9d6d3bf0f994db62ea89412981476611991d904714cd61ef93ac85930ea41645067871a313a801d36d0a7e466424a858d26693f3632793f69f770db41ba900291570ea4a20472f8e5e0cac196831b1f991cbe397831d065e419a397cfbb063e3f02198c1311e15096e397873306990106198825b0c8a09cc29283df1096214442987e3104e22ac0c880d7008129d63238331007e09ca433c03714ea021a408c0b90c3604144088866a7cb140c9e4c5910c114e6e124860ca407161c901537b82a24a0e10282308423084424042859196458c0fd8284894f13cc253521f83da52e41e25069a43e3f0c18e9068a43f0cac18d8fcea1f3107c22b433d867a43e2374c4bf0dd1362e1c78cc294f705cc10745e18bc2091c053852d227a07b40db8a7b01d203940d383db04ea0f4c15283a9121a362a53dc5e1048e029c0ae852d227a06dc0f683d30a5a0b84152827504ee069a3cec6d7256119fe56985470cfd178605385e104c609941b382a48bc3091c0538e250b2a487c2f0836725061e7253aca7b04e11e7601383d307b629d43ce521f848e029c712937b1c4e06ec1b3921ea70716049f25381a8aa059233fc1fb0cfe536a9bfc5cd29b620c447885faa6f70d9c9bd537d83f616042e6948aa6f7029c123815d1c4a07b40cd9454a6ef160496c45ad83f616b29bac243229d4dc6938935da932050a9acc2b326a7463c8be534d8eba321a1d9c3b313291f062c0868f0bea1f043b8534b8a3e14640d343d9875e0f629a1d0bd0ede) (q (ReplayFast.packedGroup 6 0x2c741ac857d172e06142e88515035615bc411882910561fe446f9139127a14a43bc83eb08521a142288ce28dcb4714a9d46418e7209142ec83f90fba157c3d585c5046101fe5528d0700fe34043208aa51a0e1aec2318cc5172e00e458e81850b9a160c2fb88f3238e335412c8da103561b7e4118d0c8c831aec6808463198a08245cb8039163a06146de83eb0b9a160c2fb88f3238e289451483ab260206ac0e580770106338c9ef8d0d0d2e1a646a3879b07061a9c18393b488c72e5c01c8b1d030a17342c185f711e2178c1c68cd50dca316a03fcd07154a1aec5cb8039163a17342c185f711e6471c45a873900fe33542318cc50bba124467791970c2f338c0418d0d0a234bdc0be81c903961dbc0e244918bba2e5c01c8b1d0b9a160c2fb88f110620e3c641820108ea48d40be800f28f9118e552873900722c7468385830d762e5c2e685f711e223cc8e3807f19aa0eac98085dd0356157c5cb8039163a46248cc83eb02fa072c9898083021f33bc8cb8ce2820317742e3407f80720efc12c8061aab637cc6624039972e01fcaaf8b9700fe54ec0308d0708c612e403f8a251452043c0808aa51a620aec1b2827505a6034c2488cef23e21ae468080390c0e471439c874b272e12140558ce28073043c03f8101154a34c423182bb04ea0b4c248879100c2341c2ec836500721f9c07890fd078e37ba080c07f020230240308d07049223aa087ce1f00c2341c2c98463144a28a428882490c2e30240dc94471dc2486c087922f03dd185e12488fe8a230184683846300fe553c6878b97144e288c552810118120e840fd91f11a02144407e80fb01fe33e427284eb19de338c06d857907da24440c481810fd6218c6808cef19c60fb41b58c5b274a0aec30b860729c6427230bcf091bea4012288cb9703f612e410f88451092233c40c89530286036c67784f709ca338c67c8d0d08224fec2d286ac8203018430e8d0680c3185c662954f1a1e118c25c807f172e17342fd88ef00c203e48e48c09022a17cc0938121023604042884617aab601fa080d54f1a1e118c25c807f172e17342fd88ef00c203e48e48c090372387c8db81990db5018603f954f1a1e185c5528101198a21f460483a100c10406aa78d0f00fe118c25c92e51a1901868f88d010aee185c552954f1a1e01fc5cb85cd08c612e42fd88f3118223c489c88bd11de458c2f983bf144e288c3c8887d181207ec8e4885f043a26d403085a50f021dfc2a981b3121e062468687e117461dc46a286610c8245b408089150dbd2e8e39c85250f56177c23d8cee921f15dc2e68c4515a614a401e80b10c8a04043f5880f020923fe03f88eb9ba2343243ec1b90476368230bc07f172e54ec30b8c090cff06e4334c3b52601185e095954f1a1e01fc5cb85cd08c612e42fd88f1106223bc8b185f3077e085c1d081fb239a087412a89b519f206ac36883650cfe05f40f8855b0b2a489425b446380fe0efcaa78d0f172e289451484631a0e173430b8aa50cd2302412a83a103f64a048da8cc519f2387c8f88d01220e23bc8b191c9136a087407c86d12ad606ac35d84b51b623c4c2ad819929cd1aeeab784dd19c519a60dc8617154a2e5c03f84631a0e553c68785cd1a1a23f496b88ef198a3b4c10486692a4e0e6c11c80f9024e4fd4ab58d2d1a624d72334cb9708c6341c2e6954f1a1e01fc68692d7198a082470f83bf0fc206e430b8aa5144a28a43348cf91a5a398c1da8239125e066435d86db19c51aee0dc8b970b9a553c687807f25ae331410483b5047203e447e88ef1196367ca5f8cef08ba368a334c6d1172e118c68385cd2a9e343c03f8d0d25ae331409383b528c5185e5cb807f08c6341c2e6954f1a1e185c604823b1a1a4b5c331d5431989185e30b954f1a1e118c6838b97250233146778c5b0cc609fc074918c8cc72e5c0fd807f08c6341caa78d0f23e2340488388f118b617341d08ee311de26d436891c901f222f49408cc51c3e16945128a291b6233e425e82bb04ea49f2231c59308c62a9412483e08b5714542d54463aac6118c5cb823f181207ec03f954f1a1e0e848f88d0d1a020e346628c5b0cd226d436886628cd315ecaa791f9172e036c2e98931106a235410a817d06ca09d41a787390a4e1dc4a9683eb0d0a374c67146638f2228945148e3d01f203fc15d8cf9096612d42e18423070e130e183910888c7164c1f0c5d90c1501fe66a955300e72e5c2e68cd500fe01cc68692d511de091c1b38ed32a9e335468783d307361ab43c18d93198901ce6868073198a2e5c2e6954f1a1e2414331407398b6130c5528b970b9a0f8467188ff11de36a460483a92afa1374334890f02fa118c2f98a2514520aec17782e90da22e8c67c91250d9a170c28984b100e6156c15883670d1b027c0f94669aad62a92331d33d1811118e5cb85cd154a0f8467188ff11de232c8b1954f1a1e289451481ab0ad606e40dd8c0908c64e6467c839b0746331433180d301b6316c67782bb08d20b4c177946d0d961aec37e8e170a81198e0dc8c092a9e343c0d58b970b9a2a941f08ce311fe23bc8b19399074633141cd84c3043603ec07e88cb08c633e40db81bb0ade157c47984dd2afa3a3c45e85f3121e05f43318469096e1b44686817d1da6343c2f38b97144a289c5148a2323f21ebc2d0877d0f02) (ReplayFast.packedGroup 6 0x22f440c9235028205f40c181c70dda320c1f592f506c244acaab8f4280ff00bc122943880fb067c861402f805e558a022c391172d00be0308039163a2e5c68385cd0b06473c47891390aaa34044188aa501b601f401794db03061d4c641402f80c200e458e8b971a0e17342c191cf11e244e42aa8d0100fa00bc3a991ed1a1900be017806100722c745cb8d070b9a160c8e788f122721554680817d0306124c641402f981211d401c8b1d154a338c289808300fe00bc0228008805f302403f802f00722c745cb8d07239e2a94671808308ea144c06d80610b9a160c47891390aaa34047898e7d04b2011c0258049077e124477f8f4d1e4633140c183ef04e60eac4258f49111e0e9203fcaa5172e036c23a851300722c7468391cf11f62074671808328ce01fc07c80610b9a160c47891390aaa34045128a2901e232bc7898259092233141d5930080ff2a9401c8b1d19c6020c00d8013015a002203ecaa5172e036c23a8d0700c200e458e807d19c6144c0418f571dce0114056801b01e101f60308039163a2e5c2e68583239e23c489c85551a022a942c685dd233255d48c44061972e00e458e8aa50e72018460481af03f601f4087808319c601fc68385cd239e23bc47891631062086c0968079042a34040be8aca80ff2a9401c8b1d021e020c671807700fa01846048739024633bc94c807f222d048e5cb81fb00722c7406d811d1a0206142be891100f20fac41a950f050a33e208ecb9701b6174c0fd8039163a06bc6bf891307d605f49899235108220ec1ae821b118a33e407c847d08ba4472087c07d172e018460481fb00722c740d78739154a043c680811d19de174c06d81231afe244c1f5817d262648d442088b3105620ec1ae821b0396231467c80f90b0e11f43208ce308ba446a091cb97023a33bc2e9807d00c230240fd8039163a06bc6838251239e43fc477835122c64a341cd83c107a6335208ecaa500c2302403e810f1a0200e458e81af0e722e5c8cb8ce30b0e04740e5817d1226185c68388b5253904765528061181201f40878d010e72465c5cb81fb00722c740d78829238e458c47993a70436473c67c80f91a0e452c2728913084a4bfc004410f972e07ec01c8b1d035e17440c2857d039620a441591c722c620c489c88f3274e01e491a8529239e33e40698cef07d6341c23485d709ca125a03ecb9700c230240fd8039163a06bc39c8aa500fa043c68081850afa072c414882b22c620c410d813100f1043e552873900c212e401c810f1a0e162c2ea860b0c1201fe3ee824e80fb2e5c0fd8039163a06bc041813b026a338c10d8841106201e4680810f232e341c677937b122501e62e88185042901865528039163a018403f8d010286047403b807d010601e409d8ce3097207f468385d9024507f601c8b1d0afa2e5c0c28a271446135c7ed85d1106244e410a852903fa07fc32288ac82472e5c5128a290b223434334860b0e7e3354115822519060e34662879107061a9c18393b508aa116432a893e823b050c25c8061154a047466a81231a0e176412287dd0c1d048e0938d2c823b2e5ca9d83bf02862e5c01c8b1d00fe34040c28061154a118c683825909ae34b4677811d024611a46d1851f1b9e35dc02391b688c71e4410484b900722c742be8b97030a17442f88739144a28a42ec8d0d0e7e0d6464181c9238a20ac3fc87d1227224f48fc85290ef20fac342842f19c6164430584510456158420e841f070a0e0c2e380cf060e1adc359414380c201fc68084631a0e11942528cd501f200e458e8b97030a2a94aad8cc51a1a0d640e4882f1032050c0a280db2a6234c2252c739048a176433487dd0abe1eac2e283af046511962318d07154a00e458e808319c616443728aa500722c740418ce300f201dc2318d0700fe34042be8b97030a174403080f9144e288c232838d198a14f44098815102e232c89c91c70a5212941f586450aa206b4a878ae719f24b0410a446580722c740418ce300f201f403b857d172e06142e88a27144620d441c88cb238e236425285290aa206b4232453d80c203e429e446587d61914a878cf90942117c23288ac8a7b2a945cb956902872a940a193f51a61129601c8b1d172e061436f446380fe340423188ea80ff018407c807f024e1292087c4dd09ae043a252c039163a341c2c18739172e2a945138a2319f234b4a8291cf11de23cc47d88cb116a471c40e853d02fa23fc67791970bb6338c04194bf082249cc0a081cb0a221194252863f0cc21a4406c81ad03624f1247fc039163a2e5c8e788fb103a23c445e88ef1196036c22f84292a22367c0a083eb081e338c03b858d08a514f601c8b1d172e34b48e788f3238e22d447888bd11de232c67c85830e72185c67784291b3e0fac671858d0a79185e39c8039163a465c2ed861680ff018439c858b0baa244c03f86e58cd2335203fc5190be22e5c5128a29071a0e446628c8318b608243c886cd0d72171c0658473024648da030c07f00c21b94475d54919891b965cb86e510fb0e3466a46e58b1619a612283f88c8300e458e840f083a338c2c3914086bb20ec4628839116a00e458e8b97085233bc8cb8ce30b0e020c263835c8853174c06d951480c3343403f864119aa2e5c39c86e51a0201845cb87d10c0e181468791f90bce0e3466286690072))) (q (ReplayFast.packedGroup 6 0x4ae4a8540eba31214fc2ad855f033e065c9b28ac2806f00e458e8b97128600e458e8b97006e23cc74c40378a2a00e458e8583172e17342f1802f11b214a41f5803719f2040c0e5807701d6338c20e84ef08a6157c68688231d32335447888312a5e034c8ed81611812043e07c92d881d72e5c2e68039163a160c29483eb005e28945148dcb086233bc8e785df09d211a447893ff092e20c406980eb01ce0854a6d802d0402302428f8da31989040e2f68b970b9a00e458e85830a520fac0178a25145206bc60481170206338c6e58cef0bbe13a423484b309624ffc24b867b0ac203ac07386c72516477c2e34103805e00e458e81af1812045c2a981ab172e13bc88f95330da208e4118839b048233540308d0f016f0ee4a9d40619a5e3a6201bc039163a00bc05b8cd508ca0184687849111b249145cb85cd00722c742c185290c8a14542f1802f0256289c51191fd039600dc686873b0ed64b5445c88ef082e106476980870ffa1b6431040b780c2343c2488039163a1b7c01c8b1d172e3a64478883111de3b4c2e6858311b214a405b8037007a4a2403c85a90782153205bc039163a23649228b970b9a160c29483eb19c6129432280b72ac501862488ce3172e173401c8b1d0b06236429483eb005e040c3e98cd51a1a352c1c6882306b24ad46048cc5035607243428209077227c403b806108a9040e2488ce311b2491439c8b970b9a00e458e85830a520fac02284a50c8a145c67784bd07e602dc9a28d99021e335205bc4bd11e220c447788cb00722c745cb8551035a06c49a884a1016e040a28bc78b1065129601c8b1d172e00bc2d3845d08be33bc2ef84f9092e034c8968078892323646e5956288cb06ac0d78463a892302205bc0b1016e01e2081c515172e17342f1802f025600e458e8a2714461fac407846308ca1fbc394810288cb17342f186a1020722540fd810288c7160c2f18667020606bc45c443980ba06c40e543a5835e07ec1d081f682870454949945f1282057203fc24107a501860a98238808b00e458e8e99172d00be01c8b1d172e011449d88f71d32341c499913912623b4c01784b900c234342c4807f19aa04746808937078a1f441278d0f1b6e23aa08ec5d10aa901fe2ec802f09720472022c02f097201845cb8039163a34342c481431a0e01fc68085d1030a155446e87f9008a33542ec811c80ff050c6838d0d005e12e4030893700722c743ee87d100fe33520a1c039163a34342c4802f097201845cb8aa5144a28a42e686bb09ba135c6968e9919c633bc234841d11e244e42aa8d010b1a176c1fd946108a6125c0be8099017e475c91b8c8280ff47e4952404586b24c5c411402f80fe335401c8b1d1a1a01140178061172e0e346628c5b0fa2343c98493f5181101166868aa5172e00e458e83a50106338c0228c83028605f40c284931a01050e0228c8300722c742c48aa5172e050c67780db00fe3354030838d198a36d4680913307df169c541404580fe011466a43a580fe33545cb955f00fe335401c8b1d06b216245cb814319de174c0178061074a07244159139071a15546628db51a010e9601c8b1d172e05f40c290331a01050e03f8cd5005e01845cb8039163a2a9488b8ce30b0e020c0a18d010b16370467c84111a1a0d641c88c83074a480c0e4817d0dda0fac21c915112724c5a1d2c039163a338c2088aa50106161c017882f22a210e41f5835d8ea635fa0a1caa500722c74017911719c6020c2c3807f19aa01845cb85d1030a155446e87f90392043e1ac8d0c80ff00bc5cb8039163a2a9403f8cc50402043c1d2814319f21f7488b8ce301060d741228c09035e4e9c91493271c461db4686435d8fba09cea4094e88287175c272811d8fba01845528039163a2e5c49b860f1a0209147618c08821f2e5c03f8cc5040200bc0308039163a2a9467780db03fa3404087858b023a20d441d91631032050433480f9181207fc946933719f20e6c68787d70dfe048ea1e87ca823b2e5c1009235071e05f4091410f972e00e458e8aa500c201fc662820119de07f4680802f028600bc5528039163a020c67185910cd23024087811c83fb06142be913280ff07f4017807f18120e941398b97154a00e458e80611d8634042ea858b0a3217ac5128a2900ee020c671911728c213dc8cb83fb0fae05f422a84531a1a47e4a08864d0d2e108484f879b033e065c92f4273972e2a9401c8b1d00c23b0c680802f04e6210c42288b5238e20641ae43a580722c742c48d0c86bb00e458e81af172e072c0be82130dda51840a083eb19c603e407f843925f233e2139c02f172e2a9401c8b1d00c23b0c68085d50b1607ec0d793a7043633e407c84e52252462c8a541fd972e2a9401c8b1d00c201fc6048ec31a0207ec0d7802f19de036c0fe8ce30b0e020c89885d50b1605f49b695071a8107f603f8c09154a33bc5cb8039163a01847618d01005e17542c581fd03fe33e427587dd0c1107fe06d828510264ea20fec07f1812043c0fe811d80722c74552807719de2e5c0308ec31a0200bc08e80db03f648d441a828519f213ac136950f083a145c07885351dfd07f601c8b1d154a01fc6048b9700c23b0c680802f028705f40c18123a066320a087caa5172e33bc06d85d300722c740308ec31a0207ec0d7802f01f2086c42088451062) (q (ReplayFast.packedGroup 6 0x47e01c82170fba205c139403989f62f7401c83bf0fba092c12681a90d9e162c5428af316de31040d781fb030631742c4835724c220a4415916310624e9c91a8c551b82314a01ccbdd09f61b94095824f0b26313c2ec8b6f03f6047c01c924d0fb2240c628860918a6134c2788c55082203fc976924911a60f0c9c6411f96de164c0958c4f0bb231741c88c4123e20d9462b811f0c1212e4387925901e6314c5138c5509d64e1c628470f98ba0bcc3818dc1222e31546288a830d1e317c0c790bc823f2dbc1c88c4105e607ec3e8860718be243c541838d18aa313470f8833023e13a4a93891d12a21c3c41b868f043e2f04628411f93b227743688d4d09c603e46288e3d09be204c08f4833825649640798c5309b23cda372c6e509f62a141248af28dcb2f746278b6f18ba27644ee83590b120e3462686e518ae208c62f890f261236e43e54823876e378a372c3592456208c39c9297121d13ee27d86e517b920563e8818f20911b9662e8b7b122a176404287dd04962054a4093bd005e2bcc62a8c5718a61c645b744fb89f62a142ec85930c1612e4942824b189e1b7448a842717ba00e462f8d3118ba1a3c5128e5b18aa0d441aa84e5188203cc629925923e2315c419939089f713ec3ee948115e61b94573c36107b513ee48a8c4f15ce1f6427d80f324b23c6a573cbdd150a2bcc017866318b924e670d9295205d243e1d08c5e831f1e2c0c748eb8822131436b947926051666041868f09be47bc49c893b22a210342cc46cf849e1b3c47546e583861b944874acb8eba0d649089526954b1ce42e88185247905160dc823b237d047e6a68e3f258603e408f8145005a01dc0cc935e9507133451241ff898207fa513c0ff05e643342a89248944b0e841104a23917e12024a1c6d709464c0a2a4c1b9022a08c2251cde50a92252a110c6d7094603fc110491598a2250c94c89150bb2453c0798c5316de2a1462780db05e63c2a4a1d24d01d524fe1d08822927b1cf439d92ea922b50dc628490f834a3eda407c1af21991b9640786e48b4748a445c85a3274d23fe0fd9561246923ae9e3824e91b3161c8f048cf81fe131c20881af265a480a419c83325d207b245bc0db1dd922ce17e9406915b161c0419326911f0d64411488d802e073ca60432986523d5a19ec73106792216023932090fb091c90c4845a30a47f2419c055080d208e0fd857d24fd1b963728b6c83cb07940eb85729033009c015820f1b5914fe3a985dd092614fc21693a128d60d32407c183101d205e1228bdc902b0934a21480f830a311a3ebd17504e11f2e0fd917889ff17743c584fe8dcb061c0c18b728dbf14b41e594808db3097c05c805d0fc51b1e2c791888d77223405d469180964e82333d04d20921dbc8174663835e16241ac868f09be020c45b92028c830924042461781060d6426f868f0792226c45a91c70b3310ec9014561925e24622aac7e7005915360dc87e706ca544c0fa81f10a1a02540c9939e8a7b0d4c4524517833a244a274c3a113691296772843321c9128e4248953108a233c07f86d709450fde32483f7274609c224fc3590d01124602b888488cb096412a81b92601118e052815c87f34efc9e043b18b021d742d285990fd1057e985849e820706142944037972e00e458e803702fa06140c18d01190614642ee87532066124c29f8d0d2332341c67183eb0ab2173447e88f1117a00bc0818cc50f2208242e3848908ba55b46774103972e02dc43e40eb805e00dc0be8b9700722c740c28d010306320c81980b719aa17743a991990abe54ec4f883b0805f00dc0be8b9700722c740c28d011a1a060c6419033016e00bc604825302bd02de01c8b1d172e00dc0be81851a02060c64190331a0e173468687530bba14fc0178a25145202dc3e98e991a1e23bc8b1800f22220d2c20180eb181206bc0fd89052732086c662839b01f21e44182900309162b0c048816081d700e458e8b97006e05f40c28d010306320c2ee87532332157ca24802e816f00e458e8b97006e060c641817d030a34048198d070b9a17743a991990abe34340178db5240233143c58d0f120a118a01bc02f172e00dc68385d9016e33543ee824d27ca0fe4a40860f277a338c2ba8d01097213cc67785d119f2372c1f6845f0822235446d88cb22a223142509579225603e45c040b7806e341c0178b9701d6343c0818c09048602dc7344103806e341c0758d0f144a28a4081839b24265262081cb9703f600e458e80371a0e176401780eb1a1e1f449f28ce30b0e551468640eb972e00e458e80eb181206bc0fd83a1043a210c8e386de81d72e5c01b8d07005e090c1c68662806f2e5c0758cd5006e557a022c3a124c900de01b8d01008a03ac2f98103198a0ec63f08db4808b040c66280eb19aa00e458e85f3008a23cc8e38d0d1046352c0d58c0904120ee48ec410381d6556c66a40eb80722c745cb912d02062e5c0758cc5075e0ec460492811a1d040e01780eb198a00dc68085dd144a28a44ca8d0f02060e8c60482412892157c0a1410381d633144ca8d0f0f0600e458e8b971d323434a4b88ee81d700bc0758c090482550a075c039163a2e5c01b8d011d3223cc8e385dd145228943c88583005e06bca6d80d324ca4b64492839b01f20d440e5807702c2343484f875301d6122c888819f032e) (ReplayFast.packedGroup 6 0x475452a498b80e628224b7cd7912de093a4aac427098a1a3ca7690ec805f006401580270042023451880730be600bc2c08a1517021f8451484c90bfa23c445e85cd12aa277413a86cd231a284c069853692ab18dc01583112aaa2772017cb6d042e00bc4aa8a311702285451c8581099217f447888bd133e17344ee83b710ae18cc015944105761b346ee8a131a52117c93e495580e62db45188581142a28a426485fd11de485c504407396da085c5188a15077e26944aa85f30b02262c4ef8d0d04a217f44779163119601ca4efc0190056009c010808d048e160492e88f3238e23bc8b1897d0ace27bc1cd949e931728c45b68955134a2e041d689b31316091c4c781af07524edc1ea836113f1262e51889550b022db45c083ad1366497447788cb22c628542f983bf042e277c1284955934a18cc3168b81075a1c043c88b6d1316255453585d9049609344d987ab198a263c4b587391d86298a4c5ca650bb2092c12687ab198a262c4d789690e723b0c530495596da085c50a80190056009c01086d71442092c1268cc50252068c7d58fdf01fe25544ab8185154126963ee8a210c6618b45c083ad0e020efc5b68a31142a16044d2897d048e34342fe88ef22c6232c4efca3900e734340398c9d12c126962c083cf075a0efc0e181af19c6320c4d2925d11de232c7698a39141a23ac51449a5a9da17944ef89af1366269436b875d0822233473288b899c7267c0d781c326ee03e417782bb0351253637683431afd2336466894d11d531161b383d2981306148f14b6d9a9a2db45c0c0ad1401240e2ee890296db08241da912513b92bf61b193c2959717ac1f4851b0bb2507a110c4cd04412a960fd821e944b12f42e585450a9e17dc9ab91dc93df160c0c193b2938b15fc9b588cb1701150e1d0854288cb11946f949a982fa34620afc6d702bd264e93281af07824f824c6c55f0a7126261c889ee930f020c6a040ad815a28c205bc24d290102b649c8a15181202b42c085cd016e13242fb88ef1da6148c6cc8a3892df16541f283e70156114a4a1c5ef1b41148e3c19314816f367c05b8c08815b2884604824b1b3e02b44d78c0906d6262c4c98a6d15fa273c12280ea815b285460480ad1b3e092c29186330c5a250c380896f14c61f743ae86d71cc2412c12289ca92df30241258cc4928730241b589928a4733144c440ad9b5a367c6048a15015a080400c8521005636b40d18d9f18120dac50a86330c5a1f744c987010a46250c2c891170cd2261c6a389c4928753b44a18185131e263467149439fba3f7c34786d714ad148e1b589930032148401581a30a46117c25f894312de2a944c749938bb217ac6dd8c4492df17642f5836b0b2235e433488191b461df43c58acb131d02b600c85210056068c29185eb06d625bc2ec87dd015a26a46de85911af219a44ab8b6d132620643be8a249b7b0f94a7689a513be49d2056c96f0032008488b94ed134a277c26290f109fa02b44ab452387ca173c2e889a90fba445ca7689df1fba148c8754dad849630224a1c5e50f06250a6d1cc4513a536861d98c449b3f1b0c4ee4c838b1a14e62ee83e5003200ac64185389aef3b5418e8e9a9a9b00640158027004238121ecc7db07b1351e4d48afd14b534be3f082c69a1f0bcc1e44d0d899613244b44cef847606e46774d0794d603bc6794d018d9a2772641cc83231133e607f8fa099df0eec9944ce38dae43ca66ad0f521de181c8234cc587ca006401586ed1afe320e3a981a0815b02b40418eea98d306147ee4c5ba08a3db436b8c4781fe25aa622c78b10313026504838d12710d1637683451afd2f062f9825281df0f9400c83e9004e175c27b84970d9a03ba5d1c57723352e5e7dd901c970323bc9704b7ba0da418c193906c87b308f41ec4b73a6c64e625b6c2030402264a45bc0ff116d2c761d78dbe9597117c10185e50b9e38345128841266e25aa552c9b314c629b438c8a56944b06bc72c4939803200ac013802101192456634904892071e44481490f8b1e14e2481c5f1041236b2469c1fb268e4e62456c5dd231121960d788ac85730e9c43282b8918f1764304481589322052419d13d0b2a4a4240bc8c70901205635186e28e1f0cfc87b82d28dcb04bc73846cf88220fb422f957924f6128230bc8c508f9161e100858707da036c0c2891089f7067491343f98f061ab476b92d4858f1b5c82542c58dae509a139c4c90dae0fe208fc2432a85028e3478bb6807300e408f80a318b9052633293588147313c0a48243150a09cc628924d1a62028c62f87d1222e49640798f3a814705242c8823f15e60d645b789d913ba1d741c68c4d076a1e441048391188213ec1c283830c0e0b1c1628307060a4ed430b93010ade32bc05184588c2f24bc16b80a304f60aa2139cc4f029208fc579835904862a145b78427010609cc3ec928718be1d741c68c4d09f631041b481831db622147e944fb9b6a47145528c5684e7316c69882730c2e1d643ae839b1c62317a0a4cc5d122a109c0a48a8523ee129c62d8c550d1e131440a8c5f0dae550c626839f1c5e2b2c62991d515e5052662e89150bb205243ec87d118b6317c3ae827315e646ec626838d16dd09ce1ac85988293317448a860d29022bcc49c835901060c5c8178eb5053a0a5c1518ff51ffa4124a4e86650291)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17342c186c3018636d42fc8bdd24ca23bc479839b22c6471c1ea89ef0f6d030e36186b5077e030c07b82c9019206a40b140f78fb6376a061c7db0d6a1af436086c304ce265c1a080c3059650fc9e180f70296378c70d8de58f220c1c3a5825b0e6d378e31d80bd05e219dc3924ddb877e06a41eb4a4b802603345d18a53260d173e2e78a4a9ba70e3c5fb4dbf8bba1e343a487aa97030f9c6df802093ab09a45c089d4817b1bc401080bc9b9f1c940a982f09ae3005c01481a31ae121160fd81af108a01e22b4c0250ad1213e08e884f28351bae27a86ea81eb008c00a80f4820314640804dbf89ea12c26dec92f2285014e131933d024e0084029892e9b77163c6d04dad89a20fb423f4da383f216a49fc8dbe9b43177495788b32311367e00994829afb011c0d04d59801e0aba6a6c13f0266391a6a3cba3240e50526a0c6fb0eca4512039c07323e534be0db8e089a571b44a3f405380a654f268cc37f259a0e12689cd13065a0c9c7f44d13a05a0c8c7f94b97972e3eec1b790009a1b091c04d81ec9a0f06ec6ac4d018f222b0a5d4c3070e6d2596abd8964970b2e141c8838b17512e165c2838d192133e60d289df0691158e2b192e699c71774a7b468d86ca1a3264ecd7f234e244a4d7c3b9135d31a66348137027e3a0a634cea3026a3d9262dd0111d5a04e47894c47878a0f4449b416d806205b25a9c64f1c721a723f8c5d91bb51e563aa91988eef1fc43bb85770afa2d4a3c9c7930f2a4574a2b4c0989b6495461e4bcd84ca099c1754bc180224c7a5d2c18b03062cea5d1c01325f92e1e0c38bac8c9b193c3269188970708fc3064b81839e41a25bdc1ab11492dce9f2824e96db147ca784acb814a0aba55fc24926c129b619383251125299622492e88d5714b4704451b84ce147428d86ab24c5298ea8e94dc94c326140164a5b8cd64d4c22748478a32147c4234a5780962dc2349c6430cca1a4a52ac05d0266021a529c55726e5292e2bc9214945332ac65384d315252856a258b7a94273ef41928323064e3f024f8c42727410ade35182b693cb1a8c05982b78176463c15b49df82ea068a4d7c209275501063cb8b82807f00fc02049a5877244524b2c4d112c9268e2c08bcc931f15dc6044943875a250a4c5c2171781261604a8d2a87ef010c1fb4463848e118a081c57d0205260e2c5936c8dbf172c5d143cd879a1b7a4bac0771cf512360a6848c823b15f408e496f9afa0082256c5bb09591ace06786b292d716145d249698bba0ffa4b3c5af226d25962bd8dec92af133464e49558af625d249cc57b27d924ae25f8e2e91cf172c47348b98b9e4f5a45bc57f280521e62c1926090ef1754a8347b98b9a2dca3bac4d726e118ce5868185170d16b60288333092a50bc9d045438bb6344a1f2c4bd157d0f762e685ac86fb27c42b891a2858f1bfca8f412387761bfc09381232a3e1ee49d642618dfe06e41dd81272a3e08e410cc56d2595069e0d3802d037624aa06cc5d101b2062410a40ef84ea0d9415240eb86ca5562056c3a9297900be2ec860f118e164c127402193ba1b0c01780eb170202b41d680ef16da085c0178a31010a00840138129142a258407f84cd1ed6340428740ad81de00bc5b682171462285431980270c5a008438080ad077e1f84042812904323dcc1638c468433299453689691a1a150a056c0ad005e03aa056c6330c5a1c04077802f142a02b46978a52815b2e043c880ad0b66086495989e48433285401786330c5a1c043d382c6815b28545188b6d170200bc07786330c5a1c0449c8791015a0fa428d8a390dae38042e38a210eba1b5c6ff85e50b02132492e88ef11e63b4c4da92b1262a0e6c07c82190efe1e0445c841707ba17341e982ef06a20df49f39383204618fc130831f120e21e417f40ef805e2854319862d07ca1c040778a290eea268c4d987dd058d1dd65b682171462285401380210eea092c52986d7010a04a44b280ff1edd1dd600c802b198a068c3ba8a531306292c36b81851f651dd63ee82c7147103be5b68a31142a03bc1df89af13660214541895681df03ac5b683bf0c6618b438085f3042e28c450a8019004e008404281290eea03bc078887712d622dc6834877950625823bac3bf010a53b462d868f14ae2a0c4b343e5805e3fac5c040738aba47ea017cb6d14622854039802f13160f943ba8a211452267c43b8961099a289c01c86cd142521de4cf8a29003200ac6bc864129da2834662897d03461a3c6348a188eeb1f4451043e5945218cc3168701131600bc0398b8116da28c450a87750dae29ac4d989550972181c1f291171af2296c513896a87cb2db410b8a31142a0f94013802129da295c34790eb10ee04a44b580ff1f5121de32084fd198a21da4aaca1514622db45c08073005e262c319862d0e021dd436b8a6b1366085c00c802b12de53b452b84c50d1e25543208cc5131e068c53181851fad25565b68217142a009c010812919f225aa3bac2170eea29ac4d989850c0e25544b78a56930b085c4c291171af225bc52d896b0972289a4c2d4ed28ba295a3bac75d0742485c5419435126224744a88837134a28843c882170bb22b2c0fc821d251a1eac2a387390eea1dc41e3868f0e2212e4463896f0b2626124d2c75d042e1f843038acb12aa07e410e928d0aa21ba44b7898512ce) (ReplayFast.packedGroup 6 0x16046d192a302fa167c6308c8d06c607b403b814129d209d407c88211c11014e00c837910fa092c3d48a5d14be0e3c656823d00a521f61d9823d071e32c41b189d48fd34c6c00c437986f2006412587e91a3e30dc9408d688fd3330400c824b06f2128c67585d316fe30d426a824b186a1eb443e824b186a1e0c2c0875d14961fa25bfc37900324a0458ec24b19fd288e05292de932f029ca6c43cb81b6174c22f8285144500661e580190fba030a308c4eb0c210f2e1e580190fba0914a7443cb99822c644cb83799b32341200ccb93163200641e5837891574654287437980320ea41bc825128890de667f801906f2072450c852d18ae22ac15d83050d3d1f560be89248d3f09d40b595708d2b11748ca446d8b5e17043d54019998200642368b9280332e4c34a8cff00321a7c355c7db075e526a00cc695094633ac3ea801907662a8412880db1e361b0c079469597262c6467f877709461a54681803719d61a7c1008b1d15424a8c0be8c57075e3a644778ed31a0a1e0c98a8cf504ea049c88786aa963b0ebc27a4695876626541cd869495eb0ebc9194ac98d9a00e2529c39b0b7122ce2e085c325651b8637088cc80a70d8c0dc8b1d075e22cc102819900a63822525c3a3180927be1b1838f195927561d783d2932f30140d792a91a050cfe2c0833e91f327844778d7b0a8e151491f48b3a57a24bc11b48a38b9a2bd243ecd6f250230e23d4c23d03721e0c2e68d0307f223f401b839b11de08dc7698127262a33d23bdc5cd0fb6340c1fc839b07ad1bae09c900a8d6b01dc5bf469f980a4a046824695a4ca301232dc38d19a115561c78cb088db0e3c63f43218d863182073c1b906421552068c0e708da083408680d08c37387c3c8838915860e1416b861386ca09ec04f82a48b434fd4627459f864a0cbc9dc452f875214b4a5e450987222fca27ac2410b7112be67584a38d9a315a24dc39118fd0f2e24d83bf0795126e1d5944487974fd40d44379980a06bc63f93b71a050cfe6bd8edd1a1d0b2e2d0859f26610a1e12694748503148c22f84a284f3164c11f81b903dd095e12b9018845b175c68b41c984ce09a413c41a3974a2e1c56440f58b064a22027cfb9065e417a024c01906ce21f2015c24706ce4d8200cc6c30031009e18c83251f9d00663ed82870032009c027919f06c20f6c0ac81550e4a4fc41b0849b2935009e3ed8287005614b46df8361001e006436091af20d203d41884019850e1f6c00c8027039236fc0159465001e40943d087db0032009c14381c91b7e00aca32800f1c92409429785390e9e0d845d189d50bba146436086b50dd6228c2398d470b8e004400a809d055205a40e08241045a0f5a015c28107b5009e01380190fb60a1c36081c91b7e012401581a305030f5415382af05c614220d1c3cb0f6e41a4188830f02f2397a015c7db00320a1c36081c9009227546df85dd0d6a1af41ed83d70f6e41a49978311061e0dec011801500561e4498386eb08e6294a024cdbf1b6a14fa00cc1a30cb60b2c14080490032098c14387db0d6a0cfc1ed81670a5a0a4438d8dbf1b4218ec2ad855d0d050cfe3ed82870d82068c32d82cb0502004c02486b506f21ea43d080150676009c120833f04f2083a1bcc5b508e613d439284ad02c10cfe1df8a53116606a2165c1a30fb60efc1b087530595068e3ed82870d82068c02b93a1255e1414054942506c21dec0b041a38fb61af41318287077e12bca6a833f07b60de40d181a91b7e02f22b4c791070d0de63ed84af29aa0cfc1ed949b0d7a098c1df8379051a4a2c90081a8895f1f6c99581c886f30f9c1f4802109ea4b4219bc3e917010bee219816c850f1f6c14382fb0482098c1df8039035236fc14f83d507360cdc34a88a285f70a7c1ed4287850e009c1bc87210fb6192c296836105320a8c6df81670796275414dc0bd05d50a1e013837900721f6c1df870302560f6c1ea824103520e6c19b8dbf095e053c14d8613050e41548308f7f0ad24142143c3bf05f642447c6908506460a1a17dc70305f621b4434917522f6265c34f861b11f21c5c846469f8d3e3cba4cbcefd0d3f0c8ca684613a12e42a47cb90890ad30bec47c886886f31f6c1df837907b6265c0aa81a91b7e12be34a82a504ca228a1bcc7210e2e1ad436080b70fb6192c29686951b7e15a431d40b787ce0fa42578020804f02dc36183bf004e06a205bd21906c202dc90c4341860a46e205bce1b004f1f6c36180b7004e3162164d493180d068e0d1872483934f1ca7440f787da4372061c52d2785009e3618af30c261b0c35a86bd04ce1f6c061869f2946009c06480f70392058c1e58de31b7e14b20e4c0f706a217342c184b90bee23cc8e382c900ee07240c1800e85931c6c28280f70d86030ca5180c90d3e1ad435e86c10fb605741e592bf0796528c013917304ce14b4a4d828d0bba4a2c52540f78fb60f541ed82d501ee1c840d1c15b055903de06186c30fb60f5416e83db2946009c1df872504ce1a544518dbf0351030e36086bd0d6a030c282871b0e4213d401086b301ee160c2e684b90bee23c489c88ef0fb6507436183410a5a458c1ea839b05920de4a0d80130046068c1a58739023a30121a0c3bf1c360b2e0d483da81ef1e4436182670fb617746df8db50c76292c164943f051a373a061c7db283a)) (q (ReplayFast.packedGroup 6 0x3465f981bd037e157c2ee80d128de35544d740d18bba082409185190ea6034497742c3a8be250417e82c29b9f14644898d7f03364e84116d389056208b26d4cd7f0a0613f49d04da38afe17e26d0c3e70961150e0cd85429adb0dfca10838497030e3c5fa4a45942e4512518c1af0a79236610483b507124d9a454c195033624ba2fdc4bd0bf64fa2068d19d01a248da2a4c23b0a9117ee9ab85fa909f12c4010482199921ca61c78c868d9f099413382e8874b157c118435f9042182a159c57909761b3a12bc391190a297c3948a3104ae35b401c83a103f60e9442786c3006e0aec1b581c3062e0d9430a86cd01a633c426c91651caa03ec1af82b310f5213e518825700721b0c17980368e531ca458c8b8114620e942c981b90bd638ac11f8257025600e42ec92850c160e3452286cd0a991ca651883a50c3a302a1d2c317109e2c7c6b683a103f6095c2e881851d8606bca0d88d31082210c4189139238e036408188d90c8a0fd445491a50e821ca43b083a4909f297c518803927ea302a12bcb77154e28c401c838d109e164c1248da1148a4a1412b4da1946225bc516c2bb1c3e0d94658484f871a28c401c8da1198e0aec6b683a1146225bc58f8a2d127e213c1a887390d3e0c143fd4da19462331c08f8c0a9af70084a2a4d7986ca02949aa4a3194622dda5bdcc85220a2c7c5bd8bf29a3f0fb468f4d758b6617146ba4abf97ca01145804a31871a331c55f8365157e387c62e93f505761b0c5c083bf0fc228c412a901a946328c46584d6f8742302a55fcc5d27ea2afa636cc6d069135b65c08d109ad3066413f83469a8f0e846034d23824e443a690c0bd07d24f4c0104d1f81b6440a624d3f5189134761c68c929a2f06ac9f04d05871a3322656c38d19592d2e3668b4a99ff0e345994c6f98de2c8267ac2d50549337e17782f1057a2432646c199191933460dd808f03e932c60528c050d3d32b61c88c92991b09fc1a74c7f871a3132637cd0b13263032159d17b05663ffc8488607211d31b692b834698d713949614c6181a630ee13a918c987308241da9122986f049c33f4c35a7aa15ca319c18b0c653016132826305492fce10483b523b12e061c88b8119092f865b99296974b285c525462d8af2559a12bc36504ae09d4313862d1af21a7456540eb86ca533c07594f923f503ae2ae857101d52e1e3a58db297030e3462e8cc716ff0edc6a0955516fa0c1c5189108934b26942ae868d83321a325bbc39119092dce3a894f914952cc61c88cb2965f0e445fb4b1d87222c2a58cc38d182d2bf61c68b30957f2c7c6848993181521862e891fd10c2040a52fc38d198d29763c587cc949747ec35c920e94330e3469243cb89820f2a50bc6ff004245724f7c38d07222a324e5c38d152d27261c68c8e915f0e34597487d8992300a410c5b3046120761c68bfa8fd30e3458747778d8631ba251c4a30986167e361803885370a3414d44a38eee167c251477780321ddc6688c0523ea2c649328cfe8eef130c92d84a28987051401b425784ea0d941248abf014a05ac3f38193095d05166818257028a128c1ec84c30c3a3012261c0190c822a8417984c327d634148fa8a8319ea1ddc72d953518ae0aec13a82d30d9a034c67584d91ccd1dde342868f1cba337a3bac3b70fa24464a7c91c48987350450c8a17072231fc62b84c32aa9142605282490b2606e408a827926aa08c40ae8365040a5212257ce272225126ea8d82ae828b0f6412b8019095e126c0a28aa105e6036c02985090eea03e433f8c048a1330d49fa8c6c828b00640298145139627245f0865b0a111cb63cb83b7224a082c561465b8576387c1b2869e893712bc1ec82570032085c0fd865b1542095417984d919fe126c2c088fd254623ec0be881d292a01dc6fb465b87b2095c00c80530936285c50c8e1f06ca315c15d869e84af095c01b446596e631aa12bcb1904ae340a161c2d30586121212bc25709461194297d3f500711196251858907b20d6412b8c05035e11949f58d0523ea1cb4721941b1262212471d89530e0e549a232cc050bd2176400c87d11fd60edc88c931d049e1bfc3ac93e519ea337c0c784110d1e39ac4574257806e2c6468183d909460064257877706b233fc74c88fb103a14bc55082f3067e442c1cd80f908ca095c3f08c57180a07ec5bb912719e914be251852f0b3f4fd462b452f8032094c0428c048947006402943d9803233421bec3b922ce0df416f846485031e0c2f3828080a7196c6604019972600640298da9180a128c00c80530a5e1fa467583d915420eb426b80db24e24dfc47988c11a0a31fc68185810b3d1fa66d483630fd20c841d4941317c2449415d82750ef64a9c16947e999d60d8c1908aa101b6135c9bf817d0752315c3d4c3d50ef71e8ca6745558fb62bf2297cb1d00310f66029852f00310c861b180ac828306ec0fa405382820c84029414180320f641b180530f5205041d9823d0ef615523d4c019049627bc1ecc14100320f640294379833234320a0ccc10032092c029804915421f6c2518ceb0ba62dfc61a84d70bf623bc769838f17e60d8c1ea8c3907364bc46cc8c3a80a7014c1bc83b31ada00641258d690f52347a029c37909460064029824b07661fa46908d1d1a462a8445188fb103a23cc46088ef1da633ac06d84d5047a) (q (ReplayFast.packedGroup 6 0x2a0c63e822d18f6036c26c916501f20b0c275826d2a9a5162161c3ff077206fc33182f30722024c8f88a8318fa08b463d803913da27a43ae81fb0e061e442c585d518f2373c2c2868f0e721d2472d877106a224cc161883126f65302116d1f113da27a43c885190a8608b21ffc09323e20e444f48c8713da208a1dcc09323e214bc0e6c39117d1063e99f86ec812706fc1dc83590c120e34533809317f6024c2ea858b031e40cc0be83b90cc60e343a9918907d6065c0cf8cc507fe465c9ba81bf06b227f465e8a9709b24c4c49788991056343c0e6839b035638642b043ff831e40cc0cf875307fe090c6d483c487ff024c0df83b90cc618241c6875d06b2095e65d8599152d024e43b818f0ea61ddc8cb83ff037e0ee4304835914ce331460089b9007240cc0cb819f28aa174c2ea914f0ea6465c2c5918907d605f404980d301ca0554336942b0d0a095c41c88c30906085243bc18f0ea61ddc8cb83ff0baa0ee40df86630c120d64533858b23120fac819817d077e093c1e287f1097229fc1798c0118064c4c48f8dd48eef17542c5818f0ea6462432a8ac9238118260c7898d1a0a00e4304818f2066067c3a985d50b16462456483ff1b6a1f441dc8197198a06fc67985d302fa303451a81fb1a9620ac4189455042a034c0494609831e40cc0cf87530baa162c8c48ac9274236d43e88cf307fe198c1df824f0fe230345548a2719f90ee63f4818f2066067c3a985d50b16462456493a107fe06fc1dc875d0cc60fac0cb817d15b625e458a81fb0742174c3bb8039162e30ec2758af701a61b4410a84e910690ee61df818f0c120ee45904609831e263467f83ff8b3e063c2ea858b0ea64624819819f0a3217ac10487910c1246849d08c3907fd198e2cf80368773259c1dc4609841228c20c7c1bf0722198c5bd83590c120efc2ea818f0cc611943e88ff88cc70e44297838d18e90d1689d8384831f06fc5bd8359072221dc1a2818f071a299c5f5418f8b3e2dec1c88885068a223468e87d1031e198a446c1bf0d1e260a331c7d1037e0d643db90d8868b21dc0df839116f60d641a2860994ce2fa21a2c391159222342cf8cc50b1617541df8663190e1f448c8818f0c120da40ad83448cc721dc4428391037e2dec1ac858b077e093c8c88bf9152a198c6544877837e22141c88b7b06b214bc43b875d071a260c2cc91ef151a230425388cd191521de1c8852f0b1621dc12191911a3921de2cf8ac916f60e44442852f037e0d641df8877195a1f440c783691e8e43643478ca301b62a42442c39116f606fc2c48359159222342cf8cc50b1622145fa8a67196a1f440c794891046323c1ce87cb02fa1bb43db94c4910b0e442cf89c90b3e0e445648b7b023e329c6558877110a2a4c51480db130d2dee1c88b02952b29f45338a9493070e346444885910a260a43bc58b0baa517c0788ba310ed23fe26088fe816f02dc6d84b77847635e23abc6230ead0a1626082849663490c0df47cf87ce1f3a1bcc36306f101ce3e88072860300d418047998f322ea2081c5d102052cbe32194c68b6b00645d645438b1e150a256c5b509592c7647e81be96333014a85454d9af21532288c5850a210f8e2d383e2890b30142424ac396fa2b0a4b5c4df12d5289e25f8a26895315ac254422f8bda08ba57bc0b72575061e0c3920890cb131c43246e595ee535c09986e481e703cc7864afd86b22b6a55fc66d08b129a687e954c94cf06fc2c481fb26120e8439c94ff22f1297e0978e948a7b0d545f4425791824f646dc8772837f095c0df853c931b1d4c94b498987761e4a1a2c7970b16522464e87490a3217aca6282af055a0d14a5d81692211259e3e889370ea6122c6bf41bf94be06fc01c93f5072226344c4836b190a302c8f8903302fa259a518c7910a3217ac3a984891afd263656481be931306fc2c587d1291236d46a083b710ae44643b186f51311050e08a86cf0285024e88682bb2742140c8c683390ad2058404982b092cf07ec58f8cf11a22331c2e98d6f0576506c4208831042a034c30a4777897e117ca1a939508f514f63bb84c287731d4c6bf9033033e17643e88465274106fe5bb81bf23e2095c68141bf8a7a06fc1dc89670d862afa29ec53d1a21240e1c78cb6837f297c4b382570946240c3c882090bba0efc5f983b50abe06fc0de8389131a1d4c680819f2331259e1dc86c318e11f3e31386371a4114f64b3825709460ee451883910f9e1e2c900853d161528c694383b8935f46cc3e6496784ae128c5338a69077213fe3e784fe8f271e4ca2843b987722dda235c8a90bba338c2e3919912ce1d2423543b98772095c8f884c2877326bc1dc8afc94331d4ca6743b9943226bc1dc94fb24c90ee64d783b91631286650c89af877e2cc43f08b7b163a0ee459883bf0fc226bc5bd8b2f008a28c465b4b7b84ae36d426149af935e2cc65bd8b1d07722cc45bd853da79614f46424b7b96fe3172598cd411662299c5348b87221231c21dcca5f077e0ee43f0825709862fcc0d589af163e14f49fa8db518950ee61df83b914be0df612c837c877332cc1dc8b85131b0efc5bd43b987720efc12b84c30fc20e346da8cc687730efc12b84c314be03461dc82090f2e0e245f9898d01a132ce50c8a6714d2095c26183bf01a226be12b84c3077e1f841c88db51965) (ReplayFast.packedGroup 6 0x4a841f6873929a624420a2c1fd023f02243318465023e039c3818093028a00e4179838d07421c4c54187ad042e0efc58783bd197e0d948068275215a181c85584df09b232ec65e84e3225202ac17282a488cb047c04480e7037e198c3818093028a174401c83a10e261d740fd82f315061b3423282bb1876034c35c84a709b2459472780f90e2a1c44342868f0da2256417689771626283414683650a124422253cc3b01a607ec58a85930a5e0d9466d868f09be1c5448e891f124e458c418881b273208540a381ab135111963818b1719d214bc1b284d90a1a5394aa58cdc823f022407381bf0cc600e43ae81fb05e62a0c1d0839118fa1b3463d80db09b2459407c8e4f0e221c54368868f224231e207ec5d10ba633aa017c7d909e200ba044c0e7042e17642f5811f011211943e8878b10320e3401c89ef252e258c5b94089894e1c0c04981450ba206fc2bd811f01ce07ec10b83bf05e611943e8878b005e12e41c68039252e1ce436486b91d8652948fd87c70da20e6c388891d123e249c4909163106244e440d88c1154a4e6406c85270a5603f407d855303660f7c1098771028e1a3c04487fd13f61f8a253c03901ce085c23287d1023e17642f5878b1032129c36192970ea21d2c1c68a411749129e08f8391071a1b0c64744659a0a047e08f8465094e25844ae8774894f047c5544465823e07f61c88a8a823f047c0fe92970ea21e443e88b87094d095e232860883fb06fc0fe83590cc62c8401c811f037e0bcc3818093028a30ec36680d319e614bc26c825719cd07f608f8791007207f43e88b87252e1d44253c3b716fa285c3e441fd8cc60bcc08f8703012605140fe8b210d9a33cc26c84a683fb039c42280db039b1b34679411f8722321c3e8839113d227b402083b71a82189441b40e7823e07f4073881c823f047c0fe80e7037e07342a6896f0eee14f22a6c1bf039a047c3318703012605140fe80e7007214f453f8c3b05e61b34069852f18022ffc26c82578d1e38da0e6c03904ae047c0e6809303fa039c3668bff0a5f0d9405582751876301407782af0d7237d4146950f00424ed4284d52109070c1c3fd4257839a198c3818093028a07f407381bf0eba47bc4998039117a1b3461d80d31b5a300208fc1fd01ce207401c81fd01ce198c3818093028a047c0e686cd04ae25bc2ec83bf17fe164428184650a1208b439c89b9015230ec0748df5090514264b880a9187603a46fa87a309074c44161856d0f310b0e35c9109276a43e212bc03903fa039c0df8afd0d9a06fc3318703012605140fe80e715b6061449c8c00839b07f407381cc823f07f4073881d03fa039c53f8257023e00e212bc1fd01ce2bf40df411f8cc60bcc5648257023e1e440fe80e7077e093c3818093028a17642f58bff0b22182c25c82bb15b6061461d8e551f5e37a487e870e84af07f407383bf049e198c3818093028a0e440d28ad914fa06141798fae823f2b240fe80e7037e198c3818093028a047c5378a81030a0d6449c411f95fa1d742cc8ada81cf047c28480e704ae272a073c48304ae024c08f92790fb2130c2ec823f0b26182c25c8391037e0e3407382c306a24d540558cba8587047c2ec823f0b26182c25c82f30586129e1b28e5485870e3412b889e81cf0bcc2bd823f0372164c16180e706a207c49aa817d00ee360c65f94051979039e17982c30d1e08fc8aa839b1fa24af409381210042322c51e80e68907047c12b848324f21f642ec823f0b26182c1c68a41148600e4366854c890749e43ec88ae84af187408fc4a70bb20e3412b93751976047c12bc4830126128c331852f071a2a5c0df838d06b215ec3ae809305e6095c3ad8cbf27ba32f426c856312b11d6e179838d0072174436b84cd0d9a32f438880db08be205a2b1c6851cad150e26282c2894f150c25381bf0126128c3ad8359071a158c331868f256a233465f475b8a86129c2b1875b037e208c1c68d48904706fc3ae838d23de2ca446088cc8eb7167c3ad4563823e150e2cf8093094606fc241818506b20e342a1852f155a24e401c86cd1555150e0df848306b2167c3ae8599006d0b0e34782c2890714bc3f441fd8bb20e4404981bf03fa167c26185430b2649ac8ea82492736182c36e84b909e633cc284848317f230a4619868f1699142604985088a870e342cf85430ac6024c261839110464fdc116482392e62b7456c89710ee9158e6068543871a07f41218ca51992047c0fec38d10e61e2c41185d90bd61f440fe927910320e442a189bf17c200e20fec38d152e0e345fd809309461e2c3e885d90bd60eec8b58a010f921d943b1803915924a5c2b18739221207e44bf81fd147521ce4118d0490af33e4a67422d8ba208b40df48238f22208c3e883b71a82215c3e487630dfe008441bc03916fa4422411c8230c3a3032411c3bf10463fac297824e904700e49fa8c0c8fdf1e043f74777945a00e2389c88f037d19b60df857b030a54e2304cb1325422c52116c18506b221cc2a9923c81270e341c8822d012647c463a454397d6150c64944838fb2120a2a1c7d11705120e3e88c3e87ff0e84a1a86e912a2154441b821c8773181c7a142c38dae1c4c48e88cb1da623aa116c1bf012647c41df83b90c820e4454583b9037e198c1ff83a107220efc04985d50c8207ec8f8858b05e6)))) (q (q (ReplayFast.packedGroup 6 0x54842538254866f01c468240f380e2048440e407180e20f04149853d170e0e2458e84e7006e024c8f884c300e20e6c5be87910112048419b83651c3e23cc45a88c1037e16041df89dd08d6314c07980a516321a143bc87590a9e2914933869918a103ce12a925901e514f6302829300e20e84044809302420e6c19b8c5e89cf01c430283a10526024c044812107360cdc92d8c5e866f0d9470f83bf057630ec6ce82550ac632c40a5833685f30efc6ba87390a9901c604982931c3e0e2458e88fb114223cc45a88c111e244e44779163037e160409080890b3201c48f887910c0a07ec10e8aa5006e06ac2a8855301f227644ee82f909ce182462f83b708d614f42ca8e190d1a3402304c4e9242e1b4462a8d5729ea14f2273c389006e0a4c0498365037e17340908089077e0954542950d1a622d1c62842f993ba00dc1b28e1f077e0f2417c877904aa1a1438380a5163213a41db8c5e85f340bc81483b70fc101c62cc809305260e2458e88f3116a23c489c88ef22c606fc381836523e2496c30281fb043a1544273812b0d8201c417c853d8a7a315a17cc38903f62c744779163043a154c47d88a111e623040df858107924c5c3bc863f18be315c17c89db13ae314442f873b10e21a2430444e787122c744779163154a03e40fd821d0aa206ac049829323e20d9447988b511e244e40df812101120efc12a950d0c362a1462f8c5718a2473427492b718aa1b442738c528c3707ec58e88ef22c608740da81b30aa62a9447988c111e220c40df8581262e1de431f8a8518be315c4ed89d718a2036407d885f0e761a243f746098f02241a302c59902422f722ccc0930526387c0908089077e0aec36183650ac636741db90b88ac7185413a836504aa05646588acb11ca53b22a6d3b9181914f662992b718a114ae1c68c4289c735d48924293960e0e2458e88f1117a23bc8b181bf0b9a048404483bf0722138c0fd8c410a56321c1d0885f09d238f410e85a50da203e40da853d006e1f8490b86cd18f60aec26a927d05da0a54149829121b60f1c6cb90911da20954920812d102114f61c886c3188114ae1c88389163a23bc2718791188207ec46585cd037e496c36682bb076e00dc63d8d6d09aa1d8c52e86d10dfe51fc63e83c3291a4d42271c39102422fa21c4c4e304c2024c1c480890a5614be0448c588a570d940528c051442196a241c74b09050e26297812101120efc12a83890f5a14ac563452f8126098404483890f5a0efc1b2812104aa40bc3f0852b811220fa253c0a501de0d943fd8c8d2a5624340c982bd196111ae5c38d410d6d0e2604489ab04c202241c48465876e2df45c38d411442442462c43898112342a153c525098509860448e208243024c0df8261094e173496b8121054e0e2454b8a0113fa1192153c1bf0b02173496b8b1d11de23cc460812107120d948f888f122723b4c3ae87ad037202241df8a0113fa3304626827518da0a9c39c952b1aea32340be819326ce0e6c36686ad197a16a49514389872204840df85cd25ae31d2153c27506ca16043b892450d0a05f41538e09051a0c2488441218cfe048461b8021076a082430d81bf163a23cc4608581076a08243c8838927ea06fc3ae8c4106aa4c3c9dc846b18ad142606d8e4a894f02244d5808927ea3162235c7390a1111962a48205022a08ec0dc8ee116ee1f9c2ad8a6084c3024c232846b0a5633bc4e59287006e0eec1308cef1a5a0bcc1c8838d011231d46268365094e42941e090aa8a573414235c1b9041230dc33f83b500420484295879707124fd4943846b098614bc70f89a51a0114be58e88f1227206fc9258c4088d70ed410487970712350461b80210cfe17c428c858f08d514ae9fa8c5e8a4f0664a6f4509986e008433f858f0bba22a48cc446581261194271c0891355129e366850e88cb30dc01081b90cfe119470f84a70f2e269446c44a781124fd4639446581120e4462442578db632ea08fc1df1b35024e5798089037e0efc0498253023e374456d411f81120efc0498253023e07f43d687030fc2095c5394093812606fc08f85cd25ae4fd4587425785e640620fec6c3006d05169f9870c823f1fa45908b7b170e25e44be80e79a824422049cb1b011306fc1df809301ce17a40fd80890c82128c28a857b0ba2198c08f8359035e0e343368713045a211449f8861105220bc1e187390e7600e48b18923252e1b3496e8cf308ee11e444a87110e2a1a843c486870ed2245c46f849d0dc5047e08f81bf01ce0efc04486410fd1047e0738093037e0efc04486410946198c08f80390bb21e441df8641042e1b340fe87aa823f06fc04480e70cc6374430380390c0a051404983bf0c82128c3ae857b03f60e44581897b0d9a09d458a83ff162e0aec61d811901a603a40aa83332a462c4c08f92a109a241dc4888f9b14ea002484d818903021b644254145807206fc3318093077e039c2ec80890c82128c0a282570fa24a5c9f286cd0e720e3459292a1164d095e0a281bf077e039c044864119fd05160df866301260efc07385d90112190425182170d9a05148e281fd8e72095a0a2c7d1037e0efc07380890c822c8208fcb1307da2c52044c089023e272a044c039011206fc0738663028a024c08f8aa107421c4c0fd86cd154215ec5398a9d0a5e0d9461d8a9b01a6) (q (ReplayFast.packedGroup 6 0x4f840be91990031189e39c87530f29071674c88f3238e22d446088f1227223bc2c185e309b61a3c8f781c5085513d61d784f5150916a60938021125d09fe13f834f009a0b4a108c037075e1f242708af327ea08445aa8b330402526c2d480db169516a61b08a89096f05f43bd4211a7ea228c47888bd106223bc76984e1075e173458f8627221e0d8413a8e0902fa1f2c0fc85a70b52080411c894f260615bc59486d1096e11a41088b268f9748d43668b148c4f228c47780f9024e189c58b47c9875e13d453947c781f2049c3138af88f3b48d40e643e39d3223c441885cd0bc614540c2898f0e7a1cec45d83e311c51e564c78018885714540c2810311be10ac0e5478999a601145ca477996d601146114775a5e21dd23bbcc21008a2d923bacc0b25022e623b6c525201d050e2d9855f02851da614682a88a23137c04188c1116a471c28841c79812071c8f287c08a2314444b5475b823a0062389c03719961a3c66b461791b6169c30b470f94be3a020d1c521008a06140d1443d887a3c6a2f2c2031739168e42a8d7281ff104426385e50b1206bc07f88cf10ca4bec3b685a28e1b1b441cd82f08dc31a3c26286e08dd715f40c281ca8dc7292402289a68db3307c0228b628503164c2ea819d0f2a0a0235bce1322091a860fd8c0e8b7f164c9aa406d8b7e01b2349d00d1e1e04e475446899d4e1bac786467f82723d0a336c3a31711028e2c280a28cc31a14157465ba57a36f2320c0451c5118fe36b8ace8c4f13343ce4625827a3b1230ec137027a39ba30dc13b1de516d625185b48c2300d421a8a87060118263eb886c8c0b06bc2c192d88b330f945604597832e124a2b1c15907cd14f629e89ac8a9b4a2c39b91088a7b0114526452f837a4a0a1f3c3e707d2213a295c6c9149514362b88bae83d30554a05406b884e144a034c06900d5068e0d18b0483b307a40ec857289cf32bc11c40e388662952070cc6b0ab63702001c0e10006038a235c4270a191026213840883cf079c12c4465806a1fd418043f3888e460a000c6430cca1a4c484890b22e2213414480011e410f961f28aba8783001c043438d871a20121dcca551b5e4e921c8c0b1025a03721c6d17b11d90e265c58dd917110df62c88610868b16a42cb433f96ce2da43478b5c866f0cdc69d839d1a350cde1d083a31a290be6101950085972d245719253164d0a4e62e925317b90a06376858b0baa487a130c1a1240e513a116c367015908764b28dca837f032c08041b18c6e35b20d6c51914d105c65888cd70c822a62090c4bf0501043e1dc8f0c81e71e6c1a240eb875e01fa068c1391e05024e0b8946e81131d7436b808908220b2a044c75d0bce1a3c46684112461014e06d8a8e808b0efc0df808900a6070c1ac80450126085c0d78253072203ac4c99265124a128c1e1817d04261774620812120063c2a049c093008a2f72049c0d1008a31fc0df805306b2070c04483bf17e606ac07593e10242024c25140eb808a14ba068c04504c203ac0798045072214ac0df805306b2070c04483bf01a22fcc68b84a281d72c1c130804501d603ce1c88bda81d72c7447988c1037e014c1ac81c301120efc5f9839103564d349f092a509461ce4049c5dd01250346068837c808b0e3402240d7837a08148ec404580a606fc02280f3021e1b0c06b8bfb24ca0e6c1e180ea81af0114079810f037e1b3465e89ff13f62c74478913910621734029858906b2070c04483bf0776087425193e1030a040c9b481ab035a06c407a83f323b207e403c92a301ae44ba10ec045077603cc087839118ea1b0c01b81bf024227f4500805306b2070c04483bf0bba03ac0498c3d05e6476465d8a97040a01f46f885608243014c0e187390ea6263c251410f837e014c2c481c301120efc1db93f5224a2df412985c302422e1c073862707ce00844de8a17096e06bc087412180a6070c1df83691b3903ce0228089198611941304061857635b2022c053037e16241ac81c301120efc07985cd163a23bc47888f31da644e44608045199227ec4ff875d2a8e4ee471d8bfb0e7235d403084a327c2061408181ab01ea10cc09091d880c306fc0298359163a23cc460858927721ce43ae8e3b038602241df85dd012647641cd8b3100c21c1c0fe4093837e014c1ac855f03561f548cc4045963a23cc46088f1227223bc76985cd00a606fc2c48359038602241df93f5008a024c25193e1132606141168c6f256a040c2a989b713760be407a8433224a04861cd8b3100c21ab438386610f0224f2022c05307222fa40228c8681e706fc029858906b2070c0448d0b19864fd46038d4703f6251c49f85970f9632042518b0919c103ae01b86cd0d921ae465e94a509aa34ac52e4093a9c236d2038c27510ad014e1c68071189a0a4c04983650242029460280f300e20e2458e88f1227206fc2e68581077e09d450091f1094e014c3a587a318da52ac0754121871a01c4626812101120efc12a807105260e2458e88f3116a23c489c88ef22c606fc049833703f60d9454b91f100a636741cd821d03561544a8986c3197600dc26e86cd067e540c65e4337824201c45fd40f3871a03cc0388c4c81e70e240df8b1d11de03cc19b83a11c7a03e427486d112ee173496b829301260d94038812101120efc1de8a0105e20bbc14682bf1b3a) (ReplayFast.packedGroup 6 0x1e0c576875d0a464c0c57286d11bd6355c08c8ae10596487495b91ee88f308e420ac38f14f9104e11c838f17f10fc611c8b8087c7135440f4189808a062466b43d183164da211cc0bd008a168403e4233884a261203ec07d017a1f3a03ec045017a313c361807d017a0f8a0c0c1810af106269258c7680fb08e411980bd00fa05f447e88f120ce20c436683d080fb01f42098188847301f40c4859516ed06260c4817d07e208cc2e68581008a02f455785f711e220c411c8a9887e301f4677807d04660d940528189033a130c0be80bd0b9a17cc02283f120ce1b3435c8d290cc10fc63f085491c5a474c39c8954831300dc119807d23e2130c28a84790f160d942e68581008a02f420a8aaf0bee23cc46088f1227222f4477831704020dac0e185f10be6178c2678739248a35140c484ff189e09d41a38e091a6a008c00a820507e2225422e85c70f4a177c28980f104263d621f8c0450f0a1e1c1f886870d1e1a2c523850926690fc61ef87730ee21d7c5018ccb06b60fc444044ff808a2a62267c07d017a54ac8334415882a01f223cc07d017a08cc20a85cd0b02011455785f711e623047168c4f2a561ce43898770882b08ec705441383721b6a1f1c045071e31da1e8c201008a133c54c43ab84d249a211cc201008a419c91a86cd199908ce23080bd875e01f411e8c4480fb08cc1d5807d017a1adc11c43ab80fa02f420a42398be6011427f4233817a11e207aceb5203204e478d40bd87660f8c1d580bd1d3223cc46091c70826060c07a87db0d8618e42ee8c5d23861ce491640f587c64fd405e8e9911e6471c209818311820f8c1d582090f220e141c1807d0b9a31741ab93b7011648b49ec80f50356006439c868500ee08cc11c85dd28e20b5c16f91c30ab615742c6868307a2456a31cc7db291d104e1f193f500fa31021f1c0bd0826173474c88f111e623048e383e303060e3c6648a97198e1c741ab922d003203d439c928f232e163465e88ad07d6135c98943e380fa0f8c3db8821190a31d42e683f9073648ca1f1c07d104231d403e80bd08261edc74c88ef1da623cc54583af07aa080464287830eba1ebc01b89e713d61b4c36a86d707c631f400c81270bba443c2888c790b1a1e8ca3745398582346205ec3b3164214e41d582090f220e145be807d0be21a9c35586c10fb62bd431c8e1b02021af46df86b30c7602f497946ab8a721aac1d58209224a2bfa355c5390756082489286ab00fa1e441c188a311de23c489c87c72602443c2af8d5516021c3492580190bba51c2386d12515e11aae29c83ab0412104c8928a708a7314e4587453f8eba508c1938dc48a730e3c03e8b0289ff0e3c45281ab17e632e2209c413008a11e41c785a1197111e603e804518ed10560228b05071e16845914413848201f41d794490abe104c29c81428827386c1e94145871e332203ec79d27ea01f40228cb90f3a01f410084150826051474c88f30b0601145048a0519ae2a6423c84a30bba13fc3668037199a14449518b09199511e674c88f11062061491a86cd0d5505163ce841500fa0804209814509461d4c36186cd0bba3a6447a89230b0617cc0228a09140a333429f8036828b3a6447a892311e244e445e88310b9a01140c2810300f2282450286cd199a11e49b4847719961b0c01b8275015249f41dd81448a7f135429f827505a60eec15e80d728a6051229fc0d31682400a0a2c2bf0f161b2490787cd019e1b440a244158f3a1b0c20a44cfa46a333220ac07d0826160c100879d0be601143f086cd199a133c20a84a31b7e14fc0be92a31531133e03e84131d3223bc76980450f3a17cc3f084f50d9a33342368d7508c217c42e68115082a128c0808dbf0efa28245028cd922124c0c1fc828d0e1911860228cd6882b3a644789139106208042f18045020601e423b8e0d0f063362209c07d008a2c420c0c5cd26d20fb426786df082610540c0847d0e761cf423047cf808a32e23cec04500fa313a355c045199913d639c8753131e130a03ec6ab00f9084613a8349069e05d40cf85a919bd050e12083af2892050ca0c407d876601f2067c28d05b226ba03fc7392a3101f601b82111d32189c478883100fa01fc9fa80cf199208041b094cf02fa1e72067c07f27ea01f427082111d3223c445e86270b060ebc2e680cf06c2533c3fd817d0d9a13d465e85a7a546036c2d3848089eb05f474c88f1106223bc76985cd0f0608042919303246a085436886d50da6283c5088ce901a60f8c093861509860bc415e819f1219033e74c88f11062189c1b094cf02fa1b346638201246a33c203fcc5f00fa084474c88f30c4e0ebc022836107a601fc10486a70352177462e89690a22314203fcc5d189a04ac74c88ef1da623cc2f980450f06148c98181a918aa1b442ee812728c60bbc288917318a2465c455407d8422189c03f8aa90be6084427a862700fe4fd474c88ef1da623c41d785e306c2526ca6787fb02fa1b345538a9d152e13543c182010a462a249818a9f01a61b44093861528c60bc48ca87a7019e144c486845d00fa383455042c5897e0b122bcc57924cd1f2ea5c8a648d6f4a5435b439180620e423e4c045168516fe11f85be8db3006436c4795a3e236ea31cc6390f9d069e0d381a08bf7172c2fd407f875e5064a24807f0b66157c0d58351124a))) (q (ReplayFast.packedGroup 6 0x642bb85cd0bf223bc769804706c608e46cc83d507361dd460640d58526173400c8577004217e447888bd04721f4c165889301aa305427086cd0b4e304206ac5cd11e244e42bb85290c8a0f7c41888ef1da6145411c85e30402085495180d50d9a30b46158c2f13861cec3c18523112a4d3c98142cb8526011c1b184b683031a3c0c042939b32006411c8bdf0aee17342fc88ef1da608e41498be6808f008402385f3047204ac1288ae6808f17cc11c80210256094416584f505fe0d84a67807104ea011c13f8cf507a50bfe01080190aee17342fc82cb01be1f4c2f98239025609442dc839b17ca2f7c1fc8be685970d8400c857700421f4c2e685f911de3b4c2f98239025609441e9839b059608b61168b2085972b743ba8aee858b08b4599427b84a216e2139c0190aee008488380df15e508b69408b0e81bf23cc8e388f1106223bc8b181fb030a06bc96e950900f1008600c80df00421f0c553402180422a2c06fc04904e6006406f87c314da503c58f8c5d0d9a178467883d119c9037e06f822d003209cc88388f12272008406f836b0aee17341d6827b0a520f7c642934d006e279c20a8b0284f7061458142738032008411c82330316224c39f8c0a846708e45f441c586c60942010c0df004207142aa85f3047250b20e2c0490043008406f81c5075a2aa20e2c0370042037c00c85770b9a105c88388ef11e223cc4658ed3227223040e283631c3e10ac55389610eba0ea40d48d010376049454f827311d603e470c8a9a838b0dac553875d12b6257c20a8a72835309ec04f849b0a4d049609282328043037c190803701be00840d481c500320c5c1b583ad0397441c4798b21146628dc1f841c581be00841d68d10835308e41d68c0c8043037c182832106c200641b583170aee00dc0e5875d220e23cc46088f1227217340e280a903520fa46f5802083530ea43c8834107a635c400c81a91632546c13e41c58eba00641b58317006e441c4789139058a040c0e283df1416104a162c79107520f4c6b88037003215dc2e6897d162606a4a11873904f9072e88388f3238e23c489c883111de458c2bb81fb0472178c5178b1f279628ac0c2898f25ba01e408181cb01f210e405880d3007a191403b8161058a1d843a082ff12510b165158a2f0a2a011416588df19ca13e42778cf119f60dcc162430581be0c841b080df003215dc2e685f911e244e4182862700320ea41e98d710f2215dc11c85cd137a06a413e430587520f4c9e180190aee17346b885f911e6230447891390f220c5c11c8aeb15da25cca3d81a90ef609f439c8d4528461dc41f58ae10d0a02a46ac93df16320cec105817a835335c43c894a9035231b41c1827b056106a602283052aee30ec0d4427d87520d2c13e834f060e0c1413d8ac328aa02441458b1905e20ba433886b0885709a41318c6c81bf10ac06f8049152d10ae6cc80df0856012423b442b81be012420bc23914fd0fc61f8841281bf366406f415f848e0f6a06fc01901be057c66387c318e910563e181c50825057e06f815f1991104e88388f3238e23c489c883111de458c0fd857708250fc6347898f038a1dac95a415f82be00da165c1af0855057e00c80df0596331c88388ef22c607ec1f8836302be2a5c0538247227a06ac9a094bc82bf006488388ef11e622d44789139152e0d8c3ae8ed31196091c65d815f043a52f41cd8cbf197a40dc4da43f18032037c1658cc7062e0fc42138577220e23cc8e388f1227220c4477916303f627fc4fd8b0f082706144c781af25ba01e4081873b039610e40589319007a1ff417fd1ad0fc60bfc23343f18032037c663875d161e071465d4373882e0e543bf878127090b2e06f816f84722fea06fc01901be05bc940872882df08e46068037059605bc11c8373082a08e4123899717d2062c43e8dc286e70b2c11c85cd17fe508c39f8be882df08042bb85cd0bc60dcc883928111de23c4479838f0c662c344f989f722c644e48e38cb715a621e4449852924ca06bc96e836d0ed600f40e5842b02de10e4058894926310dce1008515047217342f183f1082611e43c1821f06e60e3c88388ef1da62254291845d1bd62fc21b9c75d04720e3c56c81c517d9087e11c8dd281bf037c1b9821f08ef4a04554421f8032441c477916311e622d4478913925020d8c10082471a2200dc62f85e107a6339c1cd868f09b6087410f9399087633cc07c86b486e708e41b98c0c87eb1f0439c84a686e7037c00c823914fe15dc11c85cd05961d741bc82470f060d8ca5e839b0eea207c4a884b911ee0dcc4e689cf07ea309c2ca80a7149e4e021fad4b7144630c21b9c4b90eba51a426483730b2a029c4cb88e5149e05944e3945486e7288c61242cb8472302a06fc0df00324a04590910711e6471c4789139106223bc8b19281040215dc28a85cd0bc6061493281af25ba01e4081837306da05bc21c803d01620f7c44a8477253620243f58a590d9a278a06fc239181a08e453f82390b9a037c6058a5307f1037e3c182010032145411c85cd0bc6441c47788f1112a20c489c80df15d6040c03c847717c61b3461540df840217343c185e30032145488388ef112a117447988b5118223c489c88311da608e402282cb131e040c03c8645007a11dc05a81a901be1b344048c2d114e1d740e283f48597) (q (ReplayFast.packedGroup 6 0x17742e68aa7155225844ae8905152e08b63c88047057651046c78d6d086e1ccc1a594a71ece0ac20d5c287045a06ac00783db0fba301a1adc75d0b024e0c2cd8bb6845b08b40d5800f243236646c983d3075e00dc1e9839b181a302c27085810eba2d5c2e6881f17f5095e18f90a0845b06ac00783d3075e29fa0d5c1ab0fba12da0d5c00f243200dc0078d9309da366410b84f50356331c20b8d08835707ec00783d30736364c1df822d27b6330c50f8a1b1a164aa496989e107020fa40d581b3036a2c6c41a80fb062e13ec00c80d90fc6212c43d835b0c3e09d47f4422d83f613842c080210b9a23f493283dd0f7208b48f8858f11de23c40d581f1106205f48c38215025e402c804831904ad13d65c48b9511f22e6a276cd99001e364c1ed87dd08ef29dc54b84771545133e2168a1280ff173c03f9368896f003c1ed44a7aa4a1c3c09981391df90be62f482f91b4d126e50a91871425009e01390c51fa5124604c930481e70c143cd82b1005a0e0c18580f2828302540a04479869e05d41a44467801e4f0a1e6c1af1086471c3754287801e27520a1c00f1b2501f63cb82b1070901862ad856f03e9003e03e852d050e0d9c007806106a20f342338239071e28fc0a1446788ce0e3c6098d25165a16243ef839b132a524a233c38f08f22c3a1e6c07d0a5a0f34296807d050e2e543668467060736645c78b9b06062d5a23ccafb02dd0b1659682c515b9119e0308b88882f34449408c0a879b267c0a1407d80c20d4403e83cd0a5a003c1b3858b188e19a41c78b0f198e2a5c5fd81830b1207ec93088291056458c41893cd246a32fc2728cbc879b01f4030852d06ce0f342c58b9917122b144ca8669173650c45ab9433247d01f6361806106a2105c2968361001e10e46c5838f00fa331c93b8bfa887300dc2ee81c314ee2e242098b99172a30f48808b8d11de23cc2c68ed31182119c5ab83b317361e0c98a93b9075e10e45c844679b320f4221cc7391a4651ba215c78b2401105e030943b001e0d9c1c78b0e882b05f481980188827160c2c48bd487e3426486443e9a5020f5e1c78c8087a329dc5cd88f9006d0dce1d18b5686c703a40d0900286971b342ee86c70a760cee02a93a0864342b476f81391e950c1610680230a710bfe3999464859715fc6ad84d51aa101861d48060852751c48dc946e80c314b42ee836706c201848e186cd05262d4413d42938f220a4c130804d23190a4e2ee9003231901863c8874900c109eea368277085a481c9994273892246320e3c583035e404ca2641c58e9a36ca06ac275051648dc1a740c389b61a3c61e8581038d011e3c892b28043011c3ed80c3003215dc2e685f901aa366401088f1227223bc0e2924b04af321c0e4c9e118e9071600c85770b9a36640108239190a060459540d5808e1f6c0618021003215dc2e685f911e244e411c80d524962fa2010c0190aee173401085f911de458c023812b047217cc12b8d99039207141cd827323fe2a949cc80f90aa609ec3618c5e84f715dc2e685f911e222f44778ed304721dd435687b5197e169436886c109da32f468f8cba84e708e460685cd0bf223bc76986c304e507163ed9233038a0f5a139c2390eea2f7a12bc0190aee17340108047025608e42f98d990392060468841c98fb64f0c0e29428830317e44778c0b13c2331a023c0190aee17342fc88f1227206049258d99008e321c0c08047003215dc2e680210bf223c489c924b04ae0dac13981c901be07ec47988c1008a31ec06d92a3072a221c43f835b11ce14949dc4273803215dc2e685f911e244e40c0924b008e1b346204257839200642bb85cd0bf223c489c8181249636640238233990e072e9408c748393060402380190aee17342fc88f12272492c1194181803215dc010818103f607240c592a319e21b3462e41c9808e32120c0c047003208e45fb80d50316095a06ac239169e2fda023c037008e00642bb8021075a03540e4827b075207ec1b583170302317c0e58cf306c64a8c25b83d48303072413d802100320dac0c08c610aee17342fc80df11e6230418b804515a605f41ca888710fe0d6c9dc87390a4a239ca958b14830309ec3ae8021003215dc2e685f911de458c465895711e6230413989dd0301072613d80190aee173401086cd04e61b342fc88f3118223bc4659163075a317c4ee89570eba060662a879107520d040e48181024a340213dc3a9003215dc01085cd0bf2037c3c8812b163e0d8c62e82bb25660f5436687a304fe0b2a06ac0d50472011c13d8292859753f461d42938f22008400c8577047230045ee92a303f24aca13dc6cd17b9095e01080190aee1e4411c8be50d9a4acc61681f9254506061b181a881ab011c1d4817d0be608e4010812b04f60d8c1d487a917b9011e01080190aee03540fd80472546060465e86cd189906069408d99039a317a023c0371b320604664818102fa17340238363198e3134a6782750e723824a1181b704ad060601b80190aee173401085f901aa23c4418928102fa07ec06c88f3116a22f402383631b320a4c1658a33146e1b3467980db0302339c13a8d2f0db50b2e6cc8d108527366462f40d581aa0a4c00c85770b9a00842fc88f1117a23bc769804706c608e41658c15182e13846cc8c1907aa1d741cd87b10d9a142460842cb81aa) (ReplayFast.packedGroup 6 0xc1c19c82ef1ad64634380910902b236820e4c16f004217740d98791017a1b3402383a90576082c21b836304f646320b7c16f0bba009c05e800f16ea1d4c1d586cd2222067c0cb80471b260ea4a2081cd041a0c1c19c8bc7231a35ac0ac83e7221105be0d98027001e2dd4038c46705761e8c13f8070804f0c5c0e48239047a05bc013821f182d009e0e4816f047a073c013416f847a0724110838f02dd0886013823d04421eb40e482390be64a0493b82c4845b1e4418b80bd001e1b3402383a90459073e9408cc681f708341608568804f0c5c0e480210442090411e823901f6003c6df85dd062e17bc3c586cd128606c401381cf174629ec884852b02021be43574241847a08840e483170fa603ee07d838f04722ccc93b8c18847b003c9e181430f2207240108221062e02f400783cf0d9a011c116c2bb041610dc3c885dd062e133c1b1827304c108860e480210bba02f4007815f0bc21b34108833b0f461b1a108c58f017a003c6869306834f05f411c80d301ca069c569937f0b020b2a0d3c9d113a6069a0e4cb99017a07240fec241050d072611081c9006e08f4116821106e607f2116c1c9044200dc11e875d045a2b1400c943306ae325c1818b590cda159a11ec2210eba072411e8ac506ae4aac5c64211958a0d5c2b3833f04222d7211ec2210eba072418b80bd001e02a46028143045a0064641858d0cbe2b141ab823d0e72354c5c7423d8bba1e443d583cf052508b60458ac4844336645cd41c9973202f4015817d001e178431480a5048e072400c858f032a066c668899f095d07260e48dc28423136c1ad41fd8cda2d620fbc4630179073608c8d7a839300dc26d8b8c836b0f34a0d41b3817a003c05640d584ea035423c82bd0d3d06c699c91e7061d06ae2ee94f2835326cc0108a6a828b16f42db8673251503c6012801701e2443207dc9031a4d03862e6853e81b31744925818b226902f60d5800f01b2038405e85d90fba09146058adb16ae36640d48c0d07aa2fec3c1839b0d5a252c89c8145045902f607080fb1816342405e8b9881f703640d5800f01f606a41d783d503661e8c1d98b9519860f5c10081b10f0628740078af5006e0ebc0da85e7299e05f43668ced0ba648d40908835107a33dc769812726061b441089195003211742d541b381f6003c06c8af5006e0ebc0d581a9036a06cc1d981b10bce02f4880899b133e2e2447788f10f063b4c978852326062e44368812705e20bbc14682bf0392548410880190a2a172436683710d2a22ea0e4cb7501160d5c21c8018836b29dc11c8aa283672b1411c8b1a8363342c05e8b9a828b09d40a28147a3ce52b20a2c7390ea61d6a07dc1ab01b20942070c0d9001e03ec0d88d99036a17643ee83d50736072411e81451a22331c5cc89e10f064cdc73088b1102621242a2854f12a61ecc0fe86d1044233eca8b80e119ca33c404184df01b64b8c0a34145835e06cc0fd941b108222f40e692d30eba07dc36686c3197a051401b41cd835e06cc12581cc85931b0401b424ba836210441881fb035e036c4698079082a208211ecaa9154e4b4c54b41c98bb229cc58f93e3161e2c8491f89e107024cec458891d162e545c58981fd09be1a3c21d81330e2906d66618d0b1a124b4c58d41b3973650c491f8b88836303640d581a9808e119c3ee9472828b036c26c8e4a81f7085c06c81ab0be6094206cc1ab049608f40a28c07035205140d5823d049617a40fd8d991546342450d8d0b143e1d740d884670592330c99d83e925e248fc4f083810f0647c44a5854b036606d441a891d01f203ec00c80d90fd6174445d86c308ba33dc5108a1d1546072401b41b1828a36641258d0b1a121d7450f8a1b1442287455181a903f617a40d5823d0fb60f3c01b81b10592330c11083e925e248fc4f083810f0633dc8f8894b0a9606cc0da8835123a03e407d801901b21fac2e888bb08ba07260e48ced232a48d437e86f702fa5484a9541c999ee11d4894841b19c21b4c26f8d868363092c5108a1d1a1207ec0078047057651040d886cd0416006467687a3079633dc1478c8104fe0c1c6808bb903924422147c57b0e7e062c89941c9851e0ba20d4c14504962e520a2c1ab047a003c0a28d9908ce0f541cd834b0b9a06a46058c0d07f22fea0d4c14508ce0d2c01091f11b7e0c3c00783d5073636640fd83bf035223bc8b193990a8e20840e480270d9a05f494092a3197906a61cd8e3524ba1b0c47e88a30352356caa08d66877f05142338d99049611da1a5c1ab047a2d5c0a284671b322e2436183d08353228c47e92711ac505160d5823d079e05140d4802123e206c45fd822d871e2fa20d4c145035608f45ab41458fb600dc1a581ab079e1f4c11e81a9004206c40a28417198d051601081b1114623cc46088ef1196458c2c785cd03f6003c2c081452776255c3ae89fd140232fc11687390e9e1d243e0877119761a14055841d055a115c14685350c7644fc37b846f236108b60fd853b02fa4a8c3668cbc836347c43c88b7d057606c41164145804247c46438a39146a0514116d1f10bba08b20d4c34b09c206ac1e787d30496003c27a8791008e2df415d8b991736267c2c092c7286223bc4799163119623044ab8b91024a0ac40d48277086e2dd416986cd254e284a1a5c1ab079e1f4c53b802123e2))))) (q (q (q (ReplayFast.packedGroup 6 0x12de05f806f005912be12383868953121c6a6800a891f01145cc44879a9a187211ac5810ede36ac11a44858976439a241c35508ef334c11c8b8a88cf01148e54463851600b221dd07908663afa10ec21d0f99037609c80dc87af04dc0988e74826b04d41eb44399c8e04fc30d442b8fea3c8220dc48f090d105e2ac856b03dd10568088f13025e3daa1fac3f515660fe626c803687eb135c26a8ab487d31c0c26a84c9008e2d142648d3287cf01145cd43e5808a2e221f1c19500590f760228ad684a3029412843db8b06493a1bec37d0d390e5e01a861e872b0e5c022839487af3534723812d1e6d0f5638a94af0bf903ee1438230804303ec01041ab83560082078c0f1004103ce0798020860b0c14010433b86760082073c0e700410f4e6ba802087a3138c01042c3858600821e7cd6900410f362418020879754ac01043bf987600821d9c61500410ebe61c8020858b0b1401042c18582008215dc2bb004103be0778020875b49f401043aba59e00821d4d44100410e0e6c780208703449401043798d720082168c2d1004109de13b8020859f0b3c01042cd859a008215fc2bf00410af615e802084eb09d401043738d8a00821b8c6cb00410d9e364802086c71afc01042d385a60082072c0e5004103a6074802083fb07f401043618caa1d3c6bf42f98f060be2076c0ed00410d6e9fa802083e306e41b2868d03e205040c985a90697522c01641458dfa0a4a056c0ad028906ae05681aa81e702b40794341815a2ee2067c0ad019d0cfe056865a867702b42a6430f815a139a073c0ad01cd0b0e05682c2860702b44c442cb815a1582162c0ad14590b06056852a857702b439642b1815a1e4a149c0ad2a410a1e0568cae84ff02b42544041815a010213ec0ad158509ee056930c84e702b4a7c4261815a1502128c0ad222509360568484849702b4a5a4247815a0ac2122c0ad0ddd090605693b4847b02b43794233815a4a2a116c0ad246d08860569238843f02b4907421d815a46ca108c0ad0f3508360568918841302b48a341fd815a44220fbc0ad0c7500b6056802c83eb155c2b281f480fb02b403e41cfa14e0cb482b41a9862e284c0e480550352157c45681a483970aec01041c9862e284c50a8175034206a60d48a128367306c0228b5e835307546894027804e0c9c1919072834f0b5c0ae4187834e061c0d484c1099635820d4c599034f2af40d384c9099a2ae20d3cabd156e13846ae41879aca0f9426b8d5e805300a40c0c00f1409050e1338269028505be361802082d75554010415f808a26420a1c2090ad100a60228029002e009400f808c81d701144d840e1a21a008206ac6cd004102f605682671d8102b600780ad133d003e0078020815b011450440718bb2545a01cce431052352a013d06b065a433a010c02100723162010cb6f04722f7462e8b6f004e3104010838f189900860228c4f07520eb462f879124ee2bcc01087950bba27744ec858124ba23cc46088ef1196458c1b39233015a00dc542895701c23154628812501563d9c1588ac3055e1a9c1c1830b2769009e62e803918b22dbc01c8071047223f447a892311e220c42e68045189e00844ec89dd15e62f74302926501f20e6c31381a718be142c3c8926f068200dc1b0802704fa05f40cf94db038e340406980770516058458c82f10972380a038c03916de01146278c5923e20082024cd37008a2f0a023c045177d00ae015812f026e3d0a015cf93027a3bd2013c5b923e20942007c0bd0092011c0138d09001e01c402380271b3200ac6858c0716364b4c661402b83fa02f2007c0bd0bc203ac1bc8247001e09d401580a50c5205ac565819329da12ba038c0eb00e217743a986cd001e44440cb819f075636d405e8143079e51040e68339178e46342b180d480e306cc075800f00e103ae0b780eb008e009c0af416f808e009c68480eb004e011c0b783ad0302130c1168c8083034f6c64085d1030e2c6a0b7c027008e03ac0d9815f87ae330a075c047004e2e52023c0bd001e09343ee83da804f03ac023802702de008411c85cd02be47c40d48181198e4eec2c18aec8353008468881a78fa610aa0afc23902be51dc648928117ed057e11c80bd001e057c1ea839b161649945fb416f973203ae00780bd008e05bc07580210ea60eac13a8a1902d652b423c86372ae61a7a075c1a9034e011c05e800f01d62e6c5ab866d0ace2b120d4c1a702de011c3c587d32402008400c899507360ecc88388ef22c62b145ab8da71711069e05e8247050e05bc8f880190b92008405e800f02be1f4ca18824707a60e6c2f08581008e069c36681c903522d641f18b5e83932e9c5e290fb177506a62e48581035223bc47888f31da644e445a9253173e08745d041a98bea08d45da41a782de47c42f980190b92008405e800f02be1f4ca1885e1008e06a45ec83f5177905be0238027034e05bc11c823317d1069e0d38027076626541cd8b7517d2499458141a7839217742c08047004e02f4007824702be17841e987d307364d345ba82390b9a1b34108819b032a069c0e58beb17ea0f8c5f741a7817a003c0af87d30bc2091c01389f913ea069ca2a81f6839300840b7c02716e9011e0b780210bba0eb405e800f03921d4c1d586cd22221ae40cf8197008e364c1d482bb116651040e6820d05d2) (ReplayFast.packedGroup 6 0x1b3634d85e28a53027c29440cf85aa033a1f2ce951f3e10cc7d44337a15e10cc85b42c787ca0b1a0d9c3370365115e22b85e287d30fa402484bf0c6f18dc0228bca8d97094c0ae412d9d8e3ccc0968f848ccb3f94196832b0636405c7d7833d20110cc60b1833106810ba617486ff077905760ae8664834f069c16b86658dca0d0230cc66515a90e9e28285e2869714bc1a542b9874e224442d917d0506186400382b88ac31aa42b0425784ae429a364c4330bc51b1e13a83688cdb02642f14669a41a4b2220ec41d0bc50aae342868f0556178a330c6850d1e39742f14341868219822c8c5910bc5197e94b87390fa2454c1e48759113622748fd88c112461b443b987110d1e12e49e485e287eb0fd4334865f09c219b2362c2df05a5119e09782710c922134215886b08cd1b0e31d804516c10e3656680450c6503761c680dc856733cc1598bcf008a190235fc6b10b5518a6313862b19e61adc0c283ed2ac916ae9c9895507da18cc0c28628801f003c2d54109801e042227ac00f09e9152e007854a8aab003c2aa454d801e1532273c00f09cd142600785088907003c2414439801e10e235ec00f1b1906ce00781b28d73003c3bb43f5801e0fd21f4c00f07d114f6007853c8093003c0244189801e062235bc00f0ef1168e00785a28d6b003c35b41e7801e079a1c4c00f07110cde007833681af003c06b4171801e05c2359c00f23011ac60078e2c800b003c0024377801e0dda357c00f22bd095600782548d57003c4e04253801e094a127c00f049d1a9e007898086d3003c1b446a1801e336234fc00f140d1a760078a028d2b003c69d468d801e34ca345c00f18351a1e0078ccc8cdb003c69c4669801e34da330c00f1531197e0078ab08cb7003c69e4641801e350a31fc00f167118ee0078c1c8c73003c6674637801e34fa319c00f166d18be0078b108c57003c59f4629801e2eaa313c00f176518960078c768c47003c64f4621801e1f8230ec00f14a1186e0078bfc8c2f003c60f4615801e308a307c00f15bd0ef600783bc89e3003c65044b3801e334a017c4f10c1e1c7c38b84b3023200ba307c7d927a1178626985e08bf30c1c25745f7860e0dfa029c51900a645fa2fac5f51fe60cbc7d645f5865a0cac7da40a7814e178a2f4c4550bc5179e8249043085e40ea2f2c0ab0bc5123e94c85e285630b5c1694103a83606d442084312272040a14dd2970fa2194c158402f801e1f6414d802e88c3003c230800f091e2ec225dc00f098a12ec69c4085801e02122c3c275055d11de0078981134203542c386e287b7003c23b439d801e2e2a163c00f1971048e093812284330e741ed4123858e048c37f82188bc7178c0078cca8bc701145c64039874200e2254c4a921bd096600782588bc306142a345df8fa2231a2e4d0170eda3eba188c5c90621173e8bb90688b930cb41958fe0862342041978fc282630ed40e58131075d06de0db8310832706dc0c981f28b7b003c3c445b9808a50c22dac00f0f120b160b7800f042e1f841f385b504aa262c1d08897006e085c16283c713461c2c38390cb258d0b1600790ad07920ef416286408b6b003c1f383a1112e00dc3f08045010a365c6878a768a8b235c109854483c3078408f81d502d116ae6bf87e08b4f1f4430745a58b4a3efc18e90648b4b0cac7e545a1843e297227ac50909ea08e464d45299c3e14a22cdc4270dcd01061db8b7d0081166676c90a702723d1213fc58f28be09fa2bfc42725890376059803101b915e62448b70885700ec21545678aba4de2084c5a30712011423b4107820e001c08445658e921d3c0fb45638672246a2b0c79f0b8d15662c191568aaf062c26145558aaa080435045558bca2d6a1f1c19b07c5154e052940a8a9f0bfc9b7454d83720ef22a5c77709aa06ca273c4e71715063e260818e819b03348ac45498e720f2a2a3c0db0ba618b46e583ed0c2d15166d68c650af1150600388668a7f191c32490e88a7314e4839831f20c914e6196831b218d095e19382568683011453b40e7876e0ea41838b7d01cd0a16369862083e308fc2c981f0831f174c06d88ff050a05f445f818e816f0d0405b452d868e13ea295c21f0f890aae05582aa8a53025401641a3839a0582029c51900a603549ad405384ea147428c91d127e2211c007852901aa146405580a9053a14b42da852b0a1232540d180531b2914b627a852b8a56377c1928e508a570c9c1978dd68a53155c131851d0585006600c8b3b008a2b42293c4d509c229e2292ca1509f5148e31f8ad68a2f0cd4a654513869e284c27d450b8a3e05cc244450989ea2de227fc019193113ee00784f518ed12f625e929e826304c410844f5808a2dd2276c5cb2801126e23c849a826318bc09844e786aa123a271c0432aa112de13284b689b70d9429344d784d21cc40fb43d1801e0f4219dc36706750f4e00783d2853713c4093829a899f01145c844a9878642ea242c3ed090906be0d783a11c86557220ac67310e90a6e37884b28017002c3128e76826318ac311829a805700ac7988f8302624292033c06701790cc620a83311dda04f47b24331826e0cc21ebcc6920223dac0998eac826b04d400584a907ae3a22265c04527f9121e09a800907ae121c744443986d20aba09ac135087113263a68516896712d4259855b279d)) (q (ReplayFast.packedGroup 6 0x1b1a02bc1bf2029014e9ad918304c6007c02987490d2e07f2029c01f07e6002c02b865d2966460c9ad826304d6026421682750d361a5c14a81ab04660ddc1bc82d1059a07f40388053043e1ccc04992070201024e35a84ad015a024c01b40ad9d7a421c84a90d513ca3d0a049c5c30ad212b4373843480a7015c8c1869b0cba4d6c131869703560ddca59800b0b1a014c0498e38803f19749ad8263003e06ac04c9026803f1e8c32e91830016026400f856704c60de40b782d1043e1884281860706821a2413a86b4803f026402b935b23061974a59800b085a05bc1bb801f0b1a098c43a833b067251c2038c135006705841a0401fa6b6460c21f865100ae1974a59858d001609d4049400b8132015c029935b23061974a59800b085a1d24131837905a21e840fe8241083e007c20b8dfd1c4a4dbc0f6815d005a0a440638da50d05007e216874904c607f420f91f106f209043d182cd05a2007c7e490911e7602cc1098033052242a419285088067391476882ad210a07ac15b8679217d007e216874904c607f42c691f106f2090443a841f0f421e8c16682d102de02b414881db00e200cc00f40718bde1d942b940338be208ec93c85730682143c33c84a7045e0baa00fc58d23e21d240b787a30f4207f41bc8241015a21d421380cd0066007c00e834112021bbc27d8d77063a0342019c36b0f421e8c12384af1aaa008c019834104aa129c03881288067109c27781530d5204046c88de11b9a38cc01983b8819b0ef42d183211dbe43847a5816d211502b60f98d07055a06e40db84af297619f41de85a3006e438438390e28017002c06681d500ca4d6c02b865d2966460c2c6805304c605bc0568447023e06b40d587ab0b6e05a2056d35b04c6002c0b782d108c202b406681df032a47c402b826b013203c40d1834081e304ac12a83f509ea120c33f8ebc801703349ad819500ca015c32e94b3230616340298263013217ac926824906820b4400581e1035608cc3038491157e04d412580cb01e1002e04c826323064d6c8f88065019a077c1688379015a09241a0924d006e0bcc27d85eb03aa014c1f98e3904821ccc0c3859900160c7c09f81391e79061e193831909ce1a1c06d8f3e815b03340ef81d526b601948f880570cba52cc8c1858d00a6098c0c380ad0d361a5c1f987ab03fa11841bc82d106ee38e4399821f0c4200dc27d824904ae0d54273834128b21a1a0c3c0cd03be4d6c03280570cba460c029818702de11840be81ad268649420d6c37904c60ddc31081e1043e529c19d82bb2a51061e8f88e5d249a13ec124803706820fe472083271ca503369ad819500ca47c402b865d2966460c2c682630132033400d842102820a7c14881cd157e123425c81870f560de40b782cd06ee529c2a794a10c4200dca158e5d09f60d043548101035a0dfc17381e720120c7c80b41e7837e1c1c66a831f204106fe75881391e2d06b6387820e830f06542c6801b157e06ec0b7879f29020944375850e819b4d6c02b865d2966460c032805304c602641f180cd05a2075c0ca858d02ba031c065816f01e216dc3c5878d04661e7c20a841f290207943b38251206a143a078c7ab06ee0402066c26326b60f8c03291830b1a026489e856b05a203340ae80c7037d0336230913d26aa0184131878f0f161e443c682410a9a168c41980cd285614143108666819b1a4c1a04099805602ac34840698692277c1a7402b80564814025837906ce05bc52b8691296616342248443030e001424985970ea601a419a80a901e2026414b822d004206b4328833b0d065034066860b07ea1bec18a40cd840e14641bc81e7045224dc136879f2922033416943158c42410a0d6c21f035a0ef412783150de506b600282bd0b520bb41d98679046606b2034ca570d22061c0258367296600ac03494cc862b093c30583f480d302a419b879f0b1a165c00281ad00d20efc18a4069800a16340d68029092614643998069045a03341d943378ea636d40a341878d22012c1b394b314ae00ac0c387a300ca0da435a906f1fa60cac27d418786d216340c341c9942a072461a4187a8e21492015d20500961974029935b2306530ca59833704ea0a7435a816f005617ac2f681871c99024e049842c80570d04168802b02de00dc21a90d321ae42943cf87a30e0e10b486a92071b4910d61a0816f07f20fd43f88127049d0cde054918282773a8c62d813b1e15089622a85e3044a10d419b8eca886b10bc21a8ec8844b115438e85e28447088c11246db8fb21b6a38ed0b71d9a10c48584717834e0aa2113c48b16e108961128227041916e62dc86b08db71b4c01b46038dfe177c3018072808f011c346452794ba18821fac3f506810fe626684d90db6011434643f587ea0fe401b80450a4e0122364c4550d911c5618382088a9305f42a4471380ee0572387c1b9271e00b42d4809702b91c3688e85e289d713ac2f146f986b2118237bc24906811bce2d19030804f16940328026839b108470e8368803f108400f801d002207344c283688de33c9477794dd1e391bbe76a90a302723d022cac5950bc51bae21294c88bf307dc10885f88dcf0bb4175811507791b9648a8eb48dc74064821870b20911b6e26c84cd177d19d633a867109691b565ab854b808a186a042c037010a152a369c68f08c1) (q (ReplayFast.packedGroup 6 0x3a840598137053e0a543448e9f078e097452d805684bb1c840ae84ab05ce1a940e986930f5a0dbc15c413f9d5e3a8c7388137059a3a8475a815d01c21c8c01b870700ae12ac173869306de0b1c476886310b60c14923805b005a04f695e812882770e4c3d18eb28193057416d86931d46072c163836d1d4a0f0c16f8057019204ec74b8e7104260e7209dce9f0cd6097409b80e102ea24b40168eb304ee015415482a51d3a3aac3908517066a0bfc323832d07260f7c01b87270e6a1f342788285109504de0a4841f027604fc0b341358bea05d47f340498152059a023c11902c500060008047006e052480c83630d9a04d47fa8373009204dc81d86490862010c75a87e50546406a09bc40901d2108209ad01902920a8413b8eb5027e10c40b3903b01da1022000c0470592011c01b814920320d8c024800102ce10842f380a88003052480c8049006e0d8c392904905a203a47fa8135000202a47fe82e507ad04d620485e6809304fc09b813d1d6a10f47b940478dc60524023904b0e124062023c0d50292505c1f4870308c2021432586712962011c054811702c9011e27084cd09b2011c09a80488293410c032d011029210b4141827105a60bdc0b78065207237e46fd80d50f461e9c3cf904121fa18f40268fb120060a9a17bc1491fde0cf41418065207219241cc427182923fbc0329039110609c2141c1491fde019481c8271109645c40b78037078e0bcc815846105ee0a8c14c8ead1ff6017c14142f782de00dc032903d05ee1a3c0544065829210b40328375892a0b4a032c435240a3ab4032864f085a05247f782d3072e014419988510812148444491a503e6410c3d1839520820dd4323874504d21c9c0fe4435885a05247f7903d0c860b4c1998655092a0144204806504de21448d280992416410c0f0852102923fbc81e864306f21e8c15b9041039a1d1439381f688470dbc163406582923fbc196832b208201947d842f7a07a3ab43649038829310b480382f705a23c4c198842301660b9c17282a120623fec81e836f02910bde81f82d1202210b48038f13084602cc150829d089e40f4815917b078e21a417b442d859a109e1678fef1e260cc421186c505ae109c81f8ffb109619ac8de442780762cbc30f903d06460a8c815433d865a0c6c1959041203e0cf47d8442398b6059a210c167015202742044375a00e0dd480f441f9ce23a8c0b3813d1d5904ee09d816687af0f5c0b241e382ea078c19a8d7c882f2e5c1bf82c6882b107412482ac88171b5c9a8410f821e3d1a15bc2b701320aea1f1c59107c5101e87e863c880b02a42f44401843e033a1fec5d90b4d09ce3e8812f252d0166a2f819f12820bf413980588697107412484b4821b0434088822c8137090c08a80e902b9023e047809b037204541a5410b82160d2a1fdc1b907e507be2ca80a703dd0fd61e981b9022a08c21f9c3bb022a08da1f3c41d09690f8e078860a87bb048c08c86ca87b70a1c01681db26c90ee60198167022a094a1d8c2bb1c2a0ab21d4d18900163f9a1d3c41d096104ae095846a80d704ac03543418256143a094c12b02510956095825484b304ac12c424f8256093a0b3c1670681058e0b1834082cb05941a0424b84960d02124c24906810e8e1d38340815302a41a040a7814e0d02076c0ed06810e0627e834086fb13cc1a0414d829a0d020a9c153068105660ac83408297052c1a0433b8a0e0d020a8c1510681056e0ad834082af055c1a0409d813a0d0208cc1190681045608a83408487090c1a0409181220d02088c1110681044e0898340822f045c1a0410b82160d02072c0e5068103a6074834082ab05541a0408f811e0d0211dc23b0681026e04d8340821b04341a0414f829e0d02042c08507e90ce62da8460846b135411a433789a6151a192c5cb097901f65be807c81bf15f406f43218a9e2cf218fc6430a7d0c6637e9034862b109c20242f9884e102a161c427080d0aee22c85e2856f11442f142ad88a6178a139c4010bc509b622385e284d711242f1426387f6178a128c3fd0bc5092e27c85e2849313bc2f142418896178a117c4410bc5083e21f85e2815302a42f141f38d2e178a0f6c6990bc507ae22685e283cf11142f14097812e178a050c0a10bc507862c685e283b710842f141cd883e178a0e2c687008a2e3a0dfc62f008a2b120dbc63f008a2b3a0d6c4cf0c71068e1ee862a832b0f9c35041878d3a01144cc41798d4e01144b6415f82be1aaa075c0eb0c3905b634f8045133905861d182f8826b00bc1be4089898a0222067c265019d04ce2119192825f09cc160412d83960e1a06ec3c71e8e3b6c06e9096803f007c055c16f006d007e23085f3015a007c05583b71a8207145be81fc8157007c2f987030c4236d200fc12d008a1ac438185f30c4200a447e88f3118223c445e85810b9a189435092770c5e163c2ee879101aa36fc3d581cb0d0e1ce421b84d528464ee43b8839b0762178c1a88685075a02ac00f82c2825b17cc47e88f1117a17340228797076e189493b862f0b1e0ea40e5838102f210dc6ee80d5115a47a434383e907d64a7c31c411f8bc64dd41a040f18bc6140c1a040d188221a3c3fb40cd8a02178a056c04507b61b52052c0a50681024e27b85e280a704b4029813302723bda029ce79025e3a2a005c0530016) (ReplayFast.packedGroup 6 0x416c7c483971096203408280b9211e072c2d183bd2155039e436886922ea203430f8f7b020a02e482981cb0b460ef483840cb81ce0b1a056c01f011e01143e8878b2402186c00f816f09864a5c39c811d11aa458ca0d839b00520a6a023c01f008e0df40d6801f008a032c05686dd0fa24a5c353812e815b032c00f804701e202b422f833b006e118425c808f008a03440b886b681a31b5c06840cb803e011c07880ad067600dc1c081c30e32037c25140ad803e011c1c0807c8137007c23080450b261b7409e407d808a1a1a034c3b700f9011e06a801f078a01142ec83fd015a505ca9f83e30c1600dc23084c30db615d4034804702c6059c07c807705661b84346863f030a371a034c01f0bb2182c2ba941707c61b6c1e280ad0986118401b83fd2a7e035407e808f008a034c07486290eba16ac39c80d3011e0114168806906a247bc4998831117a36b4345838d03f601e2047c01f0196049c19d8381025a026c07e84c30bb2007c121833b006e03c4230868f07020114047855f0b2618041f982310d62171491d85aa811f007c1218df3058e0cec01b80f108c20df41c08045232218d404781c50242190438c862a8243080402281210c71023e00f833b006e0df407883810486011404782790b7e05f41a889390d1a04f604486948137162c2ea948706ba03c41c084090f96026a096c0cb0229049e065801f048617640b783fd0c16156c2af81150a5e08c49c785c302ca058c25880e90c6a024401640f58486182c2d78117096215bc1af40cb81aa071409380cb003e03d40be9033094503d605580f509b2007c09683eb06ba049c06584a2825b036c2e9801f008a0d6c1638201246a20ec462842908fa04b431c412781aa071409e80db015613642e8801f01ea164406a804506b60b1c10080791076231449185370c72049c275841d056e380c25a413d819604e6022862e825b1174093870c81eb03d406a80cb008a128c0e285e10c5d03d607a873901aa007c2c585d5233235fc0cf80f381e6007a07ac35b058e035407a812d01aa03f406580ab008a1d4423084a308ee1a3c09c83030d7d04e600f80450fa21afa096c0cb01aa03f4055801f008a4a5c36984610d7e128a07ac0df003d03ce1b0840881bf1d4c81983671afe067c20440cf850e443c106866d07b5032e06a81b9003e08fc9c780cb002e099c31e83b2812f025c01640cb83e2007a012c025002e18f407040c383960b1a056c7d90676505a00fc045096602b400f816b1a8209a40658b8703f9007e163838f008a189400f803181aa071200fc0ad0062037c00f910711e244e40618045047215542bb85d104ea0de4636807f0b2a179407782af032607b4704821f019e05f40cc890d07664a8c07240df86ca00c2061c045030102b60b7804508c2037c358801f0186441c47988c10aee00c401b80ad0e721d2c3b8802904ea07f414682aa815b030c06f80ad0c4203540e28037008a11843588791003e441c47888bd11de3b4c11c83d308da0f440c6812d06f20d9c1cd830703ee03cc30a86ad0f6a1b5c707863b01b6046409940f389aa007c88388ef1196458c2e8804503f62a94a4686a101f2102c09981ac815b030c1638195003e17449dd80ac81bf16f4065c01f220e23c489c8188803f007c018c031037d007e00f80c3808a12ca045c35b058d007e022808b058e007c1ec408b811605bc261408b808a47c41c78624806305bc2de8e9911e220c40e1823904a617340228031058e155406580c301160852061c5dd071e00dc74c88f3238e22d42e6804502fa118406181e123321d4c31240cb8b7a3a644788831038608e412984a3030a01e4045c0d3015a173430281c701f21c4a018c5bd038608e4129816f006e035400f836b08c2128c042808b072a222c444880b10de02b44c781851d3223cc8e385cd008a181406f937f10f2071c17a8031046a4a6a064c38f058d031e1f481488177077c12c406d89ba18da02dc1cd0575015e028827c801f003c0658136801f01b402b80f30166016c09b800f01ea0b3406381391e123c1c05d866b0c4221743d680d511d220541a0400f80b603d401b806d00ae03cc05987d104ea03543d182cd0016003c063813905e603247848f071e323c4414f825f0d4602ec33583df0c8a1a2442c832711c213fc39d862281971c8c07a40c79ffe3fdc4f28f0a80db02cc09b815d01c212ac38d827504ee0b3407a82e70d2604fc065806d0b2203541a0406d85ce1c6c35284ab018e0e0c03681d30e0219ec22b40cb8916002a063c417058e031c1b78de6818f12ac12e80c7004604f2063cb6d0e3612ac189802d0e6a031c065841b0b8e17641a0425d803a0c3209fc15d0e3612ac06a812a80db1eec3df807d00da0e12079c15d05ca03d40ae80b3052a016c09b805705ae195c391803704ea09dc0648fff02ba01bc07082e1051a1a4c07984228277122c20440c982721c1c78a40b382ba0b4c16b815d05a60b7c02b80b31fee3f9402d80f50d760e4c3d190168167057416982df00ae016c09c8f051e0e03d405d8859109a0e4c3d18f1880b702cc169813f1d3e057416f80570cd63a7407a813b109645c4144805b019104fe0ae82b101673a8c738815d04ea09dc1668ea101660974757813f1d3e0b9414880570d121c1c2278c630fd909767388ea3059a)))) (q (q (ReplayFast.packedGroup 6 0x1e8c004801f00c21d241c782c70f2203dc0e585d50b16146401485eb118e07f409581cd086e03cc7978f5d056a218c42d80210d52171c105837b005e3d04740831b01fa0bf479440fd8416007c2c58519005217ac1238d6b03763cb4339845b1eb500860118d55004103de00f80610baa162c28c85eb28be101a079c01f0baa146401485eb0cf20b9c0ec914d04fe129a06cc061003e244c6bf819b03be002c1c782c70f2245a406c86070651039e0668703003e01842ea858b0a3217ac1e2812b01ce244c6bf80990016083c079857306420ea2079c1d70351039e030801f0f46520206cc01f00c2175428c85eb080d033600f80610baa028437b83e306ce1e8c04dc9131afe066c204407b803e01842ea858b001251bc0d0857f0dd90186030807a812f0114312407b808a0024312406180f2130c030821300f2011403d80db0d0d01ee230873f00f6492c89c893311ba1fe439f922d037d01ee00f85d9006e011404d4061803e176403c80370012011403084610986155c39f807b012e069404dc5930dee182c1f1837d2542026c3464097808a3c047e3833305a20bd47ea86091f8101ee03c84c3006e118439f80450d0e136403d4061871e0b1c03c84c3003e1764004809706f20d9c3d182d100c202840d280cc80c3025c16887a306ce0de40048061019b41a43ab84d6812f025c3d1818b003e176400480a1034a3c0a050c6f70c19025e022809706b61a2c0fd80d908c1025e03c803709b21ce4230807b831615ec1f7828e80f3167c00f40618012367c026863c80130354004402b86ca00aa017c0a1012d00ae2f28586801300ac03c8009004a007c01785910bd6179413a80ef055e064c33b81ed00c201ec1bc81f70a3a132404783b103b600b415e82d3018a03042ec80b38466171a047c4db0e620f3a03dc02f00f209d401585e5055e07b407786770012009400f85ff0c0e0de40fb802f00f209d401585e5055e03bc33b8009004a18c414983cd028d01860f685e501de19dc2c8819304ea17ac14087e70282018405981f5005a0ec4060837909d607dc3c685d9292100ae03c802f00560024047801f008a093c307863300f618fc47f81ff098209d40be807702920de41a78347019a1cc41264079805601141b2862e805f007c017835d003e00bc004808f00f2067412783c5033e122c0794079805e40cc00f402f82de1184047802b008a00bc30780370c2e002406a868b2542152419b402f81aa0114343802f08c200240fd816f006e130c95085490c59011e06a8024805f04e4015c0090386011c03c85e1094600ac0fd8009011e070c127801f0baa011c03c85e109a6052404180f7005e00dc2308511107248d40be9032805f007c022802f01ce196a07bc4750012023c00f8045093207fc095861701cf1c8ca404079808e01e4004880f005501ee01784eb006e13640a44079803e1644004808f0386093c03c84eb035901e61f0801e808f002404781c3049e011c00f848f0389011e2308009003e011402380ff00f200dc017807a80f300240e1808f049e137c0a48461008e03fc00f81ad09ca0712023c08f008a0354345400981aa071400f80e701e201e449b800901f900ae04786d48013174c00f80e701e201e42c880d50012011c37b80f702061b5c3a98d7f07d600ac25f845f08f624d445e840f123e2cd415d4103801212fc22f85d300f2007c07380f101aa011c37b808f0d6e03ac0fd8753206635fc0be810d07d600ac01980d32646085207ec7d9006d01e600f80470dee0114317808f008a186c00f80470dee128c07380f10b22231c3ec8037001200c425f845f01ee145406a80fd03f609d408181cb077e0eb406988c9107a01e2081c2c702c2065207bc01f01ce0206078808081cf09d406a801f008e039c0aa815b0122027407082d3057a040c52b80f70012035400f80470dee011425184850d0d03de1df80e101aa002400f80470dee023c25182730b460ef407b41038b161754a43822d08121bb2073c27501aa007c081858b0baa521c08280e501d2039c204894d1809041600f827501aa038416982bd01ce067c81941038012104406a801f008e1bdc022816f08c2128c01b84bb0d1e15140e240f7803e01143ec81c5097603da073c0e708121bb44a693b10459039e2ea858b0eaa1934a04827a81bf0edc16340ad877e0b1a040c5910bbd002600f80470dee0114004808f02e2183a004c01f008e1bdc0478045015a00240d6837d01021aac08c80d501be039405cc5d50b16517c3a990331afe09ec0cb80b706f21bf416780b905160ba206fc11906fa00cc3a980991afd0206022846101021a8205cc75301aa072c1b381fd005617e43cc85f705c61432040c01f0ea635fc1be858b008e1bdc02292d3058e03541b3802b01be107415d81810232072c25886750b861c540fe407b8d821a32004c1ad003e00bc1be80ad008e002403b809d02aa02a403d85d708d2125c1b882f880f700dc04782c3077e01ec05c85a3010102e600f80450db21a2c0c283ed1b8e1b6c8734081836a130a03dc04509a21a2c67581b30205002600f802f006e04641be8045006603b4074808100f6039c00440818b2210741d8407b803e0df408c803301da00bc01b80ad008a01ec04080b901cf134434340b984ea046400f837d011e0c5c02280e705ea) (q (ReplayFast.packedGroup 6 0xb8416a80bb05a60dd4028840907ce01ac10380c501660b5405d85f1020102ce132828d046501ae028837904ca07dc28e85f1005a11cc102806b019e14cc05940cf88120784049d4b3233101ae29a874d0215014e00b865500160de4132828d03ee046c035873101260144025805281270a2c132800b005a04c45e8859b019d01ae08d828d002e1954005837904ca07dc02b83af00d6024c0258297121a144a049c00b002e19541bc8265051a07dc02b806b02360a2c04980cf02620144029c2d305ae014c019413184ca0cfc11181308237046c15e82ee82630994187811505ae18f416940cf84ca002c1ba8251057a0b5c0674093875e195400580930532144c02a890d08120af41ba4093875e19541bc8265051a07dc28e85f101260c3400a820509121022049c00b055e005c32a8365066a0354204831500a2244c0708259077101ae14585f104ca195429c873709f615742b8856d04b60d2414c8055052e0b2c15d850b0811015e132865504650096132865506f20e6c02b828d004a039c10883ae80af0a341cd82650caa002c1bc81f7004a0a2c2d181cb06fe0844185805705a5009610f821c803f030431e4017804a14641138017003e1474136826b00161da40fe40258caa009400f806b01e213ac04985eb04da09ac005876924160de4154843904661764149813122d2181c070402b8a321582012c06b003e03c427580930bd609b4135800b0ed20de415482af004a00ac32a84fb03ee1764119851d02620b4c07081cb05aa0424303823f03be168c0d885a48263014431e80c1292104be191832d1f2904b618b81c9142501be29885330a2501ae00f826d04d6002c0379325001601bc15f801f04da09ac154806b0caa0426133840080d701bc00f826b04da002c15482d5039601ac08482cf00a501be035801f04da09ac005848b00de1c6c1a085ed0dfa482c16980bb0caa014428c94b3025902ee19982d280df002c245806b003e09b4107826b05a61954028806f12ee0abc31e802311a20d0439189450176095412c8131005604e2037c00b00dd04b6119840680df1234169406b80de196400f824b001609ac035826d055204b48d4920b025e1a9433e8564825f007c035826d00de0e8c3d193af006d01be00f826b001609b4154806b00de04b602880e080df002c00f826b04da0aa4905806b025e05740728463001604b4037834d003e09ac13680050552482c0f3851f061205dc0b483790caa07da097c48d01c101be096801f04d609b400582a900aa04bc246806f05a602f40cb8226825f007c135806b00aa002c136812d0552482c125815d01ca04bc0cb8b70825f0154231412d803e09ac005826d055e0aa403583a3041e13ec07085f509f63f9c199805126961fcca3282ff03ca0ddc6df40e1834e0b4a035c00b02b2007c1d1806b0caa0b4c1bc80e104da09ac310821f05520b6416a852680d7002c00f826b04da05640a980e105a60aa416c82c103960b54096401f8016007c09d806b02b2056c0a9848b05a6038432a812f062a01540e581330e421c8c15482d5048a04b6084812c826705640978055002a195418a80e102a6056c6c4813f1b7e07f409985c1240204e209fc7a30c4214ec1ee406b891604fc00f806b06c60c5209fc01f025e100c09ec16f00d504ee09d813f001604bc028804b027904ee09d812e827f002c097805105a504f639087168277012c028801f0916057403581191b1104e627d85cf062104be32a813a825b41d47a58f9921c23b7c05880f6803f002c245865508120c5400a805100aa0b4c48990330f4613ec00f9068824f196406a8408824307cc02d411d848e0822087c02f0771042e10281bd02f6443c1da933880cb094c0324071823201c2005c0d50015006e00d810a821b1ef41de400184a6000206ec5950b22094a004c00901b904160048d808207002421540ff8012148a07ec009082503de004846481e700241c840e780120e22046c0090119036e004943281b3002433740d380120642001c009000503360048b92819300245e4409b80122f4a04bc00917ad020e134826716fa0b1c041836f06da424a041c26904ce2df41f882c680fb121c019407b83be54fa036c4c700d901e6004839c80c30e2c06140458c0e003a017c259001d008600482c707120e2c9788626803f072c8bb400981aa01f40048097004200bc1c782c70f22007c03085d50b16002401481cb05a60bf400586ed178206840ba84ae805f00bc01085d3003e01842ea858b001200a4a2f838f058e1e441b3804507c601ec204801d0dda072c3f984ae808b007c0698045048618bc230818306ae16242a581fb105a4982017c02f01ee1e44064402f804200bc0418079006e136406d8021003e01840048461078a13ac1c782c701360d5c1b4810e8137018400f80450c7e0d6c0c7860e810701e401b84d901b60084230868f005e06fc230801f06ae020c0878e7105463c52017c24f071e022a010c01f0cc6018400f8021005e0df437b83c4805f008406d84d9005e0d9c3d18061003e036404d84eb078900be26c80db0042007c030802908c219842c585190bd601148f988c706c236fc06c84eb03561ce42c2802f0d620e3c3b882c712661e4445e80f708fe3d6c1f5867303aa1bb2017c029047a0b02010c703019a0fe406d80e701b2) (ReplayFast.packedGroup 6 0x4a5c3e886530081039e007816508c204441ac85890106039c1e4889b118204962dc8e3a810717643e881a70736020c14d41119b92003c088817904e6068a088c16508c204ac340402380461ec206dc27501b5003e007846081b700c403f80cc801f16f409d92c711ea248c088800f04b2059406d8685026e17942f480050da204e2088c13d02221074007801704b216542f284570d0a05942de813b08c2036e2c08198801f16f409d8149027a036c088841d02ca17940929019001e01a400a86ff1c0e02343f382770cca13ea0b4c6d10dfe13a40ca410183c2159445640db8b7a04ec0a4811102ca406406d812300d1036e0df85bd0276052409e811102ca05a447991c70df2160c20e8149002e402c334839b0daa036c10c87c903a2030c37f810100ee0bac2ae829908ad035620e81b0803f035400f412981aa3f32055c129015504f606a813c823b02ac06a811c823702ac06a811a822302ac06a811081a3034405541b381aa0c520d8c0d5056d043e08780aa835303541d841a78cbe02aa0d2c0d51c29021606a80850155068605580d507d1067e06a855281ff03fc055419d89da02aa0cdc0d503d106661ea80aa8147028c05541978a8602aa044c089015506461ff80aa81af035c05540cf819e02aa0c7c8cd0155063668780aa8317361c0554189916e02aa0c2c8250155060e37480aa830354dc055417ba54202aa060c0c1015505de93680aa817f02fc0554173925602aa05ec0bd015505c672b80aa82df4aac055416b8e0e02aa0b4d1010155059617980aa82c312fc055415589a202aa0a3c70b0155050e38280aa82831354055413f89b202aa09dc4e1015504e638880aa826f1a3c055406980d202aa09ac0ab09b200c2099cfa5045612a2011c7830115005606a8023002a18f200ec5c3003900ae053802a826303544f8412b899601e203ec2cf05be01f2017c02f058d04a63818526823b1c0c6c4411b8e0604aa088c7030681043e38194b0810b1c0c042410d8a520b1a020c041058d042e0a182c6820347a416340ed886e0b1a073c36b01cd03866f282c681af1c0c5a940cf8e061aca063c36b061903063818634817f1c0c12640bd8e06452205bd1bf058d02ce3c882c681331e5c1634093870a0b1a036c387058d01a6381862080cf0dac1de404b9d123e1c2198f8a809316a41ed402f839600ba01bc0e1055100be03483b728b500ae1298048804f165405382ac80431644156401d884a044c25840118006353c40440058caa0de40138bcd0b4200140058655004e0bac5e682f1075600ac025801d004200440058017059e043c01b801500aa136c0174011802e19540138bcd000a0eac015800b06f20bac178804b003a00842f580370022005402a80d5062a090411781f303ee146c1f0802f01de096c2b98229038100be27d830d0e5d00861bc8021002e035418a82410f46231a010c00b006e015406a831503e61b3426b862120d20a4c27d401d86f219540138bcd00560074010801500ce10240174067824e098a028c127005f07cc2b24021805600140058017004e0bac17883ab009600742308685057a00843d1893680431ce4152835105e22f34175877312623b4c01085a9017a02dc033811104c6095403640218a6a0144049802f0c26008427d40938772184c27d917701ce169200ec0050016005c01382eb179a0bc41d5802b00960a9415e801d0126244c2d882410b1e0264028810e813316a405e80b704a601b4088409380aa16a405e80b70222024c1e2806704c601b603681488127077c12740678b5202f408882550c7a003a00ec00b002e1954002802705d62f3417883ab0056012c15e801500ce0074204824101250076489801d0bb64664911855b01ae094c9618137025203b2033c01d045a05d427d80e70a71012e02581eb0546019c0938479093613ea015c0050016009415440278056001401280b3092a00940598051002e009c1768115017e18f201bc0d5235100ae00280170caa002c01b80bb05b600ac02582f9235217940548495049e0cc2015c00b01760b6c0e58017055202cc1528fcd00a203b417c802b0132123a059c0170016009c1694037800a005c0058025054a00dc1ba81cb05b601f4076802b078a026604c824e806f002c0128017004e00da04cc2c700a70d9403740378552195416982ed00a202fc204863d0d9a052c08c8037078a031a013c2cf05b601f2012c0d50131001600b800b004a001416a83750132002c00b8025000a014c17080170016009416a8379051a0a2c00b865500160dd420483e7017614641698265004e030407280c5005617ac2ea893729220984086402b84aa0f5a013c65504ca07dc1ba840907ce02ec169802d004e16b42b7802b01660c2c08e40b3816616cc2b2900281670b1c0fb817b061201be27d8057871601e2015c17502e614d410491ab0779009e13281f701760dd420482990d9a01bc6df856506ee00ac289820b14f50096028804b05a60b5c03e400580a6009432a800b06f20a3402b8005059e195413281f706ea0bbc05f84b70c7a052c20b84d7061204d427d400580160de4132828d03ee1474145801705a60af40e582d700fa0a5c0598a7b121a009c00282210af1009e27d80d5004d02ce28984d70b4a14b2035c0a90065014e01280170caa002c146828b00a6))) (q (ReplayFast.packedGroup 6 0x1184066818509f5001602d8005005601aa002c00500b600ac018815506ce0b4c0018033004a0184878907b1ea63e843d1831f0099018633a810e80bf0d14051402b80b60462002c00b000a016c038803100f2118409b815505420a7485b83c721a50016015805b042e0374002402b8062016c10b816702920554015859107c1017608992da80b7003c03c4059814e4d5202ac19d0061013e01881410291012e0aa8148808f4ab43b181fc808b026406180df012501062ca85e5007f0aec00b8456807b045c01e85c306fa4e2c07a403d86fa045c1d280f4807704740a440378b2a06a200fd29707fa01cc39c84b90da205da00dc7830145004e00981b900350046324804c801b0b348374007837208ec05b400581521052001c0c3000e00dc3218005000601340b582cf00821e8c7ac8f5d002e3d4416c8043003e3cb2003c00d006e0cb4003400d806e190c001804d059e001c18b832b06363c0479f8175018d001e1678003000a00dc3218041020a09bc425884d22e221aca6e8007001a0b7416c8f2a801b0f0c17a40078c8609bc4298803020a05ac7aa80171e9e010c003815b01c639fa003c16b1e2d000e0038003006e02a409b815b02a2190c7b987a30152056c0a8800d06560c6c196812f1ec2078c7c8400d8f463dc400b8f69059e3bb4008826e800f000c00b8005006e05ac167800d007a001c01d84330602212c8b882d908b63e0201dc003000e0b3c00680170d0a0f943d18137006e190c7378e8d1d262cbc196801190a200448d283ed0e8d001e167800502d600dc0018017001a00f432182d9007e39bc743803b0206001c30c403f8c860c0401a885310060054043805f1de100f63428e911f3a3e9c77d854101ed003616782cd0d0a0162001c005006e190c0b58041000600f4597803b10a6200c006801500fa3b92006c00502d60104006807d09490036002803702d600f45978851104e190c081800d0076010432a813103660154290807d1fb20cac069403d859e010403e8f54800700dc16782cd0082099c01280910152027402381370c863be47d28f9b165e040c3d1885110a602bc003800d016a3e8c8d2880b005a00fc19680031ebe22e40ba87430e563e3a01bc037004a00140b582cf059a0104022907d1e4641dc16c904f009600f47bd404b80820b340228037008f053c2134045806e00140b582cd02b63fc401b815b004a0b347f682d9006e056c00282cf059a01147f1803d1e090116166803702b605447b14037800a05ac1668037008e005c022843a808f00140b582cd0082011a01bc00502d60b340208037008f01f483e4037800a05ac16782cd0d0a005c01b804705b2012c7428ebb1ce63adc01ec03d14c60362025c68512ea012c7778f7505f63de2025ca550ffa1ffc8b8880701b21bc2023c16b20f23afc7be8f27007a29549a480d8806f0b340a982a905ca3fc2002c2cf059a0104342800520b6011c0258153006d012e00b90591d7210cc78f8f7701e620244009318808f0014166804120b6056c7f24005859e00140208f37008e39d40ad8f0a808f001416780411e6e005c79a843310ce017477981531e15001634280470096089403e80048097013c00b80b100963e1c0a9900e809702c40038685008e005c02d84330096054c751405b859e0b344338e8900b3054c38b40478076010402780070162186402c8151008d01667c482d72105013e3218102809b02c4081404782b63d92020c14700820b341678047004a42d479a9059026a190c02681051f0e053c807404d865a1e8c8594047859e0b340a38143097204d403e8f3920ba3b3c07b80070c2101163428ae8808304d421784b90d0a0fac202401f80c6186200ac3c10205003e020801f09f6003c2ec8031027e00540b280470f4611841aa804d0b72011402780cd1afe244c00b807a809f1cfc9f7832b20bd01160b2800f003e13ec00a8031027e011c3d1846106aa0134005829f053a0b440228224809b073c12b90a700160cbc6bf85631f89011e2c988c7002e47cc23083551caa49440ef832f063a1bb402690c122c2428a020c01f09f600a40078031027e05943e8829b058211841cd86d106aa04e4736818c803f003c00a859306ca09d4023801f252e1f442ef82c10e961d441bc823d017e046c2f2401f808e09d400a8365001e01042ec85930bd6013c0c982af054a19dc9d8802d057a0b4c1b381fd003e031411991ea809f011c00a846123e200c40b285e5026e16141bc804f0e720a4c0bd809b0eba065c3b880c912620c647698db70219013e00a8095008e003c13a8365008217642c985eb02ca0f2c23c81dd005a47cc15e82d30f3e37a487e404184ee005404f8379008213ec1b284db011e02fa020c27702ca0104026c04d06560cb47e487a31f8d013683087a3009d010613b804d00c20b4a00ac1bf00821a1409a800f0bd6059423083590b1204dc2c885d90106039c056801500b21d4c6bf8017004a05240d8805b049e076c05d80eb093e042a05dc519044602f40024015801e1184073816506b216240418015093e0652056c59109d6035200ac165001e1184020813704ea1644061808b015a02ec127801523e6403c7f295770f4617241fb40e782ca003c2308359026a0da472a404188c2003c09a80e7037e01042dc84610b120d640b281708083) (q (ReplayFast.packedGroup 6 0x84009806900ae016c00290d7002e4344817815b02a605648548f971e8e02c400484670019000602d8005000e002c009806908c213ec01e82750022026400180010292435c83f809f002a3ba415180a9026e43c200ac007002616e401e8035072e212c4288853101a22244018107072a2954031816f012d000e003801300d2118427d82750022026407e80170006023c7fa903b0c92138c4258851101a22241ca8067022a14bc7b98107020a126478d811d0182039407481570091000e005800704ea004c2dc825302b20b4c01b800300c224c449d8ed311ee17f40118096802342ec80c9061002e054c0ac90b51f1a004479d401380b6001400985bd000e0eec06f809d0da9004e00380050026118401e801901561d642de8041270605bc34280a90029006600c85bd0da2020c37f81ac8033001c368800508c200f401280190b7a01049c18087035900662de800701521a14905800508c200f4003805511e222f447788cb00820094368816d030e06b4025806d012200c437a86fb009a154420c80b107d6040487f855902fe033200ac55d0ada00fa002c4b9000a0682009c78b002645ac08a83bb0eca1b3c0234013800e002c230803d04a600048179019002e1b1c1b4903b1fea0c5c90084e30c92010c0668853009e200c0548eb5002a295478d814d1ee5002e0e18007837e002c02d80070bb21bdc00c953f06fa06b402d86f70bb211841f1859300d5001e00986d500b6001a009c05b005e009c11d8033002618dc230806307f6025a009c05b047600cc29e80130372045ca77852f046e170c00280170a7a016c052815d01d200b4212805d00ea033c33e86e50c96043a019c1b900b608ec0198117273a53bc29785c3031223d4491802b00b61184052815d01d200ec368818a8077016c02e808c806700ac02d823b0075009e01786b9031223cc01386d900a601940be8739079601ba017c06f0daa016c2ca823b037201640f7834307f60fd2012c2490009002e0058045037e16f40d084610136016c052805511e244e445e88ef1196458c01786d1035a012c01284a101f200cc02b84fb23e20334020836504ea03bc2c3837900fe01f40f68108804b154424e8051004a086a017c041035a012c03680850aa203e4028802f018609dc03e4045801606fc04c85bd0082016c00282491b4623c489c88ef00f20464019805709f647c41b280da8067030c06f82ee804b07e4022400b80b6002c2c980a30049002e005801900b600cc1be80250dee11840d6806b81120652012c00b0056006401240338056006402d85d9000a182c37b802588c2068c0db804b01a1002e00c805b0bb2164405380f107c61bdc23081a301fe06dc3ae800f00f600cc025809300e222fc2ce8203081e02a406182ad001601f200cc05b0102016c2ec87d1014205e41bc878b06ce14ac3688461252e1ce4015806b03160064490858b0ea6009427d40a789d60012051c37d000901e60b48078813f04cc03c4009801201e204ec21900f100e601c807881370b1403c4099867201e2018c325006102560d7807880ff01fc01840938062064403c40918bf600c2047cc6700f1021e5128030810b4fa40184083938a00c203ec3ad006101ee274807880e745bc03c4071830600c2036d351006101ae0bd803080cb1b7c018406382e600c2030ce3b00f1017e4a3807880a74da401840519b0a01e2027c3ed0061013624080308097117c01840418b9600c201ec35900f100de1e1807880670584018402b82aa00c2010c35300f100761cf8078801f0e8403c400580f2003c0188021000a090c00e81550232118409b802b00d243c432580608057048c002c0050da9009e2ee858f23e213ec2308025806201e40aa835503010086018804b003b04641d385af0042047c0128163009e0072012c03102320e9c2d78021023e009403582cf004e09a429e810b02823842013c119074e11c4010802500d6066c168846d047611bc01386af0e6202fa013c07902320e9c012806b059e11b423785c30b820d2c036838b028a13ea012c02102320e9c2d7811f06961bfc034402182320e9c23784710b7616bc20e80050bda057c01283e30dee02b42c880a900d60084074800b0252014405c84fb06d204b2012c1190696107403586ff00d2009a00ec0050d7203a4072803d0a5e14f4016801d01f50016018800502aa009402d81490dee180c0ca846100f20e84095805f037d001603c8025000a016c20e859101520aec2ef88c7082a03a42ec8685034a11841f086f702960d2c36887a3200605f4015893b12a200cc09281a2806701e41d09526805701e42068d4b037d0096002805b042e009420e802b004f02a407480010b2a009c01b80410242193c01481aa8057107410b8461005606c402080dd010a0192015c05b0152118407480690f16107410b85ed03da07cc0158065029216540138037029652cc28c834b00521efc13f8572805700c402d80e90f16107410b85ed0282021429e82530296009c01b834b2966146413f87bf01ad0096018807902aa085c0128001217612a41e390d70672014c06f40258062016c00280e902aa085c032802b06ca118427d81850292033401286bd0bba049c487402b806205540a4803100b60014072821702aa01940a5819f05a20d9c03082ae804b00c435e83650a76) (ReplayFast.packedGroup 3 0x1032a000c36a800b000a0024230800700720254969805f02fa01dc27d8029024209d407081fc8003002c00080090bbd002e002800100b603c2004c0050b220002002c0090006001c0028461026e1d7403089311182063c361800f1c850016230802b026e00140ca8001000e000c01e87d1252e1ce43b9817712621b448b182c100e6057a004c05b01460002002c0010166030c0ca929701be032c07640038006000402d8007023e090c230803d026e007c0ca800300b600040038461007a047c045801d0035000e2ec8001800e002c000831706d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39040 : (runProg 6 (evenMask 217) (s39040,get4 s39040 0) p39040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h64 h78 h84 h87 h88 h91 h118 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s39040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R Z7321 u16 16),(R u1 Z3 1)⟩,⟨(R u45 Z628 45),(R (R Z4472 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1772,(R (R Z5250 u27 27) u91 91),Z1772,Z1772⟩,⟨Z2478,(R Z6284 u16 16),Z2478,Z2478⟩⟩,⟨⟨Z156,Z3585,(R Z7488 u64 64),Z156⟩,⟨Z934,Z4776,Z934,Z934⟩,⟨(R Z1967 u54 54),(R (R Z5593 u27 27) u91 91),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u113 Z2617 113),(R Z6730 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z315,Z3769,Z315,Z315⟩,⟨(R Z1278 u27 27),(R (R Z4963 u22 22) u124 124),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2092,(R (R Z5694 u27 27) u91 91),Z2092,Z2092⟩,⟨Z2834,Z6915,Z2834,Z2834⟩⟩,⟨⟨Z466,Z4082,Z466,Z466⟩,⟨(R Z1514 u94 94),(R Z5122 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2248 43),Z6000,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3119 45),Z7088,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3403,(R Z7348 u16 16),(R u65 Z27 65)⟩,⟨(R Z749 u16 16),(R (R Z4496 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),Z5272,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),(R Z6400 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3619,(R Z7633 u88 88),Z182⟩,⟨(R u84 Z1031 84),(R (R Z4843 u27 27) u91 91),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2018,Z5616,Z2018,Z2018⟩,⟨(R u49 Z2692 49),(R Z6766 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3828,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1317,(R (R Z5001 u27 27) u91 91),Z1317,Z1317⟩,⟨Z2155,(R Z5740 u124 124),Z2155,Z2155⟩,⟨(R u118 Z2878 118),Z6939,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4150 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1582,(R Z5140 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2307 45),(R Z6056 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R u118 Z3189 118) 126),Z7158,(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R Z7386 u16 16),(R u1 Z44 1)⟩,⟨Z811,Z4538,Z811,Z811⟩,⟨Z1866,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1866,Z1866⟩,⟨(R u49 Z2525 49),(R Z6484 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3672,(R (R Z7687 u64 64) u88 88),(R u65 Z225 65)⟩,⟨Z1076,Z4894,Z1076,Z1076⟩,⟨Z2053,(R (R Z5657 u27 27) u91 91),Z2053,Z2053⟩,⟨(R u126 (R u118 Z2774 118) 126),Z6800,(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨(R Z375 u16 16),Z3868,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1348,Z5023,Z1348,Z1348⟩,⟨(R u43 Z2211 43),Z5770,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2968 u62 62),(R Z6991 u64 64),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z559 u91 91),Z4214,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u30 Z1626 30),(R Z5166 u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2325 109),Z6140,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3246,Z7200,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3519,(R (R Z7433 u64 64) u88 88),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4680,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1898 45),(R Z5458 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2576 49),Z6664,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3719,(R Z7811 u64 64),(R Z271 u22 22)⟩,⟨(R u87 Z1191 87),Z4928,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2069,(R (R Z5675 u27 27) u91 91),Z2069,Z2069⟩,⟨(R Z2811 u23 23),Z6863,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4004 u27 27) u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u84 Z1450 84),(R Z5066 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2232 107),Z5828,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3011 43),Z7051,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z604,(R Z4352 u22 22),Z604,Z604⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5216 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2382,(R Z6232 u64 64),Z2382,Z2382⟩,⟨(R Z3315 u124 124),(R Z7292 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R (R Z7332 u16 16) u88 88),(R u1 Z9 1)⟩,⟨(R u109 Z660 109),(R (R Z4476 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1780,(R (R Z5254 u27 27) u91 91),Z1780,Z1780⟩,⟨Z2482,Z6300,Z2482,Z2482⟩⟩,⟨⟨(R Z165 u20 20),Z3602,(R Z7530 u64 64),(R Z165 u20 20)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z4809 u22 22),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u118 Z1975 118),Z5599,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2636,(R Z6736 u88 88),Z2636,Z2636⟩⟩,⟨⟨(R Z325 u23 23),Z3793,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1290,Z4987,Z1290,Z1290⟩,⟨Z2096,(R (R (R Z5699 u27 27) u91 91) u124 124),Z2096,Z2096⟩,⟨Z2850,(R Z6919 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z477,Z4100,Z477,Z477⟩,⟨Z1518,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1518,Z1518⟩,⟨(R u43 Z2252 43),Z6008,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3127 u62 62),(R Z7112 u88 88),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,(R Z7354 u16 16),(R u65 Z31 65)⟩,⟨Z755,(R (R Z4500 u27 27) u91 91),Z755,Z755⟩,⟨Z1840,Z5284,Z1840,Z1840⟩,⟨(R u113 Z2510 113),Z6424,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3637,(R (R Z7651 u64 64) u88 88),(R u84 Z186 84)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4848 u27 27) u91 91),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2026,Z5624,Z2026,Z2026⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6771 u16 16),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z348,Z3842,Z348,Z348⟩,⟨Z1322,Z5005,Z1322,Z1322⟩,⟨Z2177,Z5753,Z2177,Z2177⟩,⟨(R u49 Z2898 49),(R Z6945 u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4160 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u87 Z1600 87),(R (R Z5145 u78 78) u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2311 45),Z6080,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 (R u118 Z3201 118) 126),(R Z7166 u64 64),(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R (R Z7391 u16 16) u64 64),(R u65 Z64 65)⟩,⟨Z821,Z4558,Z821,Z821⟩,⟨Z1876,(R Z5438 u22 22),Z1876,Z1876⟩,⟨(R u49 Z2532 49),(R Z6532 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3679,(R Z7711 u64 64),(R u65 Z232 65)⟩,⟨Z1093,(R Z4911 u78 78),Z1093,Z1093⟩,⟨Z2057,(R (R Z5662 u27 27) u91 91),Z2057,Z2057⟩,⟨(R u126 (R u118 Z2778 118) 126),(R Z6822 u88 88),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨(R Z1355 u94 94),(R Z5033 u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2216 43),Z5778,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z2978 126),Z7010,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4230,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5172 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),Z6160,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3261,(R (R Z7237 u64 64) u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,(R Z7443 u64 64),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4700 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),(R Z5477 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2587 49),Z6684,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z3735,Z7825,Z285⟩,⟨(R (R u87 Z1195 87) u88 88),Z4932,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2079,(R (R Z5680 u27 27) u91 91),Z2079,Z2079⟩,⟨Z2818,(R Z6873 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z406,Z4036,Z406,Z406⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5070 u78 78) u124 124),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2236 107),Z5853,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3054,(R Z7061 u16 16),Z3054,Z3054⟩⟩,⟨⟨Z609,(R (R Z4422 u27 27) u91 91),Z609,Z609⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5235 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6246 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3320,(R Z7297 u16 16),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R (R Z7337 u16 16) u88 88),(R u65 Z19 65)⟩,⟨(R u30 Z679 30),(R (R Z4483 u27 27) u91 91),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u43 Z1789 43),Z5260,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2486,Z6340,Z2486,Z2486⟩⟩,⟨⟨(R u84 Z173 84),Z3609,(R (R Z7577 u64 64) u88 88),(R u84 Z173 84)⟩,⟨(R u84 Z1017 84),Z4829,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u118 Z1985 118),(R Z5605 u124 124),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R Z2650 u20 20),Z6745,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u87 Z332 87),Z3818,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1304 u91 91),(R (R Z4992 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2100,(R (R (R Z5706 u27 27) u91 91) u124 124),Z2100,Z2100⟩,⟨(R (R Z2864 u54 54) u64 64),(R Z6925 u16 16),(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨Z484,(R Z4122 u78 78),Z484,Z484⟩,⟨(R u30 Z1531 30),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2273 107),(R Z6028 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7126,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R Z7371 u16 16),(R u1 Z36 1)⟩,⟨Z772,(R (R (R Z4504 u27 27) u91 91) u124 124),Z772,Z772⟩,⟨Z1850,Z5294,Z1850,Z1850⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3652,(R Z7668 u88 88),(R u1 Z195 1)⟩,⟨Z1062,Z4860,Z1062,Z1062⟩,⟨Z2044,Z5642,Z2044,Z2044⟩,⟨(R u113 Z2720 113),(R Z6776 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,Z3858,Z357,Z357⟩,⟨Z1327,(R Z5009 u124 124),Z1327,Z1327⟩,⟨Z2198,Z5760,Z2198,Z2198⟩,⟨(R u113 Z2928 113),(R Z6972 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4186 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1607 87),(R (R Z5154 u78 78) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2316 109),(R Z6100 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u64 64),(R Z7182 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R Z7410 u64 64),(R u65 Z68 65)⟩,⟨(R Z825 u78 78),Z4586,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1884,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1884,Z1884⟩,⟨(R u113 Z2552 113),Z6562,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3686,(R Z7753 u64 64),Z244⟩,⟨(R u118 Z1140 118),(R Z4915 u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2061,(R (R Z5666 u27 27) u91 91),Z2061,Z2061⟩,⟨Z2787,(R (R Z6828 u64 64) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,⟨Z1413,(R Z5044 u124 124),Z1413,Z1413⟩,⟨(R u43 Z2223 43),(R Z5793 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2990 126),(R Z7021 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4250,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1670,(R (R Z5180 u78 78) u124 124),Z1670,Z1670⟩,⟨(R u45 Z2336 45),(R Z6172 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u126 Z3293 126),Z7255,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,Z7462,(R u65 Z127 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4736 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u109 Z1931 109),(R (R Z5500 u22 22) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),(R Z6715 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3759,(R Z7836 u64 64),(R Z295 u78 78)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4953 u22 22),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2083,(R (R (R Z5684 u27 27) u91 91) u124 124),Z2083,Z2083⟩,⟨(R u87 Z2823 87),Z6887,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4054,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1469 30),(R (R Z5093 u22 22) u78 78),(R u30 Z1469 30),(R u30 Z1469 30)⟩,⟨(R u107 Z2240 107),Z5956,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3073 u64 64),(R Z7066 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z614,(R Z4460 u124 124),Z614,Z614⟩,⟨Z1745,Z5240,Z1745,Z1745⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6256 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3327,(R Z7304 u16 16),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R (R (R Z7342 u16 16) u64 64) u88 88),(R u65 Z23 65)⟩,⟨Z741,(R (R Z4492 u27 27) u91 91),Z741,Z741⟩,⟨(R u43 Z1802 43),Z5267,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2495 49),Z6376,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3615,(R Z7611 u64 64),(R u84 Z177 84)⟩,⟨(R u84 Z1024 84),(R (R Z4839 u27 27) u91 91),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1996,Z5611,Z1996,Z1996⟩,⟨(R u84 Z2670 84),Z6758,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u87 Z336 87),Z3823,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 Z1308 30),(R (R Z4996 u27 27) u91 91),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5713,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u118 Z2868 118),(R Z6930 u16 16),(R u118 Z2868 118),(R u118 Z2868 118)⟩⟩,⟨⟨Z499,(R (R (R Z4141 u27 27) u78 78) u91 91),Z499,Z499⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u62 62),(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124),(R (R u30 (R Z1545 u22 22) 30) u62 62),(R (R u30 (R Z1545 u22 22) 30) u62 62)⟩,⟨(R u45 Z2299 45),(R Z6040 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3150 109),(R Z7151 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,(R Z7377 u16 16),(R u1 Z40 1)⟩,⟨Z776,(R (R Z4512 u27 27) u91 91),Z776,Z776⟩,⟨Z1859,(R Z5300 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2520 113),(R Z6466 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3665,(R Z7676 u88 88),(R u1 Z206 1)⟩,⟨(R Z1068 u23 23),Z4878,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2049,(R (R Z5653 u27 27) u91 91),Z2049,Z2049⟩,⟨(R u126 (R u118 Z2769 118) 126),(R Z6781 u88 88),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z365,Z3862,Z365,Z365⟩,⟨Z1341,Z5014,Z1341,Z1341⟩,⟨Z2203,Z5764,Z2203,Z2203⟩,⟨Z2946,(R Z6979 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4206 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1614,(R Z5160 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2321 109),Z6120,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3238,(R Z7190 u88 88),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z87,Z3500,(R Z7427 u88 88),Z87⟩,⟨(R Z829 u78 78),Z4645,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1888,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1888,Z1888⟩,⟨(R u113 Z2556 113),Z6612,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z258,Z3710,(R Z7762 u64 64),Z258⟩,⟨(R u87 Z1187 87),Z4924,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2065,(R (R Z5671 u27 27) u91 91),Z2065,Z2065⟩,⟨Z2801,Z6846,Z2801,Z2801⟩⟩,⟨⟨Z394,(R Z3991 u22 22),Z394,Z394⟩,⟨Z1432,(R Z5062 u78 78),Z1432,Z1432⟩,⟨(R u107 Z2227 107),Z5810,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,(R Z7026 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z596,(R (R (R Z4322 u22 22) u27 27) u91 91),Z596,Z596⟩,⟨(R Z1676 u88 88),(R Z5189 u78 78),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6204,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R u126 Z3304 126),Z7280,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z146,Z3561,Z7471,Z146⟩,⟨(R u84 Z922 84),(R Z4760 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1956,(R (R Z5589 u27 27) u91 91),Z1956,Z1956⟩,⟨(R u113 Z2612 113),Z6723,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z4959 u22 22),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2088,(R (R Z5689 u27 27) u91 91),Z2088,Z2088⟩,⟨Z2830,Z6895,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4074 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R Z5117 u78 78),Z1503,Z1503⟩,⟨(R u43 Z2244 43),Z5972,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3077 u64 64),Z7075,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z618,Z4468,Z618,Z618⟩,⟨Z1756,Z5246,Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6270 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3339,(R Z7312 u16 16),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R Z7324 u16 16),(R u1 Z4 1)⟩,⟨(R u45 Z634 45),(R (R Z4473 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1775,(R (R Z5251 u27 27) u91 91),Z1775,Z1775⟩,⟨Z2479,(R (R Z6289 u16 16) u64 64),Z2479,Z2479⟩⟩,⟨⟨Z159,Z3598,(R Z7506 u88 88),Z159⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z4800 u22 22),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R Z1968 u54 54),(R (R Z5594 u27 27) u91 91),(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨Z2626,(R Z6732 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z321 u23 23),Z3771,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1279,(R (R Z4979 u27 27) u91 91),Z1279,Z1279⟩,⟨Z2093,(R (R (R Z5695 u27 27) u91 91) u124 124),Z2093,Z2093⟩,⟨Z2840,(R Z6916 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,⟨(R Z1515 u94 94),(R Z5123 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2249 43),Z6005,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3121 45),(R Z7108 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R Z7350 u16 16),(R u65 Z28 65)⟩,⟨Z751,(R (R Z4497 u27 27) u91 91),Z751,Z751⟩,⟨(R u107 Z1827 107),Z5276,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),(R Z6404 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3620,(R (R Z7642 u64 64) u88 88),(R u84 Z183 84)⟩,⟨(R u84 Z1035 84),(R (R Z4844 u27 27) u91 91),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2020,Z5617,Z2020,Z2020⟩,⟨(R u49 Z2694 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z344,Z3829,Z344,Z344⟩,⟨(R u30 Z1318 30),Z5002,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2173,Z5742,Z2173,Z2173⟩,⟨(R u118 Z2880 118),Z6940,(R u118 Z2880 118),(R u118 Z2880 118)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4152 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1588,(R Z5142 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2308 45),Z6070,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R u118 Z3195 118) 126),Z7161,(R u126 (R u118 Z3195 118) 126),(R u126 (R u118 Z3195 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R (R Z7387 u16 16) u64 64),(R u1 Z45 1)⟩,⟨Z812,Z4540,Z812,Z812⟩,⟨Z1867,(R Z5432 u22 22),Z1867,Z1867⟩,⟨(R u49 Z2526 49),(R Z6488 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3674,Z7695,(R u65 Z226 65)⟩,⟨Z1077,(R Z4908 u78 78),Z1077,Z1077⟩,⟨Z2054,(R (R Z5658 u27 27) u91 91),Z2054,Z2054⟩,⟨(R u126 (R u118 Z2775 118) 126),Z6812,(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨(R Z377 u16 16),Z3870,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1349,Z5024,Z1349,Z1349⟩,⟨(R u43 Z2212 43),Z5773,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2970,Z6995,Z2970,Z2970⟩⟩,⟨⟨Z565,Z4221,Z565,Z565⟩,⟨(R u30 Z1627 30),(R Z5167 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2326 109),Z6144,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3252,(R Z7201 u64 64),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,Z7434,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4692,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1899 45),(R Z5460 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2578 49),(R Z6670 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3722,(R Z7816 u64 64),(R Z273 u22 22)⟩,⟨(R u87 Z1192 87),Z4929,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2076,(R (R Z5676 u27 27) u91 91),Z2076,Z2076⟩,⟨(R Z2813 u23 23),Z6869,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z403 u88 88),Z4006,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1451,(R Z5067 u78 78),Z1451,Z1451⟩,⟨(R u107 Z2233 107),(R Z5832 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),(R Z7053 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z605,(R Z4365 u22 22),Z605,Z605⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5218 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3317,(R Z7293 u16 16),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3378,(R (R Z7333 u16 16) u88 88),(R u1 Z11 1)⟩,⟨(R u109 Z663 109),(R (R Z4477 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1781,(R (R (R Z5255 u27 27) u91 91) u124 124),Z1781,Z1781⟩,⟨Z2483,(R Z6304 u88 88),Z2483,Z2483⟩⟩,⟨⟨(R Z166 u20 20),Z3603,(R Z7545 u64 64),(R Z166 u20 20)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z4826 u27 27) u91 91),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u118 Z1981 118),Z5601,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2639,Z6740,Z2639,Z2639⟩⟩,⟨⟨Z328,Z3794,Z328,Z328⟩,⟨Z1299,(R Z4988 u124 124),Z1299,Z1299⟩,⟨Z2097,(R (R Z5701 u27 27) u91 91),Z2097,Z2097⟩,⟨Z2859,(R (R Z6920 u16 16) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z478,Z4108,Z478,Z478⟩,⟨(R u30 Z1520 30),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2269 107),Z6012,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7113 u88 88),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R Z7356 u16 16),(R u65 Z32 65)⟩,⟨Z758,(R (R (R Z4501 u27 27) u91 91) u124 124),Z758,Z758⟩,⟨Z1841,Z5288,Z1841,Z1841⟩,⟨(R u113 Z2512 113),Z6428,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3639,(R Z7661 u88 88),(R u84 Z187 84)⟩,⟨(R u84 Z1039 84),Z4851,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2032,Z5628,Z2032,Z2032⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6772 u16 16),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,⟨(R u30 Z1324 30),Z5006,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2178,Z5754,Z2178,Z2178⟩,⟨(R u49 Z2902 49),Z6951,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z512,(R Z4162 u78 78),Z512,Z512⟩,⟨Z1601,(R Z5149 u78 78),Z1601,Z1601⟩,⟨(R u45 Z2312 45),Z6084,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R Z3207 u94 94) 126),(R Z7171 u64 64),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R (R Z7396 u16 16) u64 64),(R u65 Z65 65)⟩,⟨Z822,Z4568,Z822,Z822⟩,⟨Z1877,(R (R Z5440 u22 22) u124 124),Z1877,Z1877⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6540,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R Z7722 u64 64),(R u65 Z233 65)⟩,⟨Z1127,(R Z4912 u78 78),Z1127,Z1127⟩,⟨Z2058,(R (R Z5663 u27 27) u91 91),Z2058,Z2058⟩,⟨(R u118 Z2779 118),(R Z6823 u88 88),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z381,Z3882,Z381,Z381⟩,⟨(R Z1356 u94 94),Z5035,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2218 43),Z5782,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z2979 126),(R Z7015 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4232,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1657,(R Z5173 u78 78),Z1657,Z1657⟩,⟨(R u45 Z2331 45),Z6164,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3262,Z7240,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,Z7445,(R u65 Z118 65)⟩,⟨Z883,Z4708,Z883,Z883⟩,⟨(R u109 Z1924 109),(R Z5484 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),(R Z6685 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,Z3741,(R Z7826 u64 64),Z286⟩,⟨(R (R u87 Z1196 87) u88 88),Z4933,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2080,(R (R Z5681 u27 27) u91 91),Z2080,Z2080⟩,⟨Z2819,(R Z6877 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),Z4048,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1466,(R Z5072 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2237 107),(R Z5854 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3056,(R Z7062 u16 16),Z3056,Z3056⟩⟩,⟨⟨Z610,(R (R Z4423 u27 27) u91 91),Z610,Z610⟩,⟨Z1731,Z5236,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6248 u16 16) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3321,(R Z7299 u16 16),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,(R (R Z7338 u16 16) u88 88),(R u65 Z20 65)⟩,⟨(R u30 Z688 30),(R (R Z4484 u27 27) u91 91),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u43 Z1792 43),Z5263,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2490 49),(R Z6348 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z174,Z3610,(R Z7587 u64 64),Z174⟩,⟨(R u84 Z1018 84),Z4834,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u118 Z1986 118),Z5607,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R Z2651 u20 20),Z6746,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z333,Z3820,Z333,Z333⟩,⟨Z1305,(R (R Z4993 u27 27) u91 91),Z1305,Z1305⟩,⟨Z2101,Z5708,Z2101,Z2101⟩,⟨(R Z2865 u64 64),(R Z6926 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z488,(R Z4124 u78 78),Z488,Z488⟩,⟨(R u30 (R Z1540 u22 22) 30),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u107 Z2275 107),Z6032,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3143 109),Z7131,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R Z7372 u16 16),(R u1 Z37 1)⟩,⟨Z773,(R (R Z4509 u27 27) u91 91),Z773,Z773⟩,⟨Z1853,Z5297,Z1853,Z1853⟩,⟨(R u113 Z2516 113),(R Z6448 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3653,(R Z7671 u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4863,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2046,(R Z5644 u124 124),Z2046,Z2046⟩,⟨(R u113 Z2726 113),(R Z6777 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z359,Z3859,Z359,Z359⟩,⟨Z1335,Z5011,Z1335,Z1335⟩,⟨Z2199,Z5761,Z2199,Z2199⟩,⟨(R u113 Z2934 113),(R Z6974 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4188 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1608,(R Z5156 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2317 109),Z6104,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u64 64),(R Z7185 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7417,(R u65 Z69 65)⟩,⟨(R Z826 u78 78),Z4588,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1885,(R (R (R Z5446 u22 22) u27 27) u91 91),Z1885,Z1885⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6568 u64 64),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z247,Z3688,Z7754,Z247⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4917 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2062,(R (R Z5667 u27 27) u91 91),Z2062,Z2062⟩,⟨Z2789,Z6833,Z2789,Z2789⟩⟩,⟨⟨Z388,Z3886,Z388,Z388⟩,⟨Z1425,(R Z5048 u124 124),Z1425,Z1425⟩,⟨(R u43 Z2224 43),Z5797,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z2991 126),Z7022,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4252,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z5182 u78 78),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u45 Z2338 45),Z6184,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u126 Z3294 126),(R Z7256 u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,Z7466,(R u65 Z130 65)⟩,⟨(R Z907 u20 20),(R (R Z4739 u27 27) u91 91),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1939,(R Z5502 u22 22),Z1939,Z1939⟩,⟨(R u113 Z2603 113),Z6716,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3760,(R Z7847 u64 64),(R Z297 u78 78)⟩,⟨Z1221,(R (R (R Z4954 u22 22) u27 27) u91 91),Z1221,Z1221⟩,⟨Z2084,(R (R Z5686 u27 27) u91 91),Z2084,Z2084⟩,⟨Z2827,(R Z6889 u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z437 65),Z4056,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1470 30),(R (R Z5096 u22 22) u78 78),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2241 107),Z5960,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3074 u64 64),(R (R Z7067 u16 16) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z615,Z4465,Z615,Z615⟩,⟨Z1749,Z5241,Z1749,Z1749⟩,⟨Z2435,(R Z6264 u16 16),Z2435,Z2435⟩,⟨Z3328,(R Z7305 u16 16),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R Z7343 u16 16),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R (R Z4493 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1807,Z5269,Z1807,Z1807⟩,⟨(R u49 Z2496 49),Z6380,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z178,Z3616,Z7612,Z178⟩,⟨(R u84 Z1025 84),(R (R Z4840 u27 27) u91 91),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2006,Z5612,Z2006,Z2006⟩,⟨(R u84 Z2673 84),(R Z6763 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u87 Z340 87),Z3825,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u30 Z1312 30),(R (R Z4997 u27 27) u91 91),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5731,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u118 Z2869 118),(R (R Z6931 u16 16) u64 64),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z500,(R (R (R Z4142 u27 27) u78 78) u91 91),Z500,Z500⟩,⟨Z1572,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1572,Z1572⟩,⟨(R u45 Z2300 45),Z6044,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3151 109),Z7152,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3455,(R (R Z7382 u16 16) u64 64),(R u1 Z41 1)⟩,⟨Z808,Z4522,Z808,Z808⟩,⟨Z1862,Z5302,Z1862,Z1862⟩,⟨(R u113 Z2521 113),(R Z6468 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3668,(R (R Z7677 u64 64) u88 88),(R u1 Z211 1)⟩,⟨(R u87 Z1070 87),Z4879,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2050,(R (R Z5654 u27 27) u91 91),Z2050,Z2050⟩,⟨(R u118 Z2770 118),Z6786,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z366,Z3863,Z366,Z366⟩,⟨Z1342,Z5015,Z1342,Z1342⟩,⟨Z2204,Z5767,Z2204,Z2204⟩,⟨Z2949,(R (R Z6981 u64 64) u88 88),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4207 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1618 87),(R Z5161 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2322 109),(R Z6124 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3239,Z7191,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R Z7428 u88 88),Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4648,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1889,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1889,Z1889⟩,⟨(R u113 Z2557 113),Z6620,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,Z3712,(R Z7767 u64 64),Z262⟩,⟨(R u87 Z1188 87),(R (R Z4925 u27 27) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2066,(R (R Z5672 u27 27) u91 91),Z2066,Z2066⟩,⟨Z2804,(R Z6847 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z397,(R (R Z4001 u27 27) u91 91),Z397,Z397⟩,⟨(R (R Z1434 u20 20) u27 27),(R Z5063 u78 78),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u107 Z2228 107),(R Z5811 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3002 43),(R Z7030 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z597,(R (R (R Z4323 u22 22) u27 27) u91 91),Z597,Z597⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z5209 u22 22),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 Z2360 109),Z6208,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u126 Z3305 126),(R Z7282 u64 64),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨Z150,Z3581,Z7474,Z150⟩,⟨(R u84 Z923 84),(R Z4769 u22 22),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1964 u54 54),(R (R Z5590 u27 27) u91 91),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u113 Z2613 113),Z6724,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z302,Z3764,Z302,Z302⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z4960 u22 22),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2089,(R (R (R Z5690 u27 27) u91 91) u124 124),Z2089,Z2089⟩,⟨(R u87 Z2831 87),Z6898,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z455,(R (R Z4075 u27 27) u91 91),Z455,Z455⟩,⟨Z1504,(R Z5118 u78 78),Z1504,Z1504⟩,⟨(R u43 Z2245 43),Z5976,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3078 u64 64),Z7076,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4469 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1768,(R (R Z5247 u27 27) u91 91),Z1768,Z1768⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6272 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3341,(R Z7314 u16 16),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R Z7325 u16 16),(R u1 Z5 1)⟩,⟨(R u109 Z657 109),(R (R Z4474 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,(R (R Z5252 u27 27) u91 91),Z1778,Z1778⟩,⟨Z2480,(R (R Z6292 u16 16) u64 64),Z2480,Z2480⟩⟩,⟨⟨(R Z162 u20 20),Z3599,(R (R Z7511 u64 64) u88 88),(R Z162 u20 20)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z4801 u22 22) u27 27) u91 91),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨(R Z1969 u54 54),(R (R (R Z5595 u27 27) u91 91) u124 124),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2628,Z6733,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u23 23),Z3773,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1286,Z4981,Z1286,Z1286⟩,⟨Z2094,(R (R Z5697 u27 27) u91 91),Z2094,Z2094⟩,⟨Z2846,(R Z6917 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,⟨(R Z1516 u94 94),(R (R Z5124 u78 78) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2250 43),Z6006,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3124 45),(R Z7110 u88 88),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R Z7351 u16 16),(R u65 Z29 65)⟩,⟨Z752,(R (R Z4498 u27 27) u91 91),Z752,Z752⟩,⟨(R u107 Z1828 107),Z5278,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2508 113),Z6412,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3632,(R Z7646 u88 88),(R u84 Z184 84)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4845 u27 27) u91 91),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2021,Z5619,Z2021,Z2021⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6768 u16 16),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u87 Z345 87),Z3830,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u30 Z1319 30),Z5003,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2175,(R Z5744 u124 124),Z2175,Z2175⟩,⟨(R Z2891 u88 88),Z6941,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4156 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5143 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2309 45),Z6072,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3196 126),(R Z7162 u64 64),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R Z7389 u16 16),(R u65 Z62 65)⟩,⟨Z813,(R Z4542 u124 124),Z813,Z813⟩,⟨Z1874,(R Z5433 u22 22),Z1874,Z1874⟩,⟨(R u49 Z2530 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R Z7696 u64 64),(R u65 Z227 65)⟩,⟨(R u87 Z1082 87),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2055,(R (R Z5659 u27 27) u91 91),Z2055,Z2055⟩,⟨(R u118 Z2776 118),(R Z6819 u88 88),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z378 u16 16),Z3875,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1353,Z5029,Z1353,Z1353⟩,⟨(R u43 Z2213 43),Z5774,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2971 u62 62),Z6999,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z573,Z4224,Z573,Z573⟩,⟨Z1630,(R Z5168 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2327 109),Z6148,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3258,(R Z7228 u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3522,Z7436,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4696,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1905 45),(R Z5472 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2579 49),Z6677,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z3724,Z7820,Z276⟩,⟨(R u87 Z1193 87),Z4930,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2077,(R (R (R Z5677 u27 27) u91 91) u124 124),Z2077,Z2077⟩,⟨Z2815,Z6871,Z2815,Z2815⟩⟩,⟨⟨(R Z404 u88 88),Z4012,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u84 Z1453 84),(R Z5068 u78 78),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u107 Z2234 107),Z5843,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3042 107),(R (R Z7056 u16 16) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z607,(R Z4368 u22 22),Z607,Z607⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5219 u22 22) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6240 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3318,(R (R Z7295 u16 16) u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,(R (R Z7335 u16 16) u88 88),(R u1 Z12 1)⟩,⟨(R u109 Z664 109),(R (R Z4480 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1782,(R (R Z5257 u27 27) u91 91),Z1782,Z1782⟩,⟨Z2484,Z6320,Z2484,Z2484⟩⟩,⟨⟨(R Z167 u20 20),Z3604,(R Z7565 u64 64),(R Z167 u20 20)⟩,⟨(R u87 (R u84 Z969 84) 87),Z4827,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1982,Z5602,Z1982,Z1982⟩,⟨Z2642,Z6741,Z2642,Z2642⟩⟩,⟨⟨(R u87 Z329 87),Z3795,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1301 u91 91),Z4990,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2098,(R (R (R Z5702 u27 27) u91 91) u124 124),Z2098,Z2098⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z6922 u16 16),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨Z480,(R Z4112 u124 124),Z480,Z480⟩,⟨(R u30 Z1522 30),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2270 107),Z6020,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7117 u64 64) u88 88),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,(R Z7360 u16 16),(R u65 Z34 65)⟩,⟨Z762,(R (R (R Z4502 u27 27) u91 91) u124 124),Z762,Z762⟩,⟨Z1847,(R Z5289 u124 124),Z1847,Z1847⟩,⟨(R u113 Z2513 113),Z6432,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,Z3641,(R (R Z7666 u64 64) u88 88),Z189⟩,⟨(R (R u84 Z1040 84) u88 88),Z4855,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2038,Z5638,Z2038,Z2038⟩,⟨(R u113 Z2718 113),(R Z6773 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z354,Z3849,Z354,Z354⟩,⟨(R u30 Z1325 30),Z5007,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2179,Z5756,Z2179,Z2179⟩,⟨(R u49 Z2908 49),(R Z6958 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4170 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1602,(R Z5151 u78 78),Z1602,Z1602⟩,⟨(R u109 Z2313 109),Z6092,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R Z7173 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R (R Z7397 u16 16) u64 64),(R u65 Z66 65)⟩,⟨Z823,Z4570,Z823,Z823⟩,⟨Z1879,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1879,Z1879⟩,⟨(R u113 Z2550 113),Z6548,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,(R Z7732 u64 64),(R u65 Z237 65)⟩,⟨(R u118 Z1128 118),(R Z4913 u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2059,(R (R Z5664 u27 27) u91 91),Z2059,Z2059⟩,⟨(R u126 (R u118 Z2780 118) 126),(R Z6824 u88 88),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z383,Z3883,Z383,Z383⟩,⟨(R Z1358 u94 94),Z5042,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2221 43),Z5785,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2982,Z7016,Z2982,Z2982⟩⟩,⟨⟨(R Z588 u16 16),Z4238,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1658,(R Z5174 u78 78),Z1658,Z1658⟩,⟨(R u45 Z2333 45),(R Z6168 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3263,Z7246,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,Z7451,(R u65 Z125 65)⟩,⟨(R (R Z904 u20 20) u22 22),Z4720,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u109 Z1925 109),(R Z5494 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2590 49),(R Z6708 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z289,Z3756,Z7834,Z289⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4934 u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2081,(R (R Z5682 u27 27) u91 91),Z2081,Z2081⟩,⟨(R u87 Z2820 87),(R Z6885 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4050 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u30 Z1467 30),(R (R Z5089 u22 22) u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2238 107),Z5859,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3061,(R Z7063 u16 16),Z3061,Z3061⟩⟩,⟨⟨Z612,(R (R Z4424 u27 27) u91 91),Z612,Z612⟩,⟨Z1742,Z5238,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6249 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3322,(R Z7300 u16 16),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R (R Z7340 u16 16) u88 88),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),(R (R Z4488 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1793 43),Z5264,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2491 49),Z6352,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3613,Z7591,(R u84 Z175 84)⟩,⟨(R u84 Z1019 84),Z4837,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u118 Z1988 118),Z5609,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u84 Z2661 84),(R Z6747 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u87 Z334 87),Z3821,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1306 u91 91),(R (R Z4994 u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5709,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2866 u54 54) u64 64),(R Z6927 u16 16),(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4130 u22 22) u78 78),Z489,Z489⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R (R Z5133 u27 27) u78 78) u91 91),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u107 Z2277 107),Z6034,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3145 109),Z7135,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,(R Z7374 u16 16),(R u1 Z38 1)⟩,⟨Z774,(R (R Z4510 u27 27) u91 91),Z774,Z774⟩,⟨Z1856,Z5298,Z1856,Z1856⟩,⟨(R u113 Z2517 113),(R Z6456 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3654,(R (R Z7672 u64 64) u88 88),(R u1 Z201 1)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4864,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2047,Z5649,Z2047,Z2047⟩,⟨(R u126 (R u118 Z2762 118) 126),(R (R Z6778 u16 16) u64 64),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨Z360,Z3860,Z360,Z360⟩,⟨Z1336,Z5012,Z1336,Z1336⟩,⟨Z2201,Z5762,Z2201,Z2201⟩,⟨(R u113 Z2937 113),(R Z6975 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4196 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u87 Z1612 87),(R Z5157 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2319 109),(R Z6108 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3236 u64 64),(R Z7186 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R Z7422 u64 64),(R u65 Z70 65)⟩,⟨(R Z827 u78 78),Z4592,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1886,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1886,Z1886⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6604,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z249,Z3707,Z7756,Z249⟩,⟨(R u87 Z1185 87),(R (R Z4918 u78 78) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2063,(R (R Z5668 u27 27) u91 91),Z2063,Z2063⟩,⟨Z2792,(R Z6838 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z390,Z3976,Z390,Z390⟩,⟨Z1426,(R Z5055 u124 124),Z1426,Z1426⟩,⟨(R u43 Z2225 43),Z5798,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2992,Z7024,Z2992,Z2992⟩⟩,⟨⟨Z592,(R Z4318 u22 22),Z592,Z592⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z5184 u78 78) u124 124),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 Z2356 109),(R Z6188 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3299,Z7276,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z139,Z3555,(R Z7467 u64 64),Z139⟩,⟨(R u84 Z920 84),(R (R Z4753 u22 22) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1943,(R (R Z5587 u27 27) u91 91),Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R Z6719 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3761,(R Z7848 u64 64),(R Z298 u78 78)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R Z4957 u22 22),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z2085,(R (R Z5687 u27 27) u91 91),Z2085,Z2085⟩,⟨(R u87 Z2828 87),Z6891,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4064 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1471 30),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨Z2242,Z5964,Z2242,Z2242⟩,⟨(R Z3075 u64 64),Z7068,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z616,Z4466,Z616,Z616⟩,⟨Z1754,Z5243,Z1754,Z1754⟩,⟨(R Z2456 u64 64),(R Z6266 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3333,(R (R Z7306 u16 16) u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R Z7345 u16 16),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),(R (R Z4494 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),Z5270,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2499 49),Z6384,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3617,(R Z7617 u64 64),(R u84 Z179 84)⟩,⟨(R u84 Z1029 84),(R (R Z4841 u27 27) u91 91),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2015,Z5613,Z2015,Z2015⟩,⟨(R Z2675 u124 124),(R Z6764 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z341,Z3826,Z341,Z341⟩,⟨(R u30 Z1313 30),(R (R Z4998 u27 27) u91 91),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5738,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2871,Z6932,Z2871,Z2871⟩⟩,⟨⟨Z501,(R (R (R Z4143 u27 27) u78 78) u91 91),Z501,Z501⟩,⟨Z1575,(R Z5138 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2301 45),Z6048,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3185 126),Z7155,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R Z7383 u16 16),(R u1 Z42 1)⟩,⟨Z809,Z4526,Z809,Z809⟩,⟨Z1863,(R Z5304 u124 124),Z1863,Z1863⟩,⟨Z2522,(R Z6472 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z213 1),Z3670,(R (R Z7681 u64 64) u88 88),(R u1 Z213 1)⟩,⟨(R u87 Z1071 87),Z4884,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2051,(R (R Z5655 u27 27) u91 91),Z2051,Z2051⟩,⟨(R u126 (R u118 Z2771 118) 126),Z6787,(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨Z369,Z3864,Z369,Z369⟩,⟨Z1343,Z5017,Z1343,Z1343⟩,⟨Z2205,Z5768,Z2205,Z2205⟩,⟨Z2960,Z6986,Z2960,Z2960⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4208 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1621 u91 91),(R Z5164 u78 78),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2323 109),Z6128,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3241,Z7192,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R Z7431 u88 88),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4674,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1890,(R (R (R (R Z5451 u22 22) u27 27) u91 91) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2558 113),(R Z6628 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3715,Z7797,(R Z268 u22 22)⟩,⟨(R u87 Z1189 87),Z4926,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2067,(R (R Z5673 u27 27) u91 91),Z2067,Z2067⟩,⟨(R Z2809 u23 23),Z6857,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4002 u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1435 u20 20) u27 27),(R Z5064 u78 78),(R (R Z1435 u20 20) u27 27),(R (R Z1435 u20 20) u27 27)⟩,⟨(R u107 Z2229 107),Z5818,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3005 43),(R Z7035 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z602,(R (R (R Z4324 u22 22) u27 27) u91 91),Z602,Z602⟩,⟨Z1678,(R (R (R Z5210 u22 22) u27 27) u91 91),Z1678,Z1678⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6216,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨(R u126 Z3306 126),(R Z7286 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z152,Z3582,Z7476,Z152⟩,⟨(R u84 Z924 84),Z4771,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1965,(R (R Z5591 u27 27) u91 91),Z1965,Z1965⟩,⟨(R u113 Z2614 113),Z6725,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z305,Z3765,Z305,Z305⟩,⟨(R Z1275 u27 27),(R Z4961 u22 22),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2090,(R (R Z5692 u27 27) u91 91),Z2090,Z2090⟩,⟨(R u87 Z2832 87),(R Z6900 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z459,(R (R Z4076 u27 27) u91 91),Z459,Z459⟩,⟨Z1509,(R Z5119 u78 78),Z1509,Z1509⟩,⟨(R u43 Z2246 43),Z5980,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3105,Z7079,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4470 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1770,(R (R Z5248 u27 27) u91 91),Z1770,Z1770⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6276 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3351,(R (R Z7319 u16 16) u64 64),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R Z7326 u16 16),(R u1 Z8 1)⟩,⟨(R u109 Z659 109),(R (R Z4475 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,(R (R Z5253 u27 27) u91 91),Z1779,Z1779⟩,⟨Z2481,Z6296,Z2481,Z2481⟩⟩,⟨⟨(R Z164 u20 20),Z3601,Z7525,(R Z164 u20 20)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z4808 u22 22),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u118 Z1972 118),(R (R Z5597 u27 27) u91 91),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2633,Z6734,Z2633,Z2633⟩⟩,⟨⟨(R Z324 u23 23),Z3774,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1287,Z4982,Z1287,Z1287⟩,⟨Z2095,(R (R Z5698 u27 27) u91 91),Z2095,Z2095⟩,⟨Z2847,(R Z6918 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z475,Z4092,Z475,Z475⟩,⟨(R Z1517 u94 94),(R Z5126 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2251 43),Z6007,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3125 45),(R Z7111 u88 88),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R (R Z7352 u16 16) u64 64),(R u65 Z30 65)⟩,⟨Z753,(R (R Z4499 u27 27) u91 91),Z753,Z753⟩,⟨Z1837,Z5281,Z1837,Z1837⟩,⟨(R u113 Z2509 113),Z6420,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z185,Z3635,(R Z7650 u88 88),Z185⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z4846 u27 27) u91 91) u124 124),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2022,Z5621,Z2022,Z2022⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6769 u16 16),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u87 Z346 87),Z3831,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u30 Z1320 30),Z5004,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2176,(R Z5751 u124 124),Z2176,Z2176⟩,⟨Z2893,Z6943,Z2893,Z2893⟩⟩,⟨⟨(R Z510 u78 78),(R Z4158 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5144 u78 78),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 Z2310 45),Z6076,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R u118 Z3198 118) 126),Z7164,(R u126 (R u118 Z3198 118) 126),(R u126 (R u118 Z3198 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R Z7390 u16 16),(R u65 Z63 65)⟩,⟨Z820,Z4553,Z820,Z820⟩,⟨Z1875,(R Z5437 u22 22),Z1875,Z1875⟩,⟨(R u49 Z2531 49),Z6508,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3677,Z7710,(R u65 Z231 65)⟩,⟨(R u87 Z1083 87),(R Z4910 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2056,(R (R (R Z5660 u27 27) u91 91) u124 124),Z2056,Z2056⟩,⟨(R u126 (R u118 Z2777 118) 126),(R Z6821 u88 88),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨(R Z379 u16 16),Z3880,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1354 u94 94),Z5031,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2214 43),Z5775,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2972 u62 62),(R Z7000 u64 64),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z579,Z4226,Z579,Z579⟩,⟨(R u30 Z1636 30),(R Z5171 u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2328 109),Z6152,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,(R Z7236 u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,Z7442,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4698 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1913,(R Z5476 u22 22),Z1913,Z1913⟩,⟨(R u49 Z2586 49),Z6680,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z277,Z3733,(R Z7822 u64 64),Z277⟩,⟨(R u87 Z1194 87),Z4931,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2078,(R (R Z5679 u27 27) u91 91),Z2078,Z2078⟩,⟨(R u87 Z2817 87),Z6872,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z405 u88 88),Z4016,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u84 Z1456 84),(R Z5069 u78 78),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2235 107),(R Z5847 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7060 u16 16),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z608,(R (R Z4421 u27 27) u91 91),Z608,Z608⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5221 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3319,(R Z7296 u16 16),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R (R Z7336 u16 16) u88 88),(R u1 Z18 1)⟩,⟨(R Z665 u78 78),(R (R Z4481 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1784,Z5258,Z1784,Z1784⟩,⟨Z2485,Z6328,Z2485,Z2485⟩⟩,⟨⟨Z172,Z3606,(R Z7572 u88 88),Z172⟩,⟨(R u87 Z981 87),Z4828,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u118 Z1983 118),Z5604,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨Z2645,Z6742,Z2645,Z2645⟩⟩,⟨⟨Z331,Z3800,Z331,Z331⟩,⟨(R Z1302 u91 91),(R (R Z4991 u27 27) u91 91),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2099,(R (R Z5704 u27 27) u91 91),Z2099,Z2099⟩,⟨(R (R Z2862 u54 54) u64 64),(R Z6924 u16 16),(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨Z483,Z4120,Z483,Z483⟩,⟨(R u30 Z1525 30),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2272 107),Z6024,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7122,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3436,(R (R Z7361 u16 16) u64 64),Z35⟩,⟨Z764,(R (R (R Z4503 u27 27) u91 91) u124 124),Z764,Z764⟩,⟨Z1849,Z5291,Z1849,Z1849⟩,⟨(R u113 Z2514 113),Z6440,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3644,(R Z7667 u88 88),Z194⟩,⟨(R (R u84 Z1041 84) u88 88),Z4859,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2043,(R Z5640 u124 124),Z2043,Z2043⟩,⟨(R u113 Z2719 113),(R Z6774 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z356,Z3854,Z356,Z356⟩,⟨(R u30 Z1326 30),Z5008,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2197,Z5757,Z2197,Z2197⟩,⟨(R u113 Z2921 113),(R Z6970 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4176 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1606 87),(R Z5153 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2315 109),Z6096,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3232 u64 64),(R (R Z7176 u16 16) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,Z7405,(R u65 Z67 65)⟩,⟨(R Z824 u78 78),Z4572,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1882,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1882,Z1882⟩,⟨(R u113 Z2551 113),Z6560,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3684,Z7746,(R u65 Z239 65)⟩,⟨(R u118 Z1131 118),(R Z4914 u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2060,(R (R Z5665 u27 27) u91 91),Z2060,Z2060⟩,⟨(R u118 Z2783 118),(R Z6826 u88 88),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z384,Z3884,Z384,Z384⟩,⟨(R Z1359 u94 94),Z5043,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2222 43),Z5792,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2989 126),Z7019,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z589,Z4240,Z589,Z589⟩,⟨Z1661,(R Z5177 u78 78),Z1661,Z1661⟩,⟨(R u45 Z2334 45),(R Z6170 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3292 126),(R Z7247 u64 64),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3548,(R Z7452 u64 64),(R u65 Z126 65)⟩,⟨(R (R Z905 u20 20) u22 22),Z4734,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u109 Z1930 109),(R (R Z5496 u22 22) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2591 49),Z6713,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3758,Z7835,(R Z294 u78 78)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4936,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2082,(R (R Z5683 u27 27) u91 91),Z2082,Z2082⟩,⟨(R u87 Z2822 87),Z6886,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z429,(R Z4052 u78 78),Z429,Z429⟩,⟨(R u30 Z1468 30),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2239 107),(R Z5861 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3067,(R Z7065 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z613,(R Z4458 u124 124),Z613,Z613⟩,⟨Z1743,Z5239,Z1743,Z1743⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6254 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3325,(R Z7301 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3394,(R (R Z7341 u16 16) u88 88),(R u65 Z22 65)⟩,⟨Z724,(R (R Z4490 u27 27) u91 91),Z724,Z724⟩,⟨(R u43 Z1801 43),(R Z5265 u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2492 49),(R Z6356 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z176,Z3614,(R Z7596 u64 64),Z176⟩,⟨(R u84 Z1023 84),(R (R Z4838 u27 27) u91 91),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1991,Z5610,Z1991,Z1991⟩,⟨(R u84 Z2664 84),(R Z6748 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z335,Z3822,Z335,Z335⟩,⟨Z1307,(R (R Z4995 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5712,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u118 Z2867 118),(R Z6929 u16 16),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z495,(R (R Z4132 u22 22) u78 78),Z495,Z495⟩,⟨(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R (R Z5134 u27 27) u78 78) u91 91),(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R u30 (R Z1544 u22 22) 30) u62 62)⟩,⟨(R u45 Z2297 45),Z6036,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 Z3147 109),(R Z7136 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R (R Z7376 u16 16) u64 64),(R u1 Z39 1)⟩,⟨Z775,(R (R Z4511 u27 27) u91 91),Z775,Z775⟩,⟨Z1858,Z5299,Z1858,Z1858⟩,⟨(R u113 Z2518 113),(R Z6464 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3656,(R Z7673 u88 88),(R u1 Z205 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4876,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2048,(R Z5651 u124 124),Z2048,Z2048⟩,⟨(R u126 (R u118 Z2768 118) 126),Z6779,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z363,Z3861,Z363,Z363⟩,⟨Z1337,Z5013,Z1337,Z1337⟩,⟨Z2202,Z5763,Z2202,Z2202⟩,⟨Z2942,(R Z6976 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4205 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1613 87),(R Z5159 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2320 109),Z6112,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,(R (R Z7187 u16 16) u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R Z7424 u88 88),(R u65 Z71 65)⟩,⟨Z828,Z4620,Z828,Z828⟩,⟨Z1887,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1887,Z1887⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6608,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z256,Z3708,(R Z7758 u64 64),Z256⟩,⟨(R u87 Z1186 87),(R Z4920 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2064,(R (R (R Z5669 u27 27) u91 91) u124 124),Z2064,Z2064⟩,⟨Z2795,Z6842,Z2795,Z2795⟩⟩,⟨⟨Z392,(R Z3980 u78 78),Z392,Z392⟩,⟨Z1429,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1429,Z1429⟩,⟨(R u107 Z2226 107),Z5806,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2996 u124 124),Z7025,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z594,(R (R (R Z4321 u22 22) u27 27) u91 91),Z594,Z594⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z5186 u78 78),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 Z2357 109),Z6194,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3300,Z7278,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z141,Z3557,Z7468,Z141⟩,⟨(R u84 Z921 84),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1950,(R (R Z5588 u27 27) u91 91),Z1950,Z1950⟩,⟨(R u113 Z2605 113),Z6721,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3762,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z4958 u22 22),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2086,(R (R Z5688 u27 27) u91 91),Z2086,Z2086⟩,⟨(R u87 Z2829 87),Z6893,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4073 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1475 30),(R Z5116 u78 78),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2243 43),(R Z5966 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3076,(R Z7070 u88 88),Z3076,Z3076⟩⟩,⟨⟨Z617,Z4467,Z617,Z617⟩,⟨Z1755,(R Z5244 u124 124),Z1755,Z1755⟩,⟨(R Z2457 u16 16),(R Z6268 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3337,(R (R Z7308 u16 16) u88 88),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3401,(R Z7347 u16 16),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),(R (R Z4495 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),Z5271,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2500 49),Z6392,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3618,(R Z7622 u64 64),(R u84 Z181 84)⟩,⟨(R u84 Z1030 84),(R (R Z4842 u27 27) u91 91),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2017,(R Z5614 u124 124),Z2017,Z2017⟩,⟨Z2681,(R Z6765 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z342 87),Z3827,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1314 30),(R (R (R Z4999 u27 27) u91 91) u124 124),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5739,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u118 Z2877 118),(R Z6934 u88 88),(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩,⟨⟨Z505,(R (R (R Z4144 u27 27) u78 78) u91 91),Z505,Z505⟩,⟨Z1576,(R Z5139 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2306 45),Z6052,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 (R u118 Z3186 118) 126),(R Z7157 u64 64),(R u126 (R u118 Z3186 118) 126),(R u126 (R u118 Z3186 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R Z7385 u16 16),(R u1 Z43 1)⟩,⟨Z810,Z4536,Z810,Z810⟩,⟨Z1864,Z5309,Z1864,Z1864⟩,⟨(R u49 Z2524 49),(R Z6476 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3671,(R (R Z7686 u64 64) u88 88),(R u65 Z221 65)⟩,⟨(R u87 Z1072 87),Z4885,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2052,(R (R Z5656 u27 27) u91 91),Z2052,Z2052⟩,⟨(R u118 Z2773 118),Z6790,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z372,Z3866,Z372,Z372⟩,⟨Z1347,Z5020,Z1347,Z1347⟩,⟨Z2206,Z5769,Z2206,Z2206⟩,⟨Z2962,Z6990,Z2962,Z2962⟩⟩,⟨⟨(R u107 Z556 107),Z4210,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1625,(R Z5165 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2324 109),Z6132,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,Z7194,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R Z7432 u88 88),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4676,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1892 45),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2575,Z6648,Z2575,Z2575⟩⟩,⟨⟨(R Z270 u22 22),Z3716,(R Z7807 u64 64),(R Z270 u22 22)⟩,⟨(R u87 Z1190 87),Z4927,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2068,(R (R Z5674 u27 27) u91 91),Z2068,Z2068⟩,⟨(R Z2810 u23 23),(R Z6862 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z401,(R (R Z4003 u27 27) u91 91),Z401,Z401⟩,⟨(R (R Z1437 u20 20) u27 27),(R Z5065 u78 78),(R (R Z1437 u20 20) u27 27),(R (R Z1437 u20 20) u27 27)⟩,⟨(R u107 Z2230 107),Z5819,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3007 43),Z7047,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z603,(R Z4326 u22 22),Z603,Z603⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5211 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6226,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3310,(R Z7291 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z154,Z3583,(R Z7478 u64 64),Z154⟩,⟨Z926,(R (R Z4772 u27 27) u91 91),Z926,Z926⟩,⟨(R Z1966 u54 54),(R (R Z5592 u27 27) u91 91),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u113 Z2616 113),Z6728,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z3767,Z309,Z309⟩,⟨(R Z1276 u27 27),(R Z4962 u22 22),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2091,(R (R Z5693 u27 27) u91 91),Z2091,Z2091⟩,⟨(R u87 Z2833 87),Z6911,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z463,Z4078,Z463,Z463⟩,⟨(R Z1513 u94 94),(R Z5120 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2247 43),(R Z5984 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3117 45),(R Z7081 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4471 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1771,(R (R Z5249 u27 27) u91 91),Z1771,Z1771⟩,⟨Z2476,(R Z6281 u16 16),Z2476,Z2476⟩,⟨Z3352,(R (R Z7320 u16 16) u88 88),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39040 ok39040)
