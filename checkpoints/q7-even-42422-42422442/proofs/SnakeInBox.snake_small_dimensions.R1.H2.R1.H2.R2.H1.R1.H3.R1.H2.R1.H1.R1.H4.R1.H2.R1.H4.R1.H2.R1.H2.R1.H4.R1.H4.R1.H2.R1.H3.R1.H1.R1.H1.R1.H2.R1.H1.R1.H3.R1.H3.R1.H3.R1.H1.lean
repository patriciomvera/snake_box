import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s35347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980549869) (lf 114360215797796) (lf 57349)) (node (lf 1946378259) (lf 107212987236382) (lf 1946378259) (lf 1946378259)) (node (lf 1144019871287656606) (lf 9298113859841822457880) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056413) (lf 14227865684) (lf 2056413) (lf 2056413))) (node (node (lf 40134926082057) (lf 3490077) (lf 15973417070) (lf 40134926082057)) (node (lf 100066766635142) (lf 878301994975412276) (lf 100066766635142) (lf 100066766635142)) (node (lf 99135754527523827993837576) (lf 927851479636181020) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315726437) (lf 954868680561950784) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204103) (lf 3408201) (lf 17043571204103) (lf 17043571204103)) (node (lf 4362477609) (lf 6862900443329807499280) (lf 4362477609) (lf 4362477609)) (node (lf 8707854107422429315212) (lf 7822284265248361283614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 14966833214) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509587) (lf 3506557) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 1143997876691763224) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007239381) (lf 7527082324569524437036) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566549) (lf 8707601870102859120652) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1335443) (lf 2081020) (lf 130853024677926) (lf 1335443)) (node (lf 1302559) (lf 116561319460904) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 98959536488476) (lf 1597507) (lf 1597507)) (node (lf 6510321693) (lf 837768493180338228) (lf 6510321693) (lf 6510321693))) (node (node (lf 900803497552822404) (lf 3260711) (lf 129756331606096) (lf 900803497552822404)) (node (lf 89464347790445215167578120) (lf 107214866743354) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 128107132035209) (lf 837756396002148382) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676901) (lf 1004399483054063624) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394254614662) (lf 3391829) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92487031319405306755432466) (lf 102264245534736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191291231262545068174) (lf 13825065000) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 1099000917376532542) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283269) (lf 9664225296) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532897432) (lf 1134990677302902808) (lf 105565532897432) (lf 105565532897432)) (node (lf 679959) (lf 1144008871808598060) (lf 679959) (lf 679959)) (node (lf 1103514964915290292) (lf 129751768203276) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 134151828045866) (lf 13221568645)) (node (lf 12953264273) (lf 1144008871808172067) (lf 12953264273) (lf 12953264273)) (node (lf 117111478853765) (lf 12214255644) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 9297996782744185028662) (lf 2089183) (lf 2089183))) (node (node (lf 11476885643) (lf 3277107) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131661) (lf 112163273048140) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 100066161770526) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 122607895871524) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605734408) (lf 3514795) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987412501) (lf 9297969740255699828752) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 918834384642424872) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452495) (lf 8560027915313891016712) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671562903) (lf 878296495538143256) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998078618) (lf 112160387203096) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1630359) (lf 113261912113206) (lf 1630359) (lf 1630359)) (node (lf 206716105818216) (lf 828755799856988180) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 8560172052492199690288) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 13422362659) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512007) (lf 1144013269854748700) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 9298023806540972556346) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136398098442) (lf 3350935) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577765) (lf 9297843639466133225488) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 9297969747952281223198) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 14161412144) (lf 7449976939) (lf 7449976939))) (node (node (lf 11879456905) (lf 3309941) (lf 11879456905) (lf 11879456905)) (node (lf 1098977826827436180) (lf 9298023783451228373008) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912791167120) (lf 109957605818408) (lf 114912791167120) (lf 114912791167120)) (node (lf 1657385143260479568) (lf 127552476479496) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 101715094462613) (lf 1335324) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732696719620923932726) (lf 7527091320773662916632) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 14564270233) (lf 116561118134336) (lf 14564270233) (lf 14564270233)) (node (lf 16980598971) (lf 8781397866791225835556) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 8560226089090658467876) (lf 1106053)) (node (lf 10671579283) (lf 837759151492251678) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 10603446300) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826971) (lf 17046683744) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869320014209030) (lf 3440927) (lf 1062963873617641552) (lf 79791760605869320014209030)) (node (lf 1035927981061849222) (lf 954870335466537012) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 954875276826345500) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 918844281589432392) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961376916589078724614) (lf 3293515) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 106114751766673) (lf 819734300642836496) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465414) (lf 9371864810638310735902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742765) (lf 15570985064) (lf 7315742765) (lf 7315742765))) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 6641539518842936737816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 819749696624312364) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 828759097855049740) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409359877) (lf 2064576) (lf 8781695105466144456742) (lf 1409359877)) (node (lf 10551960982613777367054) (lf 11543085091) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 109955994943516) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 9298023803242437673012) (lf 8389369933) (lf 8389369933))) (node (node (lf 1006739467) (lf 3522857) (lf 134155988795496) (lf 1006739467)) (node (lf 10994736873683535806474) (lf 918841539252813888) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560226109437932765320) (lf 1134993975837786142) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 1004407179635572744) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 3359063) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816485367955) (lf 113259361976336) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712209) (lf 17046683688) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 1071972723750453328) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230218758660702340) (lf 864780748316999696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11585104751532957909018) (lf 6862963498122637312024) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 103367511432038938879508502) (lf 105565196386356) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 974963) (lf 8781587004781436207116) (lf 974963) (lf 974963)))) (node (node (node (lf 11074183301) (lf 3227913) (lf 936849889374634032) (lf 11074183301)) (node (lf 12886196368) (lf 13087703092) (lf 12886196368) (lf 12886196368)) (node (lf 8412670172896167502018) (lf 13690830876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348696) (lf 9371810780636921724982) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 15944059559947) (lf 3359031) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964941) (lf 116561319559252) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 112160789856286) (lf 1679437) (lf 1679437)) (node (lf 860263) (lf 1044951123033391140) (lf 860263) (lf 860263))) (node (node (lf 114908697059469) (lf 3228003) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740197) (lf 7527091316375616405520) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448785) (lf 1135007169977434152) (lf 5436448785) (lf 5436448785)) (node (lf 139654017663182) (lf 91268592222216) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 138548666662936) (lf 1564735) (lf 1564735)) (node (lf 6510288981) (lf 139650191573046) (lf 6510288981) (lf 6510288981)) (node (lf 206715971502168) (lf 97866467393556) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 8707908134668730171440) (lf 11208351879)) (node (lf 125906229502117) (lf 14227767331) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 954863182198259740) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876131) (lf 9298113878533520130106) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835723) (lf 3473729) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 774698303697944592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 7527091324072197799966) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 1044951123838697520) (lf 7449960491) (lf 7449960491))) (node (node (lf 7674638247921714299016) (lf 3424633) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638307581975) (lf 83565568294936) (lf 34638307581975) (lf 34638307581975)) (node (lf 680003) (lf 98967589650476) (lf 680003) (lf 680003)) (node (lf 1657384043480219696) (lf 8560226073697495678984) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10268876937) (lf 107214597963804) (lf 10268876937) (lf 10268876937)) (node (lf 106115691405471) (lf 7379535382582227583000) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007709) (lf 13422559304) (lf 1007709) (lf 1007709)) (node (lf 16846315707) (lf 828759099465662500) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1597573) (lf 17114816759) (lf 96768163708966) (lf 1597573)) (node (lf 12550627467) (lf 1135014319085289502) (lf 12550627467) (lf 12550627467)) (node (lf 12953575609) (lf 900806791724777500) (lf 12953575609) (lf 12953575609)) (node (lf 2056395) (lf 7600878312461798129716) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370119) (lf 3178789) (lf 1071986466035187820) (lf 110511187370119)) (node (lf 26940786663433) (lf 878307492667850806) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013061) (lf 113256140750876) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564517) (lf 9372081006510169096264) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 3457357) (lf 87420906365063) (lf 87420906365063)) (node (lf 12886352016) (lf 79171279978512) (lf 12886352016) (lf 12886352016)) (node (lf 100949364644899552838074382) (lf 9372080983420424912926) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693613) (lf 15839518828) (lf 7315693613) (lf 7315693613))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 711652310450946072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 7527172396562072010796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706483601589) (lf 828760197366693900) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 12349423658) (lf 2483134469)) (node (lf 12819095707) (lf 878301994438541356) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 138546786926620) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 9371846808334429126708) (lf 16980353237) (lf 16980353237))) (node (node (lf 5033287691) (lf 3260715) (lf 8707908152260916215888) (lf 5033287691)) (node (lf 129204227498123) (lf 918844288233209928) (lf 129204227498123) (lf 129204227498123)) (node (lf 1663051) (lf 6715389548831227346974) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 1062965519932293132) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175837705) (lf 3391835) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213598867) (lf 139647641436176) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523155985) (lf 900818886352863272) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135037413930401964) (lf 6493884492663606050824) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1677910035) (lf 1134996725959720976) (lf 1677910035) (lf 1677910035)) (node (lf 105015911276715) (lf 774702705234247704) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023641) (lf 116560312827956) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 7674638246268285353998) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1105927) (lf 3195149) (lf 1098979475960266800) (lf 1105927)) (node (lf 352291) (lf 13087719478) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 16912449564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876645) (lf 9371900852629469298742) (lf 876645) (lf 876645))) (node (node (lf 24740957921293) (lf 3522871) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 139651063988320) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 138549069316126) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047028777) (lf 122607895887910) (lf 7047028777) (lf 7047028777))) (node (node (lf 14026940559) (lf 3309933) (lf 14026940559) (lf 14026940559)) (node (lf 134702322573477) (lf 7379535378184181071888) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223377) (lf 102261024309288) (lf 6510223377) (lf 6510223377)) (node (lf 7449976881) (lf 828759097586614280) (lf 7449976881) (lf 7449976881))) (node (node (lf 1253401) (lf 954870333587488792) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 7527082313574408159256) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288969) (lf 113262180548666) (lf 6510288969) (lf 6510288969)) (node (lf 8389615723) (lf 127553281785876) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 7305658333200028598407) (lf 3408153) (lf 12349489202) (lf 7305658333200028598407)) (node (lf 1026919682161262724) (lf 1335392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259986953) (lf 900822184887795740) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 7600959383852160712768) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835717) (lf 3178821) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 864770297587531792) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 9371765731446508404766) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 1098994319367241776) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 819738698689249304) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990867) (lf 109962706092076) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 78074720927756) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007061) (lf 109964249595932) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200686117023) (lf 9371783742546483036184) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007699) (lf 116561923440716) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347548) (lf 8707655926492527198244) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1597575) (lf 17114718399) (lf 936849888703545382) (lf 1597575)) (node (lf 10478164980977407000588) (lf 105564055535656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581247) (lf 86867861291036) (lf 1581247) (lf 1581247)) (node (lf 1810525) (lf 7084387492795500675124) (lf 1810525) (lf 1810525))) (node (node (lf 110511187435657) (lf 3326245) (lf 127556503011396) (lf 110511187435657)) (node (lf 57727649128485) (lf 107214598307894) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502109321) (lf 138546787385372) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 1135023662652194900) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 3457359) (lf 113810124955783) (lf 113810124955783)) (node (lf 32439284424723) (lf 9297933711458680799248) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532717255) (lf 12482723880) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792233005) (lf 1004410481794383934) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283283) (lf 79167521841168) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719513) (lf 837753097467265048) (lf 106115288719513) (lf 106115288719513)) (node (lf 729159) (lf 918828888426643500) (lf 729159) (lf 729159)) (node (lf 134705544077493) (lf 104463000387596) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 107763548586026) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 927836086473162787) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 900814488306286620) (lf 117111747322053) (lf 117111747322053)) (node (lf 778319) (lf 1135006070466150452) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 3309873) (lf 13624254603) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 1135017070347386952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214667) (lf 774706003769131038) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 14966489108) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389073414974177288) (lf 3408225) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929061901273685835922) (lf 7379508356586416799760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223439) (lf 1144013269854748712) (lf 6510223439) (lf 6510223439)) (node (lf 8523735147) (lf 6125057697579801018376) (lf 8523735147) (lf 8523735147))) (node (node (lf 2080563219) (lf 107212584583192) (lf 2080563219) (lf 2080563219)) (node (lf 102816351084699) (lf 100065759117336) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728663) (lf 102266795671606) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 134149948997646) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2617368583) (lf 3211535) (lf 127555160834096) (lf 2617368583)) (node (lf 1400995) (lf 13087752250) (lf 1400995) (lf 1400995)) (node (lf 4899528711) (lf 864790088797028380) (lf 4899528711) (lf 4899528711)) (node (lf 843843) (lf 7527136375461634375738) (lf 843843) (lf 843843))) (node (node (lf 42334217805837) (lf 3522875) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 83572547584016) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 7379508364282998194206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542600) (lf 14161362986) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697043081) (lf 3482023) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322458773) (lf 7379562399781945344016) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 918839882200645672) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315726417) (lf 12349145096) (lf 7315726417) (lf 7315726417))) (node (node (lf 10330573011789929414664) (lf 89620801110044) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 9297969744653746339864) (lf 69823216705591) (lf 69823216705591)) (node (lf 5973286937) (lf 139650460008506) (lf 5973286937) (lf 5973286937)) (node (lf 8255266875) (lf 828753601907441700) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13745036271621) (lf 3375389) (lf 12752191550) (lf 13745036271621)) (node (lf 10847144912192706764834) (lf 16913031292) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729259970569) (lf 927847081589604380) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 918839883542921280) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3342661) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605713) (lf 1134986279256293392) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132676) (lf 9297996769550045495326) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 1827000) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 927825091356753944) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 138550008840236) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 7674512144379207122956) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007049) (lf 13087014940) (lf 119309428007049) (lf 119309428007049)) (node (lf 140200551833759) (lf 918817893310365720) (lf 140200551833759) (lf 140200551833759)) (node (lf 104576584825608356753915930) (lf 116562057658446) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711436585663037532) (lf 936849888569327652) (lf 1711436585663037532) (lf 1711436585663037532)))))) (node (node (node (node (node (lf 90117) (lf 16980549853) (lf 127554355527716) (lf 90117)) (node (lf 1946378251) (lf 774706000279396382) (lf 1946378251) (lf 1946378251)) (node (lf 1581121) (lf 1134990677303361560) (lf 1581121) (lf 1581121)) (node (lf 1810587) (lf 138552693194836) (lf 1810587) (lf 1810587))) (node (node (lf 79790579942186610048679940) (lf 3522845) (lf 16376070260) (lf 79790579942186610048679940)) (node (lf 126456052375714) (lf 878307492533633076) (lf 126456052375714) (lf 126456052375714)) (node (lf 99135754527527676485877768) (lf 109957605818396) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 9298113881832055013440) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789811215) (lf 3424585) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288670225) (lf 7526983229984559317008) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898083468) (lf 9298059819944828796958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 14161576004) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496389) (lf 3539325) (lf 15944596496389) (lf 15944596496389)) (node (lf 105015642841255) (lf 711652306692849688) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510599237781) (lf 810742497369554988) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566517) (lf 6494019602851450667020) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597587) (lf 17047716032) (lf 8560226090190170095654) (lf 1597587)) (node (lf 10551960965571011592206) (lf 6442778659) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 100059182333980) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 9297996781644673400884) (lf 6241820749) (lf 6241820749))) (node (node (lf 900803498022609030) (lf 3309863) (lf 130855843250256) (lf 900803498022609030)) (node (lf 10920940892388331913224) (lf 1135009369000722467) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128107668906121) (lf 900806791724859422) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547845) (lf 122607895642120) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 102816619602099) (lf 105562780467216) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297806) (lf 14227767336) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590605) (lf 950373883738456132) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 810731505810817156) (lf 13087408144) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565532881048) (lf 1143997876691861528) (lf 105565532881048) (lf 105565532881048)) (node (lf 974919) (lf 9372080991117006307372) (lf 974919) (lf 974919)) (node (lf 9298262528114529304756) (lf 134149814779916) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 828760199782613040) (lf 10000375941)) (node (lf 105563720712336) (lf 12080021539) (lf 105563720712336) (lf 105563720712336)) (node (lf 125908377247941) (lf 12482723868) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 9371783759039157452854) (lf 1826975) (lf 1826975))) (node (node (lf 13624500363) (lf 3309875) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416811) (lf 1135019269370642508) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893197963) (lf 102265185058846) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 14161313828) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 3539297) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 6863008529720864587792) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 927841584031383592) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144045712696983758) (lf 8781388844198808289288) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893319) (lf 10201096216) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998013082) (lf 113259898847256) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023575) (lf 116560447045686) (lf 2023575) (lf 2023575)) (node (lf 206716105818200) (lf 93468420816916) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 8560226095687728234544) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 13423370312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 837769590141796380) (lf 15503843527) (lf 15503843527)) (node (lf 1925349) (lf 9298059835337991585850) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136398098436) (lf 3375425) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739076749) (lf 9371630615761105649680) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 9371756724247253647390) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 14966718512) (lf 7315742795) (lf 7315742795))) (node (node (lf 14026940553) (lf 3252619) (lf 14026940553) (lf 14026940553)) (node (lf 1098979476296204436) (lf 1143993478645809168) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 114912656949392) (lf 1135017065582231592) (lf 114912656949392) (lf 114912656949392)) (node (lf 1657385143260479536) (lf 129751499767816) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10268893321) (lf 1597468) (lf 10268893321) (lf 10268893321)) (node (lf 11732696719620923899934) (lf 819738701508034584) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 119311240331416) (lf 12885688384) (lf 119311240331416) (lf 119311240331416)) (node (lf 17114816755) (lf 6494019616045590200356) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529118) (lf 8707908128071660404772) (lf 1138821)) (node (lf 10671579275) (lf 918841536971112478) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028272) (lf 810734797835190300) (lf 175926223028272) (lf 175926223028272)) (node (lf 1728715) (lf 139654889193596) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869320014209028) (lf 3473695) (lf 1071971072872398928) (lf 79791760605869320014209028)) (node (lf 26940786663461) (lf 107214464090164) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 112156629106716) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 7822347338732888768584) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593089371192508422) (lf 3342667) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12886352044) (lf 837748699420753936) (lf 12886352044) (lf 12886352044)) (node (lf 100948774286038799349235726) (lf 954849988864278558) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792478797) (lf 15571083368) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46731190509573) (lf 3441023) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925158) (lf 6715326495137909162008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 9297978762848117375020) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 96766418878476) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 96768432144426) (lf 2483101701)) (node (lf 86441664369572064459407374) (lf 11543273516) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 112155286634524) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 7600959377255090946100) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885787659) (lf 3162411) (lf 130857722298476) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 927847087293972544) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262138234951729288) (lf 1144001175226744862) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 1044957718224109576) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175854089) (lf 3424599) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213615283) (lf 116557896908816) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523156041) (lf 819754091852234792) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930598604) (lf 1071984262045827155) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 954862087049461892) (lf 900827137522073616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104751532957843482) (lf 7379472332187444281368) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777875) (lf 109963242962996) (lf 1777875) (lf 1777875)) (node (lf 1040503) (lf 7674593210272011567118) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 1044936280431722544) (lf 13221666949)) (node (lf 12886147216) (lf 12214255651) (lf 12886147216) (lf 12886147216)) (node (lf 7822338331541218279556) (lf 13825064988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348688) (lf 9298059833138968330294) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 24740957888523) (lf 3408183) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941055082509) (lf 1135023667417153620) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 113260301500446) (lf 42336231399437) (lf 42336231399437)) (node (lf 860261) (lf 1044957720103157796) (lf 860261) (lf 860261))) (node (node (lf 9731956873) (lf 3260771) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740181) (lf 819734303461523472) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 864793387331960872) (lf 6510223433) (lf 6510223433)) (node (lf 139654017630414) (lf 8560036922513145774088) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10671546503) (lf 878307490654584856) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244535) (lf 139648178307096) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385289) (lf 105565599039546) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 12349243412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 3227925) (lf 8781695110963702595632) (lf 13355835527)) (node (lf 810742502000967812) (lf 14227767363) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 100062001020956) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 1135009369001033786) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743109) (lf 3506497) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 9663905808) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724033677) (lf 7822239229252087496734) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255266859) (lf 1044957720908464176) (lf 8255266859) (lf 8255266859))) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 65425170161703) (lf 774702701744455704) (lf 65425170161703) (lf 65425170161703)) (node (lf 679955) (lf 100067101294636) (lf 679955) (lf 679955)) (node (lf 7852679219) (lf 8707908112678497615880) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416393365) (lf 102265520603164) (lf 12416393365) (lf 12416393365)) (node (lf 140200686117051) (lf 7527109335172172431384) (lf 140200686117051) (lf 140200686117051)) (node (lf 761883) (lf 138551887888456) (lf 761883) (lf 761883)) (node (lf 16846250171) (lf 96768029491236) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1138823) (lf 17114816751) (lf 7674638259462424887334) (lf 1138823)) (node (lf 837756402512576650) (lf 327715) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575609) (lf 918821190502694940) (lf 12953575609) (lf 12953575609)) (node (lf 1663131) (lf 819754094670823476) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432581) (lf 3195173) (lf 1099008063799459948) (lf 84122371432581)) (node (lf 57727649128487) (lf 900827140072210486) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 1144027563506122780) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 927853679867445324) (lf 6778560549) (lf 6778560549))) (node (node (lf 113809185431687) (lf 3490125) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 1134986279256391696) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 11543085096) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501005) (lf 15973638254) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840616371454885892) (lf 107214597963811) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 9297870665461944008728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 7600959372857044434988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 12349177868) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 936849888971980842) (lf 4630618117)) (node (lf 10671546511) (lf 837764092583575587) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 139646432772124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353229) (lf 918833286473154612) (lf 16980353229) (lf 16980353229))) (node (node (lf 9597722763) (lf 3309867) (lf 8781695128555888640080) (lf 9597722763)) (node (lf 837764100167843978) (lf 927851487487967304) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302231115) (lf 7379472335485979164702) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 14161133582) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 3490139) (lf 44531361882121) (lf 44531361882121)) (node (lf 6863008549520194945170) (lf 6715425569931664982032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412361) (lf 918833285130780712) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298226494919463764140) (lf 76974940848136) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080579607) (lf 1135014318145765392) (lf 2080579607) (lf 2080579607)) (node (lf 105015911276699) (lf 9297933715856727310360) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777815) (lf 12080382004) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 114358739402766) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1006706695) (lf 3244301) (lf 104465416306736) (lf 1006706695)) (node (lf 417827) (lf 12482723875) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 17046683676) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 1135007169977778230) (lf 942181) (lf 942181))) (node (node (lf 42333143965709) (lf 3359035) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292645) (lf 1144052856904466556) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 139648580960286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047028777) (lf 14161330214) (lf 7047028777) (lf 7047028777))) (node (node (lf 114910844559503) (lf 3285391) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322573461) (lf 837748701971038224) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858317001) (lf 1135009369000722472) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449944145) (lf 96766150443016) (lf 7449944145) (lf 7449944145))) (node (node (lf 1261021641035644936) (lf 107212585041944) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956087) (lf 7600869289869380583448) (lf 69823350956087) (lf 69823350956087)) (node (lf 794713) (lf 116560715481146) (lf 794713) (lf 794713)) (node (lf 8389615675) (lf 129752305074196) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1122313) (lf 3424537) (lf 1062950679075455026) (lf 1122313)) (node (lf 8412526040113556504708) (lf 786499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 102261024309276) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 900825485033406528) (lf 1990891) (lf 1990891))) (node (node (lf 774698310208405636) (lf 3195205) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 900799095143366672) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306960629957) (lf 7379535385880762466334) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 14161428530) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 837753097467166744) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 112161729380396) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 7674485122781442850828) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393353) (lf 112163272884252) (lf 12416393353) (lf 12416393353)) (node (lf 105015911309471) (lf 9371810764144247308312) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007691) (lf 13690994764) (lf 1007691) (lf 1007691)) (node (lf 1711436586065756268) (lf 828760198977306660) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1204363) (lf 140204578889919) (lf 1044936279760633894) (lf 1204363)) (node (lf 1279072873654468628) (lf 107215269134376) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953526449) (lf 1134993975837704220) (lf 12953526449) (lf 12953526449)) (node (lf 6510321749) (lf 7379535397975390371892) (lf 6510321749) (lf 6510321749))) (node (node (lf 684626317392527492) (lf 3162407) (lf 129755526299716) (lf 684626317392527492)) (node (lf 57727112224777) (lf 1135014320695902262) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 10603528222) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 1728607) (lf 15638241445) (lf 15638241445))) (node (node (lf 711647915559436422) (lf 3490127) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 63225878470707) (lf 9371720687753653223440) (lf 63225878470707) (lf 63225878470707)) (node (lf 113813078204559) (lf 12885426216) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824868412175078228012) (lf 1044957721847988286) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 99516071190661) (lf 79169333821456) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 900803493189976088) (lf 106115288703129) (lf 106115288703129)) (node (lf 974937) (lf 927836087681400876) (lf 974937) (lf 974937)) (node (lf 1135041812513980628) (lf 107761535320076) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 114360618450986) (lf 9463472261)) (node (lf 10671562897) (lf 107213927219244) (lf 10671562897) (lf 10671562897)) (node (lf 125907840344261) (lf 927836086473162780) (lf 125907840344261) (lf 125907840344261)) (node (lf 1040479) (lf 7084387493895012302902) (lf 1040479) (lf 1040479))) (node (node (lf 10403045515) (lf 3162419) (lf 10403045515) (lf 10403045515)) (node (lf 1053944578863022218) (lf 1144024269602144328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99740291179273090748661770) (lf 9297933719155262193694) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577847527) (lf 1004407180440879124) (lf 16577847527) (lf 16577847527))) (node (node (lf 82209907429028706310520840) (lf 3440993) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1482805) (lf 7527082309176361648144) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 837769590141796392) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735143) (lf 6493992579054663139336) (lf 8523735143) (lf 8523735143))) (node (node (lf 2080563207) (lf 774702701744513048) (lf 2080563207) (lf 2080563207)) (node (lf 138001260109995) (lf 102264782405656) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827015) (lf 105565330604086) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 8781587005880947834894) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764852231) (lf 3244303) (lf 129754184122416) (lf 4764852231)) (node (lf 1466531) (lf 12886237248) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 900818886352863260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942187) (lf 7600923351756606799930) (lf 942187) (lf 942187))) (node (node (lf 80999653353768227677749252) (lf 3162431) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 6641512492847125954576) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 7527082316872943042590) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638249672) (lf 14966669354) (lf 15638249672) (lf 15638249672))) (node (node (lf 11879456909) (lf 3506545) (lf 11879456909) (lf 11879456909)) (node (lf 828761849185206420) (lf 7527136352371890192400) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912791199944) (lf 954868679756480552) (lf 114912791199944) (lf 114912791199944)) (node (lf 7315726385) (lf 1044936277747367944) (lf 7315726385) (lf 7315726385))) (node (node (lf 1261056275853262856) (lf 107212987154460) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823216705567) (lf 9371756720948718764056) (lf 69823216705567) (lf 69823216705567)) (node (lf 729113) (lf 109964048269376) (lf 729113) (lf 729113)) (node (lf 17114833147) (lf 91270471270436) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 22541666230281) (lf 3391773) (lf 13960151120) (lf 22541666230281)) (node (lf 10847144904496058220550) (lf 17046683683) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874249) (lf 954868679756480540) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 9298077853035035983936) (lf 1990819) (lf 1990819))) (node (node (lf 918828891648401540) (lf 3211591) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477613) (lf 1143993478645252112) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 9371783745845017919518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 122608298688574) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944596496403) (lf 3416479) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015777091751) (lf 954846689523630104) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 139649520484396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566579) (lf 6272631652368769122316) (lf 8389566579) (lf 8389566579))) (node (node (lf 7969822186296669536392) (lf 138551552344092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864796144299327646) (lf 9371864807339775852568) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1827037) (lf 13825212494) (lf 1827037) (lf 1827037)) (node (lf 16980599029) (lf 1044936279626416164) (lf 16980599029) (lf 16980599029)))))) (node (node (node (node (node (lf 155655) (lf 16980484317) (lf 129753378816036) (lf 155655)) (node (lf 3959660571) (lf 13087522846) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028272) (lf 9372080980121890029592) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827019) (lf 139652204838996) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605864921497911300) (lf 3359007) (lf 936856486981271620) (lf 79791760605864921497911300)) (node (lf 126455045701766) (lf 900827139937992756) (lf 126455045701766) (lf 126455045701766)) (node (lf 99135754527527676485861384) (lf 1144024264971190300) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 9371900858127027437632) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794827) (lf 3457353) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362477585) (lf 9297870661063897497616) (lf 4362477585) (lf 4362477585)) (node (lf 1695823) (lf 9371846796239801221150) (lf 1695823) (lf 1695823)) (node (lf 8389501035) (lf 14966882372) (lf 8389501035) (lf 8389501035))) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 6346391613663047041048) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 9297969755648862617644) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564565) (lf 93467883945996) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 7158066364012550996100) (lf 17047716032) (lf 8781587019075087368230) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 6442999848) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 102258474024988) (lf 581699) (lf 581699)) (node (lf 8389369941) (lf 7527136372163099492404) (lf 8389369941) (lf 8389369941))) (node (node (lf 900803498022609028) (lf 3424553) (lf 129757942218856) (lf 900803498022609028)) (node (lf 1400875) (lf 1135009369000796218) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 918821190502776862) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547813) (lf 14161084424) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3473749) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617462112403) (lf 109960827043856) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125265038) (lf 786472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590573) (lf 1062965523690389572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954846693886673028) (lf 878300893047848976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 94568200896536) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 100067638165556) (lf 581655) (lf 581655)) (node (lf 1135041811574325428) (lf 8560226075896518934540) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074117765) (lf 3178761) (lf 12349472816) (lf 11074117765)) (node (lf 10604445840) (lf 12080930868) (lf 10604445840) (lf 10604445840)) (node (lf 117111747289221) (lf 12885426204) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 7527136373262611120182) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7453250302387237781643) (lf 3326259) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 1144026468625399884) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 105563719991326) (lf 15772246155) (lf 15772246155)) (node (lf 9076870068535266164902) (lf 14966620196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956877) (lf 3162467) (lf 9731956877) (lf 9731956877)) (node (lf 1387137825643986964) (lf 7084369458605781860368) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510223437) (lf 954863182198259752) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663206) (lf 6494001586253917896712) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12282175639) (lf 13087473688) (lf 12282175639) (lf 12282175639)) (node (lf 1126002723126591642) (lf 116558433779736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076798002143725928598) (lf 12214599734) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1693418338862825560) (lf 828759098391920660) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13355786375) (lf 3391763) (lf 8707800048277673082928) (lf 13355786375)) (node (lf 88255274414894044026257412) (lf 13691805772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893165191) (lf 900819985864507420) (lf 13893165191) (lf 13893165191)) (node (lf 1990885) (lf 918836585008037946) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743115) (lf 3408193) (lf 95117487743115) (lf 95117487743115)) (node (lf 792728653582860428) (lf 711647907975233552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871693) (lf 6863008537417445982238) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 950367285326413872) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559497) (lf 3375481) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 9372080975723843518480) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 116554675683368) (lf 1728595) (lf 1728595)) (node (lf 1657385143260282928) (lf 130851011411976) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12416393367) (lf 107214463729692) (lf 12416393367) (lf 12416393367)) (node (lf 11732696719070832541726) (lf 9297978751853001097240) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 761939) (lf 138551351017536) (lf 761939) (lf 761939)) (node (lf 17114816747) (lf 93469494558756) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1204357) (lf 14093884496544902398014) (lf 8781695104366632828964) (lf 1204357)) (node (lf 12550660251) (lf 954870333990141982) (lf 12550660251) (lf 12550660251)) (node (lf 21475369008) (lf 819741997224149020) (lf 21475369008) (lf 21475369008)) (node (lf 2056403) (lf 6863008549512073887796) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432583) (lf 3490079) (lf 1062977067757174888) (lf 84122371432583)) (node (lf 22542605918217) (lf 1135014320561684532) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 1135019264605519900) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 927851480844189768) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3375437) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879678096) (lf 864770297587630096) (lf 11879678096) (lf 11879678096)) (node (lf 100949364644900102929465358) (lf 9298113863140357341214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501029) (lf 15838576723) (lf 8389501029) (lf 8389501029))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 6862900447727854010392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 9297996777246626889772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576213) (lf 7674638245168773726220) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 8707655929791062081578) (lf 4630585349)) (node (lf 10671579287) (lf 13087637548) (lf 10671579287) (lf 10671579287)) (node (lf 1663171) (lf 116553870016540) (lf 1663171) (lf 1663171)) (node (lf 8389369885) (lf 900818887963639860) (lf 8389369885) (lf 8389369885))) (node (node (lf 5033271307) (lf 3195179) (lf 134156257230956) (lf 5033271307)) (node (lf 102815948431499) (lf 954870336271843392) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 94568603549726) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 14161117196) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 3490135) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619585683) (lf 9664462864) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 837768490630152232) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930598572) (lf 1099008065611399276) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954862087250813060) (lf 918841536031588368) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104749883086422042) (lf 7527046284777389129752) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827033) (lf 112162266251316) (lf 1827033) (lf 1827033)) (node (lf 974951) (lf 7674611224670521081870) (lf 974951) (lf 974951)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 1062950678941237296) (lf 13221798021)) (node (lf 303139) (lf 12215148598) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 14227767324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315920) (lf 9371846809433940754486) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42333143932939) (lf 3424567) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416805) (lf 1144030866671910996) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 116558836432926) (lf 44535388872717) (lf 44535388872717)) (node (lf 860233) (lf 1062965521542905892) (lf 860233) (lf 860233))) (node (node (lf 114908697059465) (lf 3309923) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025331) (lf 9297978747454954586128) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750363153) (lf 900822184887795752) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449976937) (lf 8781397851398063046664) (lf 7449976937) (lf 7449976937))) (node (node (lf 12282224791) (lf 900827138058944536) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 6862999526919656341528) (lf 35738356244511) (lf 35738356244511)) (node (lf 729173) (lf 109963645616186) (lf 729173) (lf 729173)) (node (lf 8523849851) (lf 1098979474081218580) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11208417415) (lf 3293461) (lf 9003056039848619868208) (lf 11208417415)) (node (lf 1026919682631049378) (lf 14228676692) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 1135007169977434140) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 1144016568389992506) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787525) (lf 3522881) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 810727101253779472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960662733) (lf 819742000042917918) (lf 130306960662733) (lf 130306960662733)) (node (lf 7181262891) (lf 1062965522348212272) (lf 7181262891) (lf 7181262891))) (node (node (lf 82814444134824463330082835) (lf 3473785) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11437512784544503578646) (lf 10200776728) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1745107) (lf 102266124582956) (lf 1745107) (lf 1745107)) (node (lf 111830139851395719213236274) (lf 8781695088973470040072) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14563877013) (lf 105564055535644) (lf 14563877013) (lf 14563877013)) (node (lf 106115691372703) (lf 837753100017549336) (lf 106115691372703) (lf 106115691372703)) (node (lf 778315) (lf 139651399532616) (lf 778315) (lf 778315)) (node (lf 9372081034555501134010) (lf 7674638258362913259556) (lf 9372081034555501134010) (lf 9372081034555501134010))))) (node (node (node (node (lf 1204359) (lf 17114816703) (lf 8560081975002093977638) (lf 1204359)) (node (lf 51129237020685) (lf 548904) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575601) (lf 927828389891653660) (lf 12953575601) (lf 12953575601)) (node (lf 2056347) (lf 9297978767246163886132) (lf 2056347) (lf 2056347))) (node (node (lf 110510650499205) (lf 3227941) (lf 129755123646526) (lf 110510650499205)) (node (lf 57727112241161) (lf 918841538581725238) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 116554675683356) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 954875277631717452) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124972175) (lf 3359055) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439284441139) (lf 94567664025616) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858267791) (lf 12080021544) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389500973) (lf 16376291444) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516071190675) (lf 878285499884830736) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719541) (lf 9371657641756916432920) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 900814489917128748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 936849886958714892) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1098979475557613610) (lf 2483200005)) (node (lf 12819095703) (lf 900814488306286627) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115941660810297348) (lf 11543085084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 138553297895628) (lf 927840485727911988) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 10403029131) (lf 3178801) (lf 8781713142954398154832) (lf 10403029131)) (node (lf 1053944578930204834) (lf 954873085252239432) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7181279307) (lf 7527046288075924013086) (lf 7181279307) (lf 7181279307)) (node (lf 16577798375) (lf 950349691261059092) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 3318163) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929043885775664726162) (lf 6862999522521609830416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465225) (lf 98962489376808) (lf 5436465225) (lf 5436465225)) (node (lf 1135037413527748780) (lf 6493893499862860808200) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1677910023) (lf 1144021517400522768) (lf 1677910023) (lf 1677910023)) (node (lf 105015911211163) (lf 9371720692151699734552) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728711) (lf 138550545711156) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 127552879132686) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 107763951239216) (lf 2617319431)) (node (lf 1351843) (lf 12483584058) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 819754091852234780) (lf 5302198343) (lf 5302198343)) (node (lf 827459) (lf 1144014369366736950) (lf 827459) (lf 827459))) (node (node (lf 42334217707533) (lf 3391803) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292621) (lf 684626310076760080) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 6715425577628246376478) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542600) (lf 14966636582) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731940489) (lf 3375473) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 9297996761853464100880) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858316945) (lf 1144016568389681192) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449944113) (lf 8560081958509419560968) (lf 7449944113) (lf 7449944113))) (node (node (lf 10330573011789929414664) (lf 1135014318682636312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 7822230218754297856024) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288921) (lf 12483035194) (lf 6510288921) (lf 6510288921)) (node (lf 8523833459) (lf 134150351650836) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 40133852209159) (lf 3490073) (lf 129754318340146) (lf 40133852209159)) (node (lf 1368103) (lf 1597536) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1135009369000722460) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 9371846814931498893376) (lf 1925315) (lf 1925315))) (node (node (lf 918813498284261508) (lf 3227973) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055115281) (lf 918813493921284112) (lf 26941055115281) (lf 26941055115281)) (node (lf 130305886822541) (lf 7527109338470707314718) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 1004407182454145074) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 900803493189877784) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 116559775957036) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 828743704692031500) (lf 16846315699) (lf 16846315699))) (node (node (lf 14563877001) (lf 116559171977244) (lf 14563877001) (lf 14563877001)) (node (lf 140200551866551) (lf 7600959361861928157208) (lf 140200551866551) (lf 140200551866551)) (node (lf 614427) (lf 138552156323916) (lf 614427) (lf 614427)) (node (lf 1711436586065756252) (lf 97867541135396) (lf 1711436586065756252) (lf 1711436586065756252))))) (node (node (node (node (lf 1335435) (lf 9408965512754617893054) (lf 127554489745446) (lf 1335435)) (node (lf 1279072873654468620) (lf 109964249595944) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1581241) (lf 1144001175226662940) (lf 1581241) (lf 1581241)) (node (lf 6510321741) (lf 7527109350565335220276) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379382255801213173892) (lf 3211559) (lf 130855037943876) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 1144021519950659638) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 810734797835272222) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 1004392885984198664) (lf 16443613413) (lf 16443613413))) (node (node (lf 7600770206283894702214) (lf 3539279) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031319406406334308386) (lf 98965710602256) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532684431) (lf 13422362664) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639757) (lf 1071972722542493758) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108257235077) (lf 107212047712272) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532897460) (lf 918817891967893528) (lf 105565532897460) (lf 105565532897460)) (node (lf 729111) (lf 954857685445673004) (lf 729111) (lf 729111)) (node (lf 1135041812513980596) (lf 114358605185036) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 127554758180906) (lf 10000343173)) (node (lf 12953313433) (lf 1135001672419213347) (lf 12953313433) (lf 12953313433)) (node (lf 112713432342661) (lf 94564442800156) (lf 112713432342661) (lf 112713432342661)) (node (lf 778271) (lf 7379535399074901999670) (lf 778271) (lf 778271))) (node (node (lf 11476787339) (lf 3195187) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 927853686511222860) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 9371720695450234617886) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 950356289404665892) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750796) (lf 3473761) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 7600869285471334072336) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 864791188308672552) (lf 5436465169) (lf 5436465169)) (node (lf 8523735119) (lf 828752500516749320) (lf 8523735119) (lf 8523735119))) (node (node (lf 3691241495) (lf 774708756306296856) (lf 3691241495) (lf 3691241495)) (node (lf 855786745484361882) (lf 105563317338136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826967) (lf 109963377180726) (lf 1826967) (lf 1826967)) (node (lf 1144050111280365750) (lf 9003056021156922195982) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4765048839) (lf 3293455) (lf 130853695766576) (lf 4765048839)) (node (lf 1351717) (lf 12885450816) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 98962489376796) (lf 13893181639) (lf 13893181639)) (node (lf 876611) (lf 7822284280641524072506) (lf 876611) (lf 876611))) (node (node (lf 81000833945388945089052676) (lf 3244351) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 6715299469142098378768) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 7822230222052832739358) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638233288) (lf 116010826203184) (lf 15638233288) (lf 15638233288))) (node (node (lf 14026940557) (lf 3359091) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319140) (lf 7600923328666862616592) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 941365585509941392) (lf 105559559241768) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7315529777) (lf 107761266884616) (lf 7315529777) (lf 7315529777))) (node (node (lf 1261056275853246472) (lf 10939072540) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 69823216672799) (lf 6863008534118911098904) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368585) (lf 112163071557696) (lf 14564368585) (lf 14564368585)) (node (lf 16980599027) (lf 7674593222366639472676) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 40133852274697) (lf 3440925) (lf 15570763880) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 17046683715) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485877828) (lf 105559559241756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 9371864829330008408128) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3293511) (lf 1171471) (lf 1171471)) (node (lf 3288702993) (lf 86871082516496) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 7379562407478526738462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846250155) (lf 127558315606120) (lf 16846250155) (lf 16846250155))) (node (node (lf 46730922074131) (lf 3441021) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802505339063) (lf 83569326391320) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 6862999537914772619308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679253) (lf 6493992581253686394892) (lf 7852679253) (lf 7852679253))) (node (node (lf 1269787) (lf 139648916504604) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689398) (lf 9371873814539030609944) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1810643) (lf 138552290541646) (lf 1810643) (lf 1810643)) (node (lf 16980599021) (lf 104464611000356) (lf 16980599021) (lf 16980599021)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054703836) (lf 134151425392676) (lf 77978150488493595035746308)) (node (lf 3959676955) (lf 878301993499017246) (lf 3959676955) (lf 3959676955)) (node (lf 21475369022) (lf 86864103194652) (lf 21475369022) (lf 21475369022)) (node (lf 2056415) (lf 16912449632) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605869319544422404) (lf 3408159) (lf 1044949475108126800) (lf 79791760605869319544422404)) (node (lf 1035927981061849222) (lf 918841538447507508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 927853678659469340) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 7600977402648716738632) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789794823) (lf 3244363) (lf 43432789794823) (lf 43432789794823)) (node (lf 11215908654132547092496) (lf 9664004112) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 61028331806735) (lf 9298077834343338311710) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742797) (lf 14161674320) (lf 7315742797) (lf 7315742797))) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 86871619387416) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771093) (lf 9371756731943835041836) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852433461) (lf 8707628891700623392780) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 872488965) (lf 2080960) (lf 8707908129171172032550) (lf 872488965)) (node (lf 10551960982613777399822) (lf 138551552344104) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 105557411561500) (lf 614467) (lf 614467)) (node (lf 6241820701) (lf 7822284277342989189172) (lf 6241820701) (lf 6241820701))) (node (node (lf 1138699) (lf 3457321) (lf 130857453863016) (lf 1138699)) (node (lf 10994520700901422022666) (lf 900827140743299136) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7969930299079227113608) (lf 86867861372958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369543845) (lf 14966390792) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3490133) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602945179827) (lf 112159850332176) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 16912449576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 1062965524495695952) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087250813074) (lf 878301992559493136) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638576115755) (lf 6715389545532692463640) (lf 34638576115755) (lf 34638576115755)) (node (lf 974871) (lf 102266661453876) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 8707800028486463782924) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 855785096081817648) (lf 13221601413)) (node (lf 12886196376) (lf 12080144436) (lf 12886196376) (lf 12886196376)) (node (lf 125908377182341) (lf 13422362652) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517712) (lf 7822284278442500816950) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 3391797) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 113262784675918) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 109961766567966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 1004407181514620964) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 3195235) (lf 97316511015053) (lf 97316511015053)) (node (lf 1387172460461703188) (lf 7379517363785671557136) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53331750395921) (lf 100062001020968) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407344877774) (lf 828753600028393480) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10671546515) (lf 878300893584719896) (lf 10671546515) (lf 10671546515)) (node (lf 9224227823600260169882) (lf 10201333784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 138550679928886) (lf 1777753) (lf 1777753)) (node (lf 206716105719896) (lf 96766955749396) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 10134610055) (lf 3424531) (lf 8781587024572645507120) (lf 10134610055)) (node (lf 99517413499013) (lf 13826023502) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 918834384642424860) (lf 15503777927) (lf 15503777927)) (node (lf 1876163) (lf 954865382027067450) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787531) (lf 3440961) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062946280693907620) (lf 79167521783824) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301381) (lf 7379517371482252951582) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960523) (lf 950373882396278832) (lf 7449960523) (lf 7449960523))) (node (node (lf 14027202705) (lf 3408249) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680295) (lf 711652306021744664) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 138546787385384) (lf 696403) (lf 696403)) (node (lf 1657385142991847472) (lf 134149546344456) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 101715094462601) (lf 100066497314844) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691405495) (lf 9371765728147973521432) (lf 106115691405495) (lf 106115691405495)) (node (lf 761931) (lf 139650862661696) (lf 761931) (lf 761931)) (node (lf 17114816699) (lf 8707628904894762926116) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1335429) (lf 14093884494345342271550) (lf 828759099599880230) (lf 1335429)) (node (lf 12550627475) (lf 107212987695134) (lf 12550627475) (lf 12550627475)) (node (lf 106115691389105) (lf 837756396002066460) (lf 106115691389105) (lf 106115691389105)) (node (lf 1728667) (lf 7379517383576880857140) (lf 1728667) (lf 1728667))) (node (node (lf 110510650499207) (lf 3522847) (lf 1099005864776204392) (lf 110510650499207)) (node (lf 57727112241189) (lf 1144021519816441908) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 1144026463994478620) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 954873078608461896) (lf 7852564549) (lf 7852564549))) (node (node (lf 113809185431691) (lf 3391821) (lf 113809185431691) (lf 113809185431691)) (node (lf 105564995944592) (lf 900799095143464976) (lf 105564995944592) (lf 105564995944592)) (node (lf 100949364644900102929432590) (lf 1134993975838244894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315693645) (lf 15839420524) (lf 7315693645) (lf 7315693645))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076626847213796245654) (lf 7526983234382605828120) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 9371783753541599313964) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576181) (lf 8707655913298387664908) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 828760199379959850) (lf 1409392645)) (node (lf 10671579279) (lf 810742494416699427) (lf 10671579279) (lf 10671579279)) (node (lf 1613893) (lf 6442778652) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 9298059832039456702516) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885804043) (lf 3244331) (lf 8560226106682844512324) (lf 2885804043)) (node (lf 129205167038635) (lf 105564055797824) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 6641602572536254922782) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 14966423564) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398543) (lf 3359067) (lf 44533509398543) (lf 44533509398543)) (node (lf 133603213631667) (lf 138548129792016) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 864790088797028392) (lf 5436465229) (lf 5436465229)) (node (lf 1067481769849749676) (lf 5239505895649074839560) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 107212048171024) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 7822194189957278826520) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777863) (lf 113261777895476) (lf 1777863) (lf 1777863)) (node (lf 974903) (lf 96766553096206) (lf 974903) (lf 974903)))) (node (node (node (lf 7231862348606289805445) (lf 3178765) (lf 1071957878195994672) (lf 7231862348606289805445)) (node (lf 319523) (lf 12214362166) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 786460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 9298113876334496874550) (lf 843877) (lf 843877))) (node (node (lf 15944059559941) (lf 3506487) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926672416781) (lf 138551552344160) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 10603986974) (lf 59928820162573) (lf 59928820162573)) (node (lf 860201) (lf 1071972720797663268) (lf 860201) (lf 860201))) (node (node (lf 11879456911) (lf 3342691) (lf 11879456911) (lf 11879456911)) (node (lf 99517816152213) (lf 7084387473004291375120) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436416017) (lf 918836583665713192) (lf 5436416017) (lf 5436416017)) (node (lf 7449976913) (lf 93467615510536) (lf 7449976913) (lf 7449976913))) (node (node (lf 12282159239) (lf 918841536568459288) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956091) (lf 7379508360984463310872) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385241) (lf 112162668904506) (lf 5973385241) (lf 5973385241)) (node (lf 8389615731) (lf 114359142055956) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13356032135) (lf 3375385) (lf 8781713125362212110384) (lf 13356032135)) (node (lf 1026915284114751620) (lf 786467) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1144014369366392860) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 7527172407557188288576) (lf 1892547) (lf 1892547))) (node (node (lf 112711552868493) (lf 3547567) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 819734300642738192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301325) (lf 9297978755151535980574) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 1071972721602969648) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 810731499300290584) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 105564659515436) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 6493893502061884063756) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715094446217) (lf 107215269134364) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117047) (lf 9297996766251510611992) (lf 140200686117047) (lf 140200686117047)) (node (lf 680011) (lf 113263388508236) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 8560081973902582349860) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335431) (lf 17114783935) (lf 12349390886) (lf 1335431)) (node (lf 1279038238836817932) (lf 1597480) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575601) (lf 954849988058529820) (lf 12953575601) (lf 12953575601)) (node (lf 9224371956932425629850) (lf 9371765743541136310324) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370117) (lf 3309861) (lf 114362363281476) (lf 110511187370117)) (node (lf 26940786647049) (lf 954870335600754742) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906181) (lf 1135023662652096540) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 954876377143345230) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124955787) (lf 3440975) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439150206995) (lf 6715389541134645952528) (lf 32439150206995) (lf 32439150206995)) (node (lf 131405666967695) (lf 12214255656) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315497005) (lf 16376389748) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235091) (lf 107212047613968) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107974297) (lf 10200875032) (lf 101717107974297) (lf 101717107974297)) (node (lf 729171) (lf 7600977387255553949740) (lf 729171) (lf 729171)) (node (lf 139104664330421) (lf 1098979473544347660) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 104465013653546) (lf 4630683653)) (node (lf 12819095695) (lf 918828887084204067) (lf 12819095695) (lf 12819095695)) (node (lf 97926681115943859833552900) (lf 810742494416699420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 794719) (lf 954862083492184116) (lf 794719) (lf 794719))) (node (node (lf 11476770955) (lf 3211569) (lf 8781713156148537688168) (lf 11476770955)) (node (lf 1053936882281627786) (lf 109964249792584) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5167996939) (lf 7600833264370896437278) (lf 5167996939) (lf 5167996939)) (node (lf 15638257863) (lf 14161182740) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 3375457) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061900174174208146) (lf 7084360451406527102992) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523123217) (lf 1135006070465789992) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 78074452492296) (lf 1957999) (lf 1957999))) (node (node (lf 3691192343) (lf 107212584484888) (lf 3691192343) (lf 3691192343)) (node (lf 138001528610987) (lf 98966247473176) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023635) (lf 139650057355316) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 129751902421006) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4764803079) (lf 3162383) (lf 114361021104176) (lf 4764803079)) (node (lf 1368227) (lf 12482797626) (lf 1368227) (lf 1368227)) (node (lf 6912811079) (lf 837768490630152220) (lf 6912811079) (lf 6912811079)) (node (lf 876647) (lf 7379562422871689527354) (lf 876647) (lf 876647))) (node (node (lf 42333143932933) (lf 3506491) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577771) (lf 6346364587667236257808) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827885064449117683724) (lf 6862999530218191224862) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638249700) (lf 1004407181648838694) (lf 15638249700) (lf 15638249700))) (node (node (lf 97316510998665) (lf 3457393) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025317) (lf 9371783738148436525072) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912858284177) (lf 900825483422728232) (lf 114912858284177) (lf 114912858284177)) (node (lf 7449747505) (lf 97865662087176) (lf 7449747505) (lf 7449747505))) (node (node (lf 1261056275853262868) (lf 1144021517937393688) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638576148511) (lf 810731502253277208) (lf 34638576148511) (lf 34638576148511)) (node (lf 729161) (lf 138550948364346) (lf 729161) (lf 729161)) (node (lf 8523833403) (lf 6494001601647080685604) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40134925950983) (lf 3522841) (lf 134152364916786) (lf 40134925950983)) (node (lf 10846928731713944436742) (lf 16912769148) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 48933166948361) (lf 918839882200645660) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 7600977398250670227520) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401546) (lf 3293509) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288703017) (lf 79171279880208) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629901) (lf 837756398552432670) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846282987) (lf 1728696) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 918817891967795224) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 11543511084) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 81373255860236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14564139161) (lf 116561319460892) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866527) (lf 9371846792941266337816) (lf 140200551866527) (lf 140200551866527)) (node (lf 1007643) (lf 139651667968076) (lf 1007643) (lf 1007643)) (node (lf 1711436586065690716) (lf 12349374500) (lf 1711436586065690716) (lf 1711436586065690716))))) (node (node (node (node (lf 1597579) (lf 17114833089) (lf 129753513033766) (lf 1597579)) (node (lf 1279072873654419468) (lf 112163272884264) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581233) (lf 327708) (lf 1581233) (lf 1581233)) (node (lf 8389402717) (lf 7600896326860307644468) (lf 8389402717) (lf 8389402717))) (node (node (lf 900799099506311300) (lf 3227943) (lf 127557308317776) (lf 900799099506311300)) (node (lf 10920940892388331929636) (lf 864793393975787578) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 119311039013001) (lf 819741997224230942) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676933) (lf 950356287525617672) (lf 15906676933) (lf 15906676933))) (node (node (lf 927820697673220230) (lf 3375445) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031301390908245950482) (lf 100065222246416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297862) (lf 13690830888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639725) (lf 1071979319612260414) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136316053) (lf 774698303698001936) (lf 117110136316053) (lf 117110136316053)) (node (lf 864792845495992472) (lf 83569326489624) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680007) (lf 1135001672419639340) (lf 680007) (lf 680007)) (node (lf 1135041812513849524) (lf 127552744914956) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 129753781469226) (lf 11074084997)) (node (lf 12953313425) (lf 1135001672419401772) (lf 12953313425) (lf 12953313425)) (node (lf 125908377215173) (lf 12080021532) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827023) (lf 837769592691966006) (lf 1827023) (lf 1827023))) (node (node (lf 13624270987) (lf 3227955) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131685) (lf 954875284275494988) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 98966650126366) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1004399484933111844) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750792) (lf 3490145) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987412517) (lf 810727104206766096) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 900819985864507432) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 90169080578056) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268893331) (lf 774702703288090648) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078634) (lf 109961363914776) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023623) (lf 112162400469046) (lf 2023623) (lf 2023623)) (node (lf 1693418338862825560) (lf 90169885884436) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 9597689991) (lf 3440913) (lf 134152230699056) (lf 9597689991)) (node (lf 29140078370853) (lf 13087801408) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 1135006070465789980) (lf 15503794375) (lf 15503794375)) (node (lf 106994141370981130044981282) (lf 864793389479493690) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3277119) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 6862873421732043227152) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 810734800788160542) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 122607895969840) (lf 1925227) (lf 1925227))) (node (node (lf 114910844559501) (lf 3178869) (lf 114910844559501) (lf 114910844559501)) (node (lf 1098979476296319124) (lf 864770299735310352) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 114912791199888) (lf 918844280247222312) (lf 114912791199888) (lf 114912791199888)) (node (lf 7047094321) (lf 114358336749576) (lf 7047094321) (lf 7047094321))) (node (node (lf 10268893333) (lf 13086556188) (lf 10268893333) (lf 10268893333)) (node (lf 11732417495893935570974) (lf 7084369463003828371480) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14564368537) (lf 113262583201856) (lf 14564368537) (lf 14564368537)) (node (lf 16980599019) (lf 8560036937906308562980) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 40134926016521) (lf 3473693) (lf 15839199340) (lf 40134926016521)) (node (lf 127005875298439) (lf 17047249022) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135164195684672269221896) (lf 918844280247222300) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 927847082797678656) (lf 1876069) (lf 1876069))) (node (node (lf 17043571204107) (lf 3342663) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416572945) (lf 6641539514444890226704) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898132620) (lf 7527136360068471586846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 14161526846) (lf 15772246187) (lf 15772246187))) (node (node (lf 29139004465171) (lf 3473789) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 1134990677302804504) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 7379508371979579588652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566565) (lf 90169349013516) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080612379) (lf 139651063988252) (lf 2080612379) (lf 2080612379)) (node (lf 1144019871287689374) (lf 954846690329395224) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810635) (lf 139651802185806) (lf 1810635) (lf 1810635)) (node (lf 139105067245805) (lf 107763145932836) (lf 139105067245805) (lf 139105067245805)))))))
set_option maxRecDepth 524288 in
private def p35347 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19162e8854b0c89489608a90eaa44715c430b5221a17e009290fc5a3090548760c2821aa4371a6c13650df8f9a437c86352198ba2153432352178c4247328f3c8e311d6261c4a08885127e479c1125215a39a06cc4a18225111f23bc44748cd92d62332909c6210baa47340eb92119276483e4b58872a1bf437c8e751a9a3520892906c8e311d6261c4a08885127e08942f58648a34f469c4c251dfa3be2212905c7e50fc619f2904c0430346481e00d80f8a3b315c43f18776911b22348ec8408a40b19043f383f71039480e08a8520a40315b43178590a3ff15b42c851fd887216328fdc0c7043947e603981daa3ef15b42c651f5928224fa8f9c173066547c68ee8648a3df081410d51ed843647ae43d8870a34307fc0d991a10449439687281d6a38706cc8e151e98396029623085c48147028c00480a4a3cf1674324487d8ace21f28f2c3230779478e3e987f4a3c30c8c1e051b98c7646e28efc987126d46e63248937130e22144c291b8a377173c2b391ba91a323bc46851dd880e476e49f91d9928223aa8ebc93723ab261c4c251d386460e328e8c63b0f620f4c40651cf8c761ec41ee880ca39b175432451cb901a26144c388e3080d472610387d3238f18f40de831507ae0ea446a897b110e08928e2c97b12f1470e31e83cd040e0892491c97d124615fa490c93921912406490897b1201248e4b58922a383159c2e4857f237f43ec86451bd92f225ec4c451bb8afe075c490897b10e146e611285a7101921f62bf892312d621f410d51b78fea1924879d0f312f146d64a0888ca3670f2411251b1a1ea086a43dc97b10f546be3e191ad927e25044b751ab87a243348d4c407110a469e4c388e2a34b07143dc838ca3471f343fa51a1843622144c3887884c700e4131519f8c5e10e42c7519d8bb6076a8cdc0b70e69466636186c10b89465e37d8744850f095c3618286a2ef095c1ce83810b8a1b0c8bb51958ce619dc0ba8336a32719dc33580630509464602180f8a31f25bc43ac94110e9463605b80f2a31722ec44851898dea02dc16e82b881f7030430b40f781ee002c07d51878dea0ad28afc25b0ee60e1c8af51858d721b5a8bdc25b22f5460e351879ca3031ba48bc517f8d7244da8bec0670b8945ee0b98353223145e605782a8a2ef01bc1425175817a0ada21bc42309a210da8b9c8ab112145c612d834d0ee20cd247bc93511ed45be44d8890a2db03e48b5c4e509ee185a8b4c45f0959459e02181a2881f103c188516588c200928b1c4230af210d28b0c25b0cd619cc8afc289002a0ce28aec25b0026006c144866d0671456e054812701b5456635b86d6a2af17742e251558d2a1b5a8a9c04b0b1606aa8a8c6970dad0a1e0378286a29f1bbc396514d8422083c012485192ea2142415c82b000d452e0938306a293083c1e051318d6644c2416c82d000d451e350872ca28b1bf430b4451885213d4228514388461a3c2bc843689e717742c844e389e6138c30b514190d222ee4b988ba90ef076c421c84310ed44fe30884fe92c31e2c0c9883912c144f62148450a27701bc2e251398606346a89bc069050944d61408283002619ac15d489b92e6226a4a7c255009a1a9c138489f8d661b5a418c831113d20f632f883d129d44ce215806b0a3a1af4234513190321d12379c6f10de6185a897c67d004a09fc33e80250f76073c1c8512d80360ab419b512b8ee21e72456c89d12ea22b288ec255225209bc3308663223944a6004800b050a19ac15b48c18dea0ada41ac8351181449e455884ea24b10a402686a70899448e40c882690db10a402686a7089d20e641c886c915725cc45551218dea1cba88fc89d117b25d445e400584a60014028831f06ca0a1a88ec28500260ada281c5b3072113f628185ff09f9215649a8854a237214c47ac96311e944663b88336912b095402686a704dd1a364b18894806b1a3401a8264a22f1bfc06182b8929320c44a4865ea22b02f439ac6fb056d1cc639886630e69444e128805904f544464c38884a21f1a6436a510d8ee20d443d0510b80aa1ab413d51098186185a883c7710d2e1e6a651c7ab0f8e2416205884192d225ac473483f8d9a1b3c65141d992da25bc41f8841120a21d424185a503b144164b686dd92b2241236dc6dd0cc21b6a7a0c29305163d02874c63f21d1122624b84890b89440e37d8746a2031bf415b508da2021d7c3ae908ca203412c3ac904ca1ff1bdc3a146f98fd61fa433e44afa1ba08e41058024895312bc2d784a88def1be437b8616a1fb17840fd50fb927243e64bd8920a1ef188410c864721eb21ec879c97b127143c625984d4a1df130c29350ed8c8217144088616903719042e2881b0c2d246e420891aa1d718fc22e84bd0aa61482874c45d0a49439e3f088068e971bec15d47498e9619ac3a450e5910a261c43750e38c7a081c3eb822721c3203486fc88d1282263a1dfc20507510ef61df8615077943760e382090471436e38e87230cf94366182854921af034c09e50cd8c7a07fc86650d58e3e1c9433e50d3862a0db21a3c315068d4346211854b0a8a10ca867c5db0f8543361e890c6a1971d4c3a790a4a19318dc2e4861b0c91431e0de8224a18b18742a384d4a18718dc2a885d50c9943062ea8644a17f02d405c8616a17b05cc19a50bb849a098a85cc04301e9) (ReplayFast.packedGroup 6 0x242c25d445b91fa116a433c8fb08b5219647f845a82db219c0b6483b90ca05b2003c83b000d20ce4198006905f20bc003532b8f5649f63eb820724f9191631b8644a65306f4112c63d0449191e31b8646a64f006c19b51fd8bba18bc8fe480f8c76203a867c7af219d4a463189290a3e7096c8f9515f8d82457a8a1c037228546061289180a2eb09648ba513784ae44da8cdc25923354436352910ca233096c88c53258d7e440a880c259220143be31f90ee8e9709643a5427384aa09ca138c25504e111262148448889f10a422747778ae21dda0bbc57302ed09b612a826c84df0954137426b84aa09aa144c25705110ace12c82b2850b095c142428384ae0a0a140c257050116562b685948b1f15b42c745938ada164a263c42d098d112e214844aa17302d485c444d88521132290c63f0a4111a621584688577096415d42b584b20ad215cc25905710ade12c82b68a4718fc291451f8c7e147a292c63f0a49149e31f8526903b190440e433784b60cda19cc25b06710cd612d83348667096c19950bd84b642f293ac3f324e947663d991d8a31309648c4517f84ae45fa88bc259222d4476169911ca1bb190c86e52d98a864b62991c041013508e63218238a643117c2e2531f88ba155c25641a9802a06a298ec1b72183175431b81db2422430298dc4bd09fd21de43b8942a633156425353178cda1b5a948c56d0f264a4298ac63f08ba1712989c3431fed248e3c48922a6230c0c3b3530f8c5a47ba986c789261947360ff90de922726044a089129247159c3168922927f249c4c046d98d361b62491c7f5031a248a480c90108f921ce31b91cd127e24ec4a0896b12de21cc97652178c6e485a3e2d24b0f8949462ed862d24a14bb62ed80810da64bb28acc4a9094e1a5c8ac530d8c5a4b0a324c6370c914c2e3d787c2a6131f4c8db5307a31e1f1a982c9670f7d4c0e31e81b304494c06313818723dd486e12a921aa5f335bc97c8d76910b1b3c442528b8c6e4a2a97fc17903a54bf60bc91fea3530f348d4859d11094bee3ef87dd0cf94be668992af8c6e4aba97bc6030c2a201a481c96b12054bd690881d2a5e721cc4b588e7080d4bc64a191ef110723bc44152ef8c4e061c0e991eb23dd4bb696581da9b3314ac6cc51cb8c761f5c8e552eb8f8e25944c2c9870c76261440651f18c6e0f3c8f848bf92c622fa974d1ad0f8d4b9e3eb863b07b21ec440652e58c421f5c8dcc20507b646e4971c59d0b364382970c7d707b248ba96fc15d09f14b762e987d707b646e2901c64308ba155c90152db8f5e1f1a96cc6d300fe4b5e2188484a45b177c91652d581da00922bec5670af94b4e069821ca5a312cc26c458d8b1a47f421f872ea53b061494e840ca59f0614313878723754b360c391ba911b18f444648858c7a102c47188e7130e25ac4428969044a4b2e2d387c6a59321ec472485f920625ac42f52c788aa120a934c62b24d121f6313887ca58b09541ae52c3831a21f2960c43108f94afe02481a4a57b063410d52bb8c06201a952c35d254a0d7a95cc7790b2120de0038935106d4a4e1fa9292a56f18840ff92158c7a4852916c79724594ad6108873584b21cd2959c6950cf94ac60d981d6a55f48d449f894111d64ab6180840c8b2315b43188590a36718f43d385a723660e32955c07b03b54aa60bc821aa18f18f41ee90c6a54f159c0bc857ea54b01241374f4d82f2031c10c49279282249a431c8ef10c53d0e7b68f43051e3d3248ac98712294a8e0698d72a5431f848f048c1807603ca0eec2591181074e0ee859d03a54a7e2fb85e904354a760eb929ba41e239a94cc5670b9a06343c386270afd47f62b691fca33f15b48cf529791da103294ac3d3080d4a1e31b928692af25644ab529386464a0a8edc63723b54a4621f858ca51f1b3c3e344f38ada18c43cb84f2a22b1ee488a9204a477173c91d522d8ada18c4916528da08a3d6414b8ff6a51748d4944c93f128223ac2065287a3ba48d28edd1db24694a160c3821aa35318f48d45283872e46924bcc56d24590e2e3e1838b12f14a068e288e4a4ff18b40c2921d23d6075a88ac7e707ea083488a9274a4fb0f6c870c63b21c149862ed9260a4f7492c3e152798f9a49ca928c567030e494293bc1a10332009293ac643039a083411c52738f0646da938c07d0d9a120a937c205243949b62e085bf071949ae3188806a4d3034c10c5267897a185a932c6130a01498e0cb8024a35f174c8648787235d49860eb918f0f85497e0c686270f0e21f21c5c97b12cd0e261c485c30715497644089411301496e3138187036646ea92cc7d324af1e0c3fa521fa43e1efa870d0e10449495630086030781494e2b392518f0215fa8e5c7ab079e472a446c88d0449469e8d38408a49f0fd48e9524d8e9a1fc2925d0f912cd46de31b85d30c3e46da924c36d0752232e46588d592f62352464c9871191491e4b387c2a48b47544b2524388aa24a64c389290b5149063d987b70cf9476e8ed840aa39f17dc8e745918bbe1642476c8ef11d924664ac8918a47f061c3c091baa47b1c4c06984d8a477061c0eb50df8c7a0f7486f52398f061f0a91bc7af21a548d62e986210c9148ce31b87af0fae0f6440691d70c91445688a83c2a4630f2c203522f862a0efa916c19f0b2148ae2eb92298d9a1f1a913c32306bd)) (q (ReplayFast.packedGroup 6 0x50d60228272a8671eac3e1486590ca001aa18c69d285f1bbc33e542d80f64302a15c92b11ee10caa14c323284f1f9c1e054258f9a1eac3f887bf0e9a202aa11c6cf0f914f2e08193cb0a1950860818222996306dc0d98b17047e32c26ced421175e17546ce54218b9e17245d8541f872a344c36787c925b61e046c5531d80f64c72a0ec265113323e444c541b8e821cfc33e54198d3e1132a0bc1ff0449505623485c4a8271f4c47d54118f3e503e3c4818d1fa923fe47f896ea7a34f44111540d8af21212a05c66d0f3923661d488d9130550262608500a80f4fcca02d0f50c91500e8fa8648a80302cc07953ff8fce20729fec55727f7117428f53f992724d6e43d91c526b54cc631792010b1e1de42179330a7ef17cc26c53f5921e240c99853f383fe086a9f8c98123ea192a9f7c4b311f54fb630984fea7d7115496e535d8c36172429f843126b94d8e9b1857ea7d31b4c96d53e7a76a201a9f2c4b7096a4d1290fc07f0da6487a9f1c7030ed14f868ef8646a7bf1c0c28053dd865e1dda9edc5af0b8207ea9ecc8e1000d4dde481890f26ed4f5e25e8526a7ab1a9c89e510786b6441c1b153d3923224f29e8c5a50a154f3e29692dca6530f5c1039328a79b1cf4287850d0b4a4f2e2fa8222a79311742af53c787921cdc40e53c58dde1cba9e1c42f0ef247da9d1c0d327454e2e03e938aa78306dc91d53bf8c22201a9dec10312a549ee93d857ea66f01f499b53bb8e6e202a9dcc04708994ede3ba90bca71b07343dc83f9071911fe2ec87790b2a10bc9c6847ea76b184428053b3818e14029d8c7b907f220729d7c4d9122221fa9d2c7ab27494eb648c888a814b019c05253aba5f6185a953c779254d4ea60eb93a78b4e1f0a9d2c73d10154e8e315887b121208642fa84d4a743010c079539fa5321e1c93d539d8f6a0c9c3bb539b8be6202a8e7d11123aa431e8e790c6a7331de48ff47eb841a0c8c93a83c1077a1fac8ba53978f56202a9cac46d0f7d463e9bd918f25b54e4e1068238a723006c0d1535383924d4a9c7c0bd0e694e362d281daa66f1b342428483085e16942d181d50f7e05e499b538b8baa1b3424284830b4a168c0ea85790f7d4e263818764a70f1f5c9c2c7ab10194bf63bc92fca707117429053818fb6209a9bfc4d10ec94df626084faa6f706dc0ed537988aa142a225c04108954dde3c093758d9a487a9b9c69d0e594dc625f8616a6df02cc07c50f7839e43da9b6c1b303fe088a9b5c61b0f0243249b4d0fb0af54d9e310864903fe24dc8888222a6cb15f49b1d0f9127219229b0c4310afa134c4888924a6bf03f4286535d8afa43e44adc9390c8d24063118431120215f248dc5090ec2246c4ad5357a6ae20720e3c1c700494d6e94f87f4a6b31c4c3b253578e6e143a9aac5d50c994d4e1928176a6a31a8c22647a5897a147a3cfc7a50cca1e7a923c5cf0f0218942bf91bb21f2169c923534f8bea142a9a6c1c702ed4d2e37b8746a6930f2411c53478b2a44941b15345906e24aa9a1c69908994d063a68508a597483c48785db259648ea99fc62d23c54cf605b80f8a67749b42535331a6621efa99cc7130ec14cb6487932d265e10bc99bc7790b294cd602686a704e54cce8d6864ca663168c23e532f8d9a1f22996c903121e1b3423e85a30f8d4b762598508a5b321ec4ac52c386460e2291ad1f72433012c2265213897a148226fc4df0c2d48364178852a3d320b442351e788ba12928e0c05f00ca14828d0c1792401461e3bc87f0a2f300f4020858ea26b073c896c0650b8944a63bc81790b25442e0248592a1ef0724012490d89a6142448a890c8b1b15b42c650e38c4e4b0a7a0c6372425261e31b920c92f718f48d049758c6e479a0ecc5d903b1001612b8004895f190c25749738c6e43da4b5c20725b925a62e592d892c7186c8e0495d8ba648ca4acc62d2439254e1ed90e2929b18dc90c42638d26098a4a5c6372469251e32191e8928b096489a494184b2461a49ac24f22f110de345843692670a447a04931803a44b2497c295221523be12c9128806b093401a42278c7a089a13bc24f04ed193631b864c863f094c18f431d84a60c72190c253064109ee127827a84fb093c13e4279849e09e2154c25105510a9e12882a6855709441554433884610ca21ac4230869099612682648a1718e4285457f8ace15fa2bdc5670af5192e31b864a901b18ec406422b8c7a08aa111c63d044508a631e8228901718ec40545118c721442287c6390a1d142631c85088a1b18e42864261849a098246cc8ef11b122a647788a88bf325042fc48ff928223fa440c941110120be4b1882e90d7258c435484992c62122485c975121520b64ba882c91e725d4479489392ea224a488c959122121864ac8860914f256445345a992d616a20b6c96b02d922964b588a4921f25ac4b4490792f6241a41dc97b107524264bd890e918f25ec463476d930e1db247dc9871211234e4c388d291c3238447d486591c2219247cc8e111f112ee49a84ba88b724d422d485d926a2172425c9351095237e4a988de925b25cc496482b92e620aa46dc97311b5215e4b988568edb25743b6465f9296197a496c9450cbd24ae4a6865e9217251c32f45f9926617e2484c92f0bf1241e49885f88b5324ac2d448ff925a16a225dc909097523f648384ba91f7) (q (ReplayFast.packedGroup 6 0x5126a248648a667243c9079480a33f174c2a5933324512c6e2ee91fd233e1de40bc8b1aa90f093c129836e9b0b361449c54858bb6075aa1dc5db287552062ed9481219d520e2f98508a9034bf40eb4b1b8f5e2c6aa3fc69d0f3951e68fb947923fd51f61068244a8f747fc8fb817328f3012c0d154778c02180c1e15475a3320a22a39d0dd28e608e4257861308ca1482a39c5c103961484a28c4c300494ede2ee919e997b19ac36a4bd38086011c2c7483987864edc1de470b808a32f22f7c0b3023d116e2f784b3096a24a4495805708b511c626c84db096a514421a40cd8baa192203ac53f0c3e175431b90c103ae00a4238807508f224a42f7856b09aa134c385892b107203325e7c6450a8a154429c8bcf17a22b6c9128bd2a8e316cc2e084aaa8df433c8d69216a8db11940898520a8d719cc3d0446d88da2196355886487171ebc1c547898f12258a9b1c61b26c5226644c8432a69b08249a65469836612daa33c7290a01519649c9216a8c7145c2af5461836e3d02a2fc03b01e9513e259850ca73f1de493053618b9a4e7a467d44f119e4ca20e3c1cb038d4d062a084b326824d82970d2e111aa2624973545d836e06cc606545b8f5e1eac63748ff91fe1f1a921c63924851f162e687c50afd4b3631381b72599516638987d30fed513e0de944ea8ab19cc39748cfa36a233aa29c7832611513e1eb9236a83f187c1c553f38fca20729ecc68d10a54e2e38c87f687171e0c1c552478f061e0471b51bda37a4e2c923902aa7170afc1658f84a48f0b147c551bd9fd646f47f25245857e0b3481f523d858e416a8dec2c11efd439633687a0835300240d450c78092394635282729b47368c66083db1b71368e1ec83dd198536362e98d8c9b4306cc87293029b3f012c89e4d9d8bd219226c6c5cd0bb62ffa6c5c49d091a17126c4c6b70d6a17126c2c90909b1280e5018646997b1a841718272997706dc0eb4cb9886215f265bc3dd1b8532ce3d587af1ca132c63d587af17cd30062ed890f241e1f1c2d381d69767002c15b4bb185ba07725d3c5eb0bd243824c8c2af0cf923464688990963706dc9304b198f0e1e0c6004b17a48a4b9a56bc7811c290e2e1c59258919706dc18a83d90f624b84465836c819b064c066883694830814316821c947f15443254a3d8c42174ca024a398c424fca4c3c3d1037a261c2034a378c42252c87a93f2946b06140eb4a338f9a0f6c99f91bd101928be1f3832324a9280e4c28936937f25ac5d449bda1f64a62490c07b03a506b643d8920834f06b400681a6933f151c06989728fb31e043e1476d8f021fd2373d33f238a221a056c0ad1ae912de0c28f40815b2e946bb8d6f186a36743b686e7103e12dc11f8627030e432449c90f90afe15f4347877d219224e487c9299084624ec907887b126e475431b81870c4e35bc7a081d32596169c0d881b500e600b436386cd0d9202b43f58d87145e26f2056c42f0846475431387d9137e08143eb80ad0432202c4cf8a3501a61cf42548a370aa628e24dfca33137b086c2fb8203101620dca2947d988462c6c5208d8f040a086406980c9086623e400344cb808a03ca25bcc350dce36741228d77030e35bc40f8627219224e487c857f0afa1a3c3be84b6815b108c8ea86270ace08143eb821911f6202c01980ad099626f225bc42f0846432449d920f126e245409181871e82074c96585a5036206d40d98073005a1b1c36686cf0d92280c65e8cb3010a12a442285290aae1564415892d196e32d425b87390a111db63738c350eda1f645d24951817a00923eccd6f0fb235da47ec94911f91f6611f90c91276483c4a881870fb2074a4dec73d0e724f624a8d3c1162d1f6603d8d128edb35bc122876d176232e46c493c110de44448ea90c7103e36823b6d0c9126e47548888d6f0eda2e145d390c7103e2ed23b6c1231ade32c438dc1871e811b9e6ce8c35289e35d46b7876d0dce2ec46cf818728aa1e044b3887127511b9e31385671ade18dc8648937127224ec49e91d510f643e44878903241e255c4de8bb3147a28fc65d8187253208fc1f681cd0afe15f46c28b190efa1e14a0f855127161fac6c6820512e6033c06980c9086623c447b88ab11b61c6c6d187ab0fae202c47d86e70e7624aa38dc95106ca20243dc838d062626fc3e587d9103a24ac38d87370d921d824dfc8d311f60f8c1d786ed055126f68e2862728aa26f45c28781284a4cfc5da911517511fae1f687ea8edb1db45d88d9f0f9f061c923476da19224ec907876d1b162eca3b6d0c91276243c49c91c521f2242449b91d50c4e159ca2b89bb137e2e145d3823f0f024daca1287af15ae4cfc2bf8bb50f7e15445d4818b07e21f9c36686cb0d9208341e083130eda17cc3e787d1125a23c491e476d8fe21db438987052855515e864893928ab43e4928523da47a10caa29c7391255514649688f0a56b0c8c3f394290f720ef495a881ca28f1bd48a34d8ba782362aa27cd75186a513c5d24da39b464c3c6c7544f9aee46c60c3862703fe46c490b544da1ea485aa25c7710f4151268e78936a88f10b430b54458d4a1e6aa21c94310c604faa20c61b0c8d50fe25e8500a87b170c11c538b8aa24e2aa1dc07d0d9a463aa1cc6ff01860ada8e9c5b30b620f9c8e95437841a4a8295fc32325420d7c1ae8171257d) (ReplayFast.packedGroup 6 0x24549a04efd8a924d623fcc58b089d1fce3f985e90ff13b1690b91d725cd3ae632591df044d3a162f485f724292c5e2ed8b1725b5391e1b1869d06b61dc43cd4bb1904a542c05b8bb12ab9209677195631db51146023869f08a117eeab78ee30bf63b14ab789611d5635bc2fd950b057e5574ab28eda8bf716b44b088950bf620941aa858f06ae3aac3218247072e391c75c8f170af23c12723c6410c863a147408d01174e391a412c961104a09bc024803f1df929de53b8a790cf955be20f9528aadb0d3c1e0556b85660ad40059554aad30adc1e2556784b609641e25565816e2ec2497c24f125d462e8c583209d43018c04d4e9d9d3a3a82ab1c2bf1d89557e00780f8aabb3c4477182cd1d8925ae30e896a904b1a843528824a9830114a6055558cc609baaa9c0b70565553e34d954b808a09baaa2c155049154fe3b58320aa173abca858ec4aa670a641658d12aa170b2c77155078d720dec141517390d622ba790c20726053c6e34d8ec09dfb16f432185ad2a153b0601f826e88030c8c2004ea39d823a8c14d8efc9e33021477dc84b112d3b2e335872e9d57100ca944e9d9d3a3aac14b8eca9d3b0a6474e4ef58d72455275fc4a1013d3a8675f8ea105363baa76bc6b905113b568b982649d771b941544ea9aa9e54ca4b0ced512c2190c320841908012586a83954b2aba3b1c76a89610c12181c2fd8efb2a26557c1e083c306a20b6c4034961aa7e0cec30486070c82190c2fd85ad06920d5c1aa91ff2a8a0f04a898ed71e423aec77a829105261dac0b58ea91e3653dc78c80370af21a3c6668dd31c0a38049728960aa8b19043219544aa7f1904321828305021ae4031954d069254fcaa2c413080154fe30486072aa93b5676a83951df13b5677c83972a893b1eaae82f12a0e3b54763828305021ae4031953f1d963a7614e8e9caa7f0a6414b953e9d8f0bc4768839506f64784aa98ec705320a5c78d951f1d515576aae9528aac31afc141555f8c82190c7058cd107ba371aaaec41f1dc5556e0ca9352aab31cf4625555780d20a02aaac3c12a26555aaa6d5552a9a3aaaaabcea9053a3c6aaaac29d1df9554eaa786410c86379ca9991e12aa233141e98cc0aaa30f541ee8dbaaa9f1904321954f1bb20f54661554f8c82190c1e683cf19a554761ed8c08aa271904321951319a654746e4554baa963be2aa6c29d1d45552e3f786412a93107441155479812314c4b58c42aa8b190c12351e18c12181c8f04ed59d8a3b8c1458ed4aa871ae4a9a4ed1aa063b0476f828b052e3b44a8f8ea2aa83018c142553f85060a0435c80631d5554f60318280aa3f018c35c8284aa0f541c20c9528aa0f1824303950707820c8ca8f8f00aa7704940298082aa73326c6928d29174e345aa9bc12304894f669ec80daaa6b0a1400c867c904b181c2fd8807104909fe13f838eaa6719043218dcb198a0f6c6f351b98c5a1f4c8dc553180aa5452a97c663057554b6031952b8d7e0a12a94c641104d549e2018826aa4b1ba415455238806091aa90c0592a29547e32086431a2e326c1ee8d28aa3b0f5c6ec551b8fde2082a8ccd191a520f6c64d551780b209eaa83d5071a315456357827aaa27190c6d147218e4219f2a88c0590d5a09eaa87c0bd0e9554360ff86210431542e0fd8246aa13174c32654418b925102a83c6410c8634a464d8d2525ca307aa82c6bf226d20963208824aa073bf476f82991d81540614c829b1ea1446e1ae858b06b5037601984332236037247cc4952249213647c884ca9ff02ac15454fd88aa14cc28554fb8ee20cd2a4dc03b0286526a743c5451d0d3a2629785351d113a1e29c854b1d0d53e622184f8a75718cc9d554f789361a64020844ea9eb05c405d8024a9e7174432654f180d25202a77c5d70d9a4fd2a76c62123ba1922a75cf8b1fd60b4482d54e9856a0aec05b82eea9cf010434c849b0899539684490490eb6421aa71c6f50d420b6c3974d618d9e1b346b054e185b2011407c54df8d9a27c2a6ecffb1eb60a3480d54db92ae24f2a6cc6310c6644f27ebc46b0da93d16007801d01e53cee3678c289a631b346984f399e760a64149829d1e713cee79d829b051e3d1279dcfd71e75535e35283570f41535681e9003057e4162a69d0031f3e0b2c82c54d18d9e344aa67d001058a3e72a66c36302e60ce29f0d4cd27c23e141638f7ea7c30b249f054cd9f424014162903ea997002c00d81a4a993002400a81a4a98f08bc05d811a956f1b3455b54c5802e006492054c3807e5306350826e958f2b1c2a5854515612b1e55b8535158d52fe4318942a97b034c0a054bb8d4a09b29f0c2d11fc941ce022826a9fe74f841114f91857e0b0c1608ff320e61c2c7c854b9a17e4e82a5bd0f50439256e43d895aa96b1bec15a4fd7852a3f5aa59c5d30d9e4ba432454b1a89a49baa57d0bf17a603ca92fc5cd24bd1f163c387c4a95b1a84136421f808606aa10bc2170bd6087aa55c809196152a63c18beea94f174c3244bcf979e191aa52c50d0bce191aa51c179276d528630e8646a93f18742a28646a93b011ca4dc0b301e9526605b80f4a92f17542a6807d0c9a48449bd549580921652a49c049009a163aa48c66f0cea1d1aa47d2e90c8d5236336867329171d1c40e54898cc61d1aa40c2890f6e1afc40e4ba7837a1ebc2e983dd174e)))) (q (q (ReplayFast.packedGroup 6 0x46a618086cf2351592e8b284aaa71718a49c556498676491c3c38e98ac8f1e543c7867cac8b1de438190e6ab270becac952c18a824b029e1d12527861132b21c6cf0f81590648287c2ac7f1f9cad283c32c7b1bfc263563b860a1032878c53121e158e636688e086ef0ddc2e256378f061e046d85165885645929e1c69f05cd1f2648789030f924f0c23e43d587aa3762b1ac71709b158ce4838886ac571a5436a519d921e483c46688e1219e52148ce836d06e21dac0b5962aac630bec6bb562f8ef2508ab16c3011a4958ae190911f125d22f644e88bd064110061e28401078558a63db881cac4f1e4c8ff56258f261c94403470fa222475438741d78f5e176c47188e71192243c907836d219e0d040eb56238aae43a2492c919124958861e68dd4ac3f0114ae2540b8cc2502ab0ecff720e20cf47e548d991b2478a3cec6670cf21e723dec66f0cf21ef4aca561b8cce19bc36a56199b121b52b0bc66f05093db6337842b0cea10b47b656158cd219c436b527b8b9a49eab09c0b300be046a407d1d5101d4f5602693d4ac231eac3eb83db25d5583e331866b0dad58361aa960b809209c2b04c7170ed1581e25086daac0b0124ae454cda99a0d72b01c0b3023558060b98336abff1eec3da90d4abfb19a433b872eabf70a04141806d2331424e142806d0719423e84990510eb6423aafcc71705fa03547c7508b8ea2422aafbc0c3057557d62309156a8ab1994a2a55f38dea0ae2af8c25504b20b92736c3dd1b89136e12d832d225d135e26b85e709b5395673683db07ae3952736ce6d07ba38faaf7c797268d57b61819044abcf01ec367918e9a631b3c698534389264d0a929c173078142462e69252a1131a54af39154a09b41348488757211157ae3508270abd31bd439555e78cd61caaaf2c6f50575578e2d885b30719578633186730f39577e0d987ab24c1577602f809aabb7198c339879aabb30e241c881c9066d575e2d68616abab1dc4ad455d38d3a1a7c2ca55d18cca19cc39554138c7a504aae7d1c91aa157363c195aeab9714b4a5055c98d4209caae3c2ad078557163528270ab8738241ed8dd4ab831a743cd55bf8f5e243c46690cf06da1de4189835eab7b483c95555bb88ca149a651c7ab194556e631f845d22ad56de2e9861d0f0e4da2adad0f323c556ce13382ee8a0716c428155b187b64e1aad7c5d30c9224ec487920f27514f2625593c9095156b611180fd0a4d367e34f8d9e923f117448f55ab80c6027a9b4c53f08624da432355a98d4a1e72ad3c5230a4e11742b155a58c821f9c88483c2ab4701f423f5347a68e47faad0c69d2ae94d1e2ee9346a8d7198ca35559f84aa0d6aacec7870afd16362ee858cab37187406655998e061de44034ca3836649f2446c3d5111a167465151a9840e46a29fbc30105f6344a981c7f7130b17a49fb488d8f560f54205888d11c617dc4c2490b8f061c4c3f9470fa70a17dc98147078e1e1c1c48543cf879e469ca284e27ab321e0c3c08e26ab3338a43c38e82a12b425481f83a720e9565e15c866304e55656215856f0b89564e38b8764ab231874322558f8c8215b431887db217d563607280eb0049562e8aa86951d9556261949586997b198c65e5587837e05daac2c1c300e155e682a905f0af23f1a79dc099202a55e24fac4ad094e1a6489e49e793ea27dc012465f93d2279c012408b8d9a3cea044c8350cbd0006044800101151f063e0859b0f91504e1039412a707155c9c155838f721ecc19a4cb98c4632e25cdc6cf0d9a2e6aa9ac2572a69550e12b9542ab031884a2454e58f5e52ca846d08d29c951663149458a38f081c8e352d38c564b4a51ac1b714694aae2ed92aaa847176ca1152298ba248a28c7c5db231d4cbe2e8932ea9ff0b04a7f4e898a723a22a14c697113d48f615f923ca6d717249b5537b87ea50a2470c5db25b515ae2ed937a82db15ac0b6483b8ad620ea25dc4270975219e21388e0884b109443347f98d461fe2abfc6b322a9538605b94e0aaef00fc1355437817a0aca8e9c39523a5098e1f99436849b09341314437806610da3b9c7730ce619b43a387751039431e1ac90c6a523177494854518fae0f3c9c2523f865647628dac313075a0a9417550b18c5a48fa46bc18d21610ea61d488d711aa46d44c495768a4b1494291846528a155f6322854b127a255c3b451578ada455aabdc53308aa1422927c7b9249d55ce032848b08d12436259890ca9fb151c26d95732881501e98685f7124542ce10686430fc218cc30b50b18c361724a035029896653f27a1c429085619bc33385dd1e853f8615b83c2951b3f8454487811519405633786670dad3f863c3878315953d0e36b84a49e733ce47a1829505363f82806c4290cf2199c2ef858f23ee067c3ce4fdfa162418c3a890b29edb1d142934f4b8e7a29fa79ccf6d20520a3480649339e7240544998fdf052e3d2aabcc4290856178425554cfa99e40eaabbc207101b0f6c40685a704490ed61da8616aaeb53a417355638c8215bc2158abd8f72558a559cabd0a5a14fc5594abd957a14cc5585573922224f2ab8c429085602642f084a6a02b3ce47aa8fef051a4052ab7c61b296e5102ab1c1c50b894d660e68390a6832b1455d843115993c5e3d591ae923f043c26185209203115431585d90862061c2be8901123e) (ReplayFast.packedGroup 6 0x14bc480577b897e1c02adac61f2b6a59ba3d1c3510ee21e8a241c3030da204fc24180fd2777114c2d193bb0a4d203610391d522221f5c40652238c82488abbbc6bf232d4d3e0de934e911f167444745eb8bd6192a447c103111e14329e5c1030a765ddc32583c9126e207488889150e6e4f2a113c53b044d5de62a694f2aeef14ec3258227126d5dd635287a2aee70bacaf582e49eff0b3c7bf5771926e192abb7d1df0c9509ce0248272a42348440ea576da18e5814403576b885a10a428044db865e136abb4c7cd0fed3ec639b85089ee73dcc0988fb0aecf15cc2b88334ab7712f4add571d8a965c72bb2c55126393a162ea81b307ba1ec4a248e850bd643829a7c7b121c108a600c801f0856046c2904227922a44440818229044e16949a7559d8ba656726cec5d31b3959c63bc87c08e1f3a140d985d30f561c3cb38491f8aae247abb1c5452e4d51c62f0947103f55d862e992b0aebf1e4c403575d89820312a23c56f288d5d6e1e68dd2a88b51141ad57598aa21932407c80f126d2d662a5855116b15d5e35e8746aeab1b343b057538a0213f425e8560aea315c43d05587865a561aacfc25b2b3d5d3e04890fcae9b12f4291574b8e52201aba4c7872615567630d959cae8f06cca425745a1e61fdaba1c61b0af55b6e1e696daacf312f4b3c8526ae831f4cb9fc7150fed499e31f9266a7a314ec0818915222217dc2f993d0ae7b11142c753d78e6e114c9eb53cd82064f32b9ad3b722f647f29cfd3b723fa05e49cf56918ba61b34b79854b12765a4499653cbae6a4f2ab9dc4bf056d4f2e29d93caae6f040cb9b560985fa5822238c71309ae108c238537580fa4dd2b9cc4bd0aa65cb427f93898e6e4e22b9bd3cb2e6b1694287573385fa1da27aac30300fe3d52926d24d0f7d5cc63c087beae5f01fc241572d897a154c9fd5223897a1d04911572b8a761874323893722222454b9552238cfa1be4911572b89665ca608193d0a94b222c8888919126e5292b93c6cf2df9492e3c3929924961f02b92c32d02ed5b2e31096cb0c8d5c8e3c39441235a59eab90cf6920120a34811571f8d9a55f2a02c621280a5432b8ec5391ce145668fe843922b15c6e2dc81c32441118e23185c4937b26f486457199b121b5ab8bc7c30ef25b0c8ff5715a35a590ab89c6cf25b55c460c3857ea59f06cc967570f8e6e1b342a587610e06201ab86c00f0042068a983c5db0d9e4c1c91d570ba17e03e2b84c17909e55c1e329831cae0b1de4a195703a3fe16542ee9124ae03186c0c487872b5d4f1e3d393c69cdf152c2a28e6eadff1a7c89e56fd85ee5822b6ed6dd080d5bee0b996f9809206aa13dc89b04f51fe602587f8adef300447356f58a96175c318932cade7152c3264d9d92ca36744b756f1974e2dc2b77c17923dd500e2c7935123fd23aea0188eaa5d71eac97556ed8c6603bc3949692add7012413556e9a1b6201aac4c1952b115b9e0bc8972adcb17840ce9302adc74aa48ff4d9da3aa47d46ce56e1838a1ee41fa96df27fe19043f0856d0c62177cab185c5229a1af423485190c2d5b7e12d825707255b76472887b253d5b6e1e88db8911b0c04367888cadb3536c3b3497592ea101ab4fcdf310f65a7a9eec78d27b95b5e1489530920b1b3c48256d581fa43aab69c6cf06021d9ab68c25b04b20ef2acdc93b2b3549ae3cb926aabdf18c4af756cf8f06243c98556cd8f06590ab65c9392d9321ec51c56c7a8da4532b30d6432cc2259ab62c69f0d3a47dab61c17914715b063c1930a923b010c0d2488f923a223c11156bfa4ba1fda909c55524255af63bc8592ad771ebc6dd56b987ae4852b5bd44d14815ad6335872c9d17152c29c8e8aad5f5abc4b756b39316243c3df56b193025abe8fa967cad5b1e0498456ab8ab210e427d517d80d645f23c8c7912739485630f9214ad53017c01247d98b9a1f629f4c5d727d15a9e2e6878126155a963668b748113022418f56a388124b2410e4d9d9b3a4e12ac4c20f2b115a862018822ad3f18ac10d569d925a257ab4dc62b01b20872aaac045016e0b64aaa82b6a9db0f34a7643a9840e0ea2b4cc6252d2f1e048f1487d8b9a1e0443e56958f32110c2ca5693897a155427f569182f23002616c30118590c86190865304c95a3e17c8408ad1b4a6c206568b81a20872b44c7372c995a1e17d840cad0b1c543f9568387a23102b40c069023559fe5e980f4a60711048bc8bd32926013a43fc7130c5a034c2a4821d10fe220c488898326054fae29593eaa28306448a0831eace324dcb3890e0acfb174cb3750918c4a4242b3dc6d30f8159e62da8616acef10e42ee9165011e129a482c9050f8145662ac9158aceb18948f14d5f8d9e1b346af567382f228dab38c5eb0c9159be30f8648acdb590c1809297a52e25c2b35c74727fd4e9e2ce93a6a307163c8c191feacd318a43fb85f309a5599e1828b1eaccb502caf08746acc7307c17f8aeaacc3471448547c98d9a175c48787c90b4648aab2fc87b11ca58ea871c5cd0f0e438a9d7c0d3275e4b4a8f6d1ed290959760c38bb6a1c707fc871565b880620a2b2cc3c90815261e2e98986acaf1b3c3668d568c4710c43114d4d8d9e3532311c5cd0c4615eab2ac1c32be9594eb1f8616ac9359249238e38a6431eec990565185fe3492b27d17903f559363dc83f527fd)) (q (ReplayFast.packedGroup 6 0x603e317843909f160368de82e51add4bd697a8648b0171e1c93d5809a22e1bd407d82b8a6231b3c98851dda3ba485ac03c12503a960162af91fd0ac1600e05a80f499c33434670580184b609641e357fb8ae20cda9fbd3f71ade0bdc17e8b0c99c35fec67057ff817e047a686c7830f0e3432b6dd6db19820f2c66157fd8db641b2bfdc78119b92af63208abcaff3070c8964fe385923f8ab5ac6612d695fdeaed9372afeb372c66283d71b755d5e2e286f72ead5c6e0df971aa48b153c3669062880b0f2c202523d8d6a432e24486daa1234244865909f0e9a4282848d0a3214e1d648554fe59fca491491e902a9fcb3fac80282c31fc912ee10c9269019212ea49fc781267e24fc84857f3a1be381ab59cca31ba950763d596b32b6110ce01c941d08655fc69898fcaafdf3fdc19f9070a6274c4c84157ed8122025cae3c025229a571a95ec627257907960fb81e50b8945de8bb95faae7f1eac8d654a18c5a5cfa879d0f329410efe3e983beafd723ac2045371a6e219f2bf4c06f0509116e3d7845a91b31f4c46c51f18ba647c2971d2e3101a24daa1ed43d10395f9e05b84caafcb45e4a01542b81d203c4012518b94661ee4a8283928cb7108ca1546518ca2196c8c58264afc7574c2ca91ff09ea17749dc57e190321d22befc4c50e02185406257dd857a1cbabedcd8b0db50a1e2d9837f050d0c86457868d117e0c828bbc37f22ed5f6615e830aafaf178499057d58d364612143c287051201b42e250778936443a594c12f0a0e2ca201ac2c700693f2616d8f1a86870d0c7df900706823fd21a1c3431f920cfc7ea434386860cf483b57d383f2128c051419182d60642be8c49d0db55f3e3b5831e9df700b477d8084997307345198615047124962f09165004a0244253450b9972249428557cd80be17babe5c39506464b0c1c686c1226d4df604c85e10c5e10e49db85592dca129c0cb916501ce4df20c7c16b031d5f2622f84aaaf8f1a8c9dc57c586a642f2be1c0150036047abe0c17104255efe677971319512a8665487131949283e5508a99159e2a2c8e48a0e9df73bec12657bd85ce201c87387df0575523e2e9948eaf771884a86887b1272192abdcc6291b095edeafd9584acc31e0cb304ff383fe174c3108ff2ad97174cb6557b59baa36cc8e48e06af67174c9b34eb983fe3ae26c2c4b30a5a1c4c6c2864aaf63151c06a97afa7de52fea5f813caf5b1f9c93384bd0b6e13fc28b93fe909b213421957ababd60bac13557a9a1ea4c3a8d6c5d30d9a19148d687beaf4f00fcbd2c69b04e15e8e2b9856d035508ae10381bd07ae08aa4adc62901a6256c520560b86b2582abd0c053004e0494042579f8d0a24bc21988f31139594e0f9809aa9d702f415d4f7fa9d63dfaa78c3f7041a1f9c3209652a90308343f39205271e0f0a0e5d48129e2072c11c49798bbe25e2981c5dd26055e764048826af3735dc03acd6b00ea32b2bccc6fd05715e5ea8491d728a1143e48a91d50a1d5e568649793a1e64cfabc8c6f50de20f0abc7c51f0a46119408d578d8e6a004c142578b86ae5712bc4c0a901bd5e1e7f48ffb05263f62a75d78729d60b2c7d0578785a20b347c54f7fa00a3dfca755785a3325052bc1c7b106e15ca637e82b4ae2f06144bd541f922a4444b9451e78aa6479a9f7c61d0a8e192a9cdc6390c3a4fba6b9c171034528ce3dc881c8a1f143c28685a32735223e49b91d528a224ec3d581b707a646722f5c53b111624dc2f5888e94570b6cae44a29831a3dda43ec305251228fa383d2e51ad911b637a917488b7174ca0f407590fa2e9c6bd8075103e35e203acd69186a1ebcb3e893921f211b45d292511aea01d42ee919f1ae101d661a967d127243e46b4846d174a49446ba893b241e06f4a42817928de1dfc3bd87790ad6243c47089231ada2e9c6bd83eb121224dc46486210ba61ebc5148a2b266648042c992551ae610bc189836f0d5a24bc03a889d08b61c1c2a284d288db30d4b3e893b121e0e6c2368d750bbe067c519877923bf0d8c58ac8950b2528ce2e9930a90fb174c5198b151af259f43c1927312761f344878d7b261621f258aca33174a30d440f8d7b0ba61884324893b121e1eac49c887b137a35d431885df2e2d28cea348c3492474ca48ef967c90fb21f46b5446d924635ac3d781bd0f0207fc31e85cd0ace28a45158241162a35dc864936b26c624dc49d818103164444494890f04461efc08180ff020211b2491c7810fde17342ba81d10732071443e8d7b0f561f3451989231ada35a41f38323071a1ed46bb936302f25116a22835ea5471884324487d9aee207c6bc85d310fa35a43c1966f1276243cb218d1290fb0fbc5d28399234a207c6bc83231ada30d410292a302f2067c43e8d74a54735dc2e98241261259bc58a87790f0224e46ba887b0bbe290490092a2af031e048db5093871219b43da9092ae6f073c1c655ad830e25eaa52c1af0b8256b2971c2070fae4b8c326488b922a4444b9b45999116529448c85990a1d223e325864d0bce223abbfc61f0c955df649c91c52e87187cba055f7883a0e7aac3c20f2b0d45862e497429973172c65c515d8dfe57da2f6c383076245748b082ba88b717b422d53318bae4cc2996c5d7265952be2b694aea43f175c90f53778b964dda9d4c5db27514fd62eb93f49203) (q (ReplayFast.packedGroup 6 0x47bc0bc91c514da081421485dd276e164c3bc933f13664b4c56149978ba627dc4cb85dd0a725d64bcb8939127627fc8e2890f145a27eca2c861f23c61de48fe89f2945b174c21480110ade008c215801f003218c42c791f70ef21e5c98581a3157a197a202ca5f0a66299c0088023003e006430d8a2d132e14e418291f10c9627fc49c8943238a23b4b4b89fb0fb642bc202865ea15f1ee4533861b2796276c518d491276128b630d856f085608144a591f12d5a24e44a1887b11da4c0410e9231145a26544da92e3134d28b6063894b128623b4918856f085614ecc1a80d314624ecc51690af1bee4b8c4e750af885210b48579466a76715bc2158ad313aa4b8e2f08abca15f18cc53c4a31885210b454d8a95302a28c2745d44d26012b1e316930f1106260c8f14ab7b14647da299ca6714be20a4299863108522b1c2ef922d0b1e47dc0bc8779156e174c29c8e8b26161f043668a93313e5e5c55d4e8b8022008c00f801912ca259c4b791d5118e47d4a28894b13fe2794c4f83470cbd2ade41485330c6210a456385df23ee1de42c78179245a2adc5458827313e1f0454c8967118e0d1a563c8290a6629d453385d30a7219345338539127221ec5638179215e3a2c4db50af8c625a444f88e8b8c4247ba563c93b0c6210a42ca87790f2e3a2c996893b241e243c31893a9158e27c2745d6f513992b1e0c298a48a6714cc563855b2c36298c21486cd215e29942188a6c8a67209c52f88290c6614cc5648e8b25c6190c55a86cd085200442168023003e00643ed944713ce07f44a58621127221ec10e957d27654b8e56483a5141a0f349718acd0c82612a299ca6314be20a429989f90c36625c3198429085a1b34abe92df0a0155f63818729314e55f2c4bc63308520044216801f0ac2625a299c82914be29d431382050c66299c299956f018e5dac38187292e3e629e17d8a2cb14b2a2cb488a84b1471e5c0d14a1d943a26e2c50c62f2019627e2b7842b0bbe2af2c4ec5df313718c42c75899830e24fa65cc3f919714c163fa91c52609625e27d84f90e5203ca50ec07d00f62872c4ac0d1296d624e20f91b4a6d317249b458918a6626aabf7c9372b954e6ebf790828b2f14e45628ad3312227fc102939b28b2165c879490193fe2b344808abaa24f1f4c3168a41261e1fdc01780ab01be449c75d58918fae1f4c569529b8bb648c494d8cbaaceb1f84c4647d98fb21e044b391c52ce9623e2ef858eb11b190c1069446b1175244b2658238ba6608ac44c2f72089612e3ed984aaf0b177cbc258878c860734aca58858c1a181c2e25883905e23726d0c5db1b41620631891f6b0ff057407b587d8f72209a341c68308f2458ac3dc6212966169c7a053f9a42e06149fc47a38d4a1e8ac3cc2d31d8161de27580f4aaeb5744aba58759ad661ce2a89834b0e3174c2e68e0091fb115422b88fcae63172c3669730b0df10c4626586db0da2e5c03e8d1cb0db01ec03f8bbea3af1f5c9c291d7294d232e6e288cb1c1161ae0db87b124c14a9696292a491972f1c6d988cb189d61a679f82911fb5619e30f94e4b0cb1dcc19a58638c66499a973d217174923461ec87b111a24b9a0ebc1d711cd618689a91790135520e22a85350e7a520c9cb580b830a189cc05539d8f1e4e721d4c7d70751617e30984f8a1a70e8ca82839091a32344869569dad3a1e2a869c1b721a561763da832f0719616e38193b2af8b5f149f7585981a64fbc87a8216af0b067c2c952b587d64ad2906d20d01b5481e021920703493946a498e50a27744ecbc257c5a1ea4b4a80cc7712f893fe6824901905163fe28f5c1b7260247ac91d585787de0e42c2ad01b0532403a111c223126e167432358538ab213fac28c37b2ac1613e2749418b09b175451a41e183e207842e2584b803e008c10994468f8b06343e25849831256723e2c6270f8956b6a5d949504d549fe31395ac9b4307fc0d9927e9b3307fc6d04d958b3649226c8cd910a6636626c8cd950a5a36429a1c4eb2685611e1108108b08b1a649dc54758b8a0e04a3a584384a202bc029882ab083177c8fb5163806e458ac1fc62f2929079e03081e7013560f600980f2aa7f05aca9f583b80825062644cc8901aa2caac1ccaed0f062be2c1bc2bd0e61467615e80f683af1ebc8ce81b703ad4cce0db9332b06b1884102983381a252dc325583180d2047aa4ac04d292960be3b98336b05b092c12481c1272560ae0e385c494070e643dc83908bcf174c3d585f30bce280a285c4b30a154e763ee939cb053188406882f9302d609e0c3857c901f203c90b582580a606d40ea58238f024d8a489c9130fed4e2eb4d85f72715573631681852b9960861068616ae23189cb8853a383424c0a9bcc42f27454bfe313818704310f7e41788dd07bd14de29b9378a1e318ac06990f088ff4bfc23f581f8c62185ac0ec07321f959e63199678b03710bc0bc93a2b02f52fc32556ab928e00924fac55f13e959dec0b86130c0615649db96ab26fa05c46b980e72cee49dac0cc5bf094d605e30986030ab210f407684faa7cf18cc39493e6b02b18cca33549d89d65272895c6a5077a0d4489557198d365c62b05c6a52c15604e12d82570711604610687e707ee0f0a889c89b1156444c32b8934ae4360447ee82952e41604612e829b2e4158a614195612c51) (ReplayFast.packedGroup 6 0x42cc55b8011003e03d4069855f083a3e52202c9f31462299c008842d0ade008c00f89950a7610144e887812882275449c90b31212273c07a81a5136e43c406985790b3110163bc84290bba47f42c989b7080a273a4f9ca3113e6223c2ee8a87138a223c2ee83e9041a174c3218a6708520044011801f003208fc4e08ab50f7a4edc2c786190c9224ec48790cf0cbe2a6c4d38a9501a636123dec17906a60f043f387bd035e3d044f4986b13fd2ad62ee85d308520044011801f003247f42c991f702f21864324893b121e433c32f89a71553616454a4a878852004401181a30f3a164a4f9ca31138a08fc4f989c1139527de0c295ae93e7174c4d590c91276270448790cf13d1272e54b946f13ed26ae0c393628c6b281451889ab0c6a208c447c6312ce918d631a988d0f9659d453c978114d918d64d5882314be10b42b790b30c6a18644d58a67111e29943d585d314ce0044011801f0032572c49b89151396294493a80fd205227cc55a89e693e7098c4f989c514da602c52449f38bc2298a4e5ca670ba6572c4a188ed2529223e216856f2166174c5668ac513fe12cc29695cb126e24e449d8915121243e4487920f25322a3c1318a9d0f5e4f043e389d70bc24d0455d84d30e9a4faa31ac9ab0ba6190c5338a87111e2b3456295cb127224ec87c920f0c6a27fc94c8a8f04c61ef454e81c12782275a447ca871356299c3d585d30c860044011801f003218d44e58aa913e6279cae5893b121e2ad43de89e903825d2444789b6956b098c8d789e4955329b44a5893921f24a6449d920f1552098c5244aa98c861ef40d781c1247627124e5c5d30c862aa44f78aad2b9624e449d90f9241e4a6454182630f7a06bc0e0923b13952a1e4d5842d0ade42cc4114a1fa19e44a465d49ab90521f9cc4685d3085a15bc8598631135627cc55f894b127224ec87c890f25322a1c1318a952e26287a4d5c7e707ee083433a866f13561d1ca1e49cd956a27c454993c1139926ae53385d32b96250c431893b241e24dc48a852d0fce6234318842d0ade42cc07e9029289e1cdc90293b10b6242bc5538ab513e22a4c9e090d9139a08ec4d550af885210ac85781510296129a857c55f132e092a7bcc323072a511250eca1d13392b06b468cba957314b430e859b0b46191c9e992dc9563026487e4a3b8ba24fac48a97ee94630d1c52c4a2783fe29b429989c494171b4496349f994be278c52890cd0a725dba445d2d9127116662af8f78844718840ff853b0206166444582229383007c00c8597823e49d2202c17930b10d1e4f18a75068e188453385d30a72191c49b91d51e76101440f8a7e8a671884942440594ea0d1c3378667080a1b5c9d286cf083a41f2202ca6714ea101431085d30a72191c49c91c50a66165ca2c8a3b139d165e31085d30a72191c49d890f127221ec102842913aa086c0bc89c10bba289cb1785928a6718842e985390c8e24e443d82050a6627542cb821a93832ae44398a268b2f18bc5589691157114ce31786210ba6191c49c91c5040a1f4cba08ac114621fdc4e089950e0603bcbb5440594ce29d431085d30a72191c49b91d51e7624e48e290af080a2b4c2cb933f314214ca202d0af14ea188453383470ba614e43238937222215bc2158405099262848e185e1157a282c994823d13f1282e5058a9aa74b289cb568a20a387299c1a38a750a7242bc20282413142586c2b0909f0d9a2ae4b568ab4880b42bc53a862114ce0d1c2e985390c8e24e48e2887b0482157c4cb8205080a40348e192d315865ab455f51c3936651644d644058c6a627c2ef8621040a10a410d81790b2610143bc87af261246b455c49978bc210a42158996a15f0d1c40f8a7514ce18842e985390c8e24dc8ea8a7f1e771f5c9d24ac1a42e2b0449c4ac782f21de45634a778cea19e4337866714ed2b463c08ac8958318b4214842d10f6471410e985b0fed2ade54a93c1157d2ac60bc8187276e2b2a51dc621127221ec2148ac326125ab49878779157e05e42c985dd156221cc50f4a318c42174c3238939238a21ec214842d0fa6256c52089cf0fee031c31793de94231774506c631085200440118ab70b1d282eb568a9693f3282c50898a12d5a28324edc9d10f022752299cacd0f022b4a202c4290b1e164c318877926122a6a1a3c53314be299c008856f004610ac00f8019068e29d4202853913f2197c4ed89b70bc22af4bcb89fe93b700440118a6714be14cc1a38a75080a007c00c853913f2197c2e9842b0c9a5e5c49b893913fe44448e286410f72470c4ed81cd22ae279c30d969713f61f6c51849f98ba6193449d890f2e26277a202c94b127221ec20293011e762712202ca6d0c4208144a5893910f6086c0bc84290bba163c2c986310ef24c2453c43478a66297c2028347135e27e431382050b9a10a42168305215e0f3c4e98ad10bc2558c54c87af07965904b518781018e034c0688acf1582605451d50afacbe4c02516c3cb2d450d1e20283471591265e80a84a4868f20a42998a5f080a00442ee84290c62163c01191f70f2e068c3bc817923962b442b7842b157a0d1c54c88c711ca48c21a3c56f08562af45458347153110162998a5f14ce10a420289971296188449c887b23de05e451690af0bba626a857c94b128623b4b1d8b2a945b18844a5893910f6))))) (q (q (q (ReplayFast.packedGroup 6 0x29b43cd878126ee04ac7de4a8f94ea268c2e8842b013a10b400c801f0236149c39b893d12ae1544baa4a8193462a045448a751346154404e84292a12250c49e886312ae278c549881f14f22a3c07e813d018e034c53285532e5a4e2427e4a93813a19d4337874513f25cb407e90d714c92a3e04e842d0856149c87587371dfa2992544ca751346297c4f1887d8c4221f2542d6d3142d2a0e29485db013a1c4c53285530c5e4cdc5314a818606285a53fc4790869052605981490a2e60c2143c5c3050d29deb6d97f494cf0fdca40495b805a5e7a44cc54712b500e601c889894b3009ca9d49ab8b9226aa528c5db1975280e0e28a029493173cc134a3182c2594a513c61d26d1288616d9146943b0d04a9f4a1b82925272506c1432c2527fe2e7971093f71a3c8b14229885a08a24dac7e9136927e67b6809c93e700fcbc549f185be553a4f7c2e32981030e061963c8c5344dc335917488e318a423849e98e7e488a4f3c5d726e9276e0db95be93ab604c89749d38bfe58fa4e8c54b2659273e29e93cc939b1874a7e49cb8a9258224e4c5db2471271e10895a493731734ba44229845202722e8c5d12de526d63da93dc8dcf1b9c994497f8a8e5eba488c62b122217d42f996bf25a5244631580d309b24ebc48885f712fe1fda4d9c1ff2d1526be01d940091331a4c44c824c934b01241aa826a932b10641fe49939ff60a547ec49178c5e5cf2480c901122e3fb41499008922f0a3c14590629203408c80982991fb91ef63de8f47201e0a7480d47bd8f7a0a441498f5a8f7b3d4414a904a8cbf1ef432f97868f7b61547ec465f85160a3c825464f84da09ac331800b057118d685d864f2a2d14ee33293168843188475c4405830a3f2a18ac31507ae081c0de97171b3217a46ca43478c4e033c0c58218813b101404e882884470bcc945411d8442091a04ec3470482101429d8223068e278c04e822114ce007c00c811d0c6a2b3c4d78a8b0206108231ac94b126e18d432f89b324f2269232fc1ff129624dc2e9972b27a229244de927315866284565463595a62a3c4da93d124e514ee29d8405044602744f181ff14ee437c53f453b94620d1c2968a99044614ec04e452d873619d433c866f0cce0f9ca9a92c284470d1c12089e314ea252c49d890f126e444431085d314621f9c1a3809d03fe10141108a67003e006408e82230a5a26f431a89b316565b04c4f89a68c6b252c49b91110c4207fc08193cb284210843dc81bd153514b64d293cb28421ee40de8a808447252c49d890f1272471449b91110c42174c3f381ff252614b4111972b279650849e887a7037a2a6c54a924d31421e0454b452d934e53944ce442186761e0c3ce8fb8868f02744f184051462004433c8023068e06942968f790842276c31a8ad1159d18d6310894b1276483c4ca8a9729ca2882210c6790022008c0d2852d1ef2199c3cd842113a626e431094e5139210749134421a4b61082296cd8d151a14b431a8ac915962a2431093f88c6b26ac9678a8a8a5b274c4e889bd138d10864e58ac8868f02741108245202a10a421583470bba3d0c0b184aa868f28c431a83eb101202744f18403080a0d1c533865f0a5a1ee453a85390c42523c4a5893b241e24dc88886210ba610842d387af2f66505c1f089c9132643049588107020a2374014874382f620ba32fc6cd14c5166649985988c731e043e04635880a20822f5d0f52d35101653a8405146202741108a670ba6091c41385390c9a24e487c85eb13de188431a8a9129ca286a31ad293313e2a0c94c8aac8bd702745188405104e0044011801f0032261c2f5988b0cbd17ae04e840514ce209c31089f9311628c22cbc0d10279101653a86750cde28c440f8743013a299c2e98405138a090429c864d126e444448a8597136a3d2c2f545978a724f344d1455d8d9e0bdc3b344058ba6207c0e881b30aba28345088405254612dc49b893b122a47544878597151e2aec36691d311c22a722cbcba729062a4c8e98a84880b586c31c94df13fe27c439e87ab08aa101479585a88abb278c0e885d3254624e443d8a268a7729445d38a7e813b027453a4405922e262ca41409d940a18d411e8347013a2962144c7af036e24a204ec4050ba6299c216856f003e00641f4823f013a0a2432689371276483c08f9275272627340d785c30a7614b4859881f158a24044e2453b88aa174c31c87ab1252159c53642898a76624204ec23f003e00642cb841f111e08fc1f4820d080a190c214801f0032047c9c985b3150e273c04e91f70b1e1de43de89c4813b004400c809d0852008c3179255156615747af828922e20d2c2c94289803219bc1448ff91439273e4e0860124aa55b41a88592938347dc1ac858e936f0d3c1a88594935b068c2ca45999efe344a296c6750cde59ac4104405847e10144f987791462174c53384290022008c00f8019138216642ee91fd0b2647dc0bc86190a5a191c49d890f241e26b450f8aa90cbd26b62e98cbb134d14b629d852d135916665338539146210144f980110046007c00c859913ce174c326893b241e2704214842d0ade1e044f489fb197642cc2bc841d0abe42122ccca31138210144f992171276483c2cc8b2b2782269a2ccd2171276483c31089c10b32265454b931d144126563c093c1153516664e0842d0ade) (ReplayFast.packedGroup 6 0x1abc3588ef31e2a3c0c3b586890af2108c49588f7086d225ea618ea48a131424769456f9d9e1d44766441184b215c42b784108a13142444b86b91d860a6478448978a12550476182971d49142628495411d4a20f40028ed90a121a0475b829d005e031c7878f151dee3c241a4917f0d623bcc7598f0304a605ac0548053084615e441588f1086d20f61ab8ef68d63182c2b685fd27aa21b424984fe8d0309642b8856f0dea1a8433e45098d72142414e8f088a133a9433080051db200fc13782db1e1e001476c803f0ade15cc12c8063004a02f475986b91e12001476c8661007e09bc2b7857304b2018c01282ad128a0af43548eb706ce3bdc3408365005e0cec2b6834906ae0e5c7898ef31e2a1b84129816b0ed65f3c46188c510aa20f48ad8a5713864bbc53544118dea4aca1b3c3670ca6001476c825905e2031c19d8509271e0af41778a992a0a3b4c77b8ec308220984448889b0d62100c54c8f09125e3a940f9814b04951ac612c82f1271e031c1778a991da6104420e8d1a88230a2c208465786ea558232ac2932a2114261b386530caa195c2848ec28cb30164127889b10561964a8b4509857a1cdc19d828b04c2224444b88931136215c42a88b71d6602a409380592a2e456c06f914b04ee042408586b1219a12cc29793ad0a11195e32a8367000a3b6417880c704b23bdc76982ef0d7e195c1b08375050519560028ed90caa3b4c374c6bf2f1919561b386531dee1954341c28b1d85195619d8ec31d66016409380a9059609844488897083a226c42b88551ade09dc08491ab22b50d9e0028ed90df6096432a8ef706920d5c1b398511de63c5475b8f091da6094c0b5802f05261ab43418eb301520164a8b889d142a20b2341c02f04b21bec32a8f090ade15b42b980bd271e543c13383a5004a2874028805f11863a9447b884b02621a0c348c08515663c0a346c85511850d9e77b83570692001476c82590df6195419d860f0c1a0f04a87868d1de63c5475b8f091dfe3acc1b38ed28d1b1bec12c85710ade1afc33e826929690d9e0b583670526544488f97ce8cab15c42b786b30d3619f2155c2cb1d85099632f8d12806b3c3c3ad8f08800b001401a8ef706923b0a01ac0050556195475b803104ba096c16080ab054a031c19d860d0bfa3bdc1a686e91532201c6bc8ab7132a214c346803504ca1a447964ab785e20c1420e980c932b037c3898f0e8dd354cc784465584ba0a9417880c705c9194e018802f1d69133e26684ce800b001477942ab9d6e001416080ab067600bc7798ef706920d347898ec31e2a54943488ed4800b3adc0028031058202ac128833b02d60aaca9288af11661a3445f826104ca0a6414586530caa0c7c41b836500a23b4c76b8f088557001415582c10dd2097415282f1018e22861728d128dd30a2c76946578ae215bca184321846e091a13cc6af04f1001616080ab06423b0c15586e92a4a22bc4598ef710aa0b0405582a504a20bc4063833b0ada0d5c75b8f15005e05ac0028f0327aa225426482eb01be13a409a8f06800b1dac45f84230d1e20dc4a486a900090aae15583a71dee3bfcc288f128ca31974154432186423b0a208c2931d910c8615583a7074a0b04055833b1dee0d5c75b8ed31dfe3c540b5841106420d94be78835114222c475d952529fe3c3c78986572afe09e41498f0886433b4c77f82c101560c84a9288af116620c442e96d71d4a00fc0f98ab71d660fec0938059308d0c867898eff10322652155c2c101560aac7618ef706ae3adc5628f1485570b04055833b00620aac0b58eb68557194419082aa958b287441a88b1054d2b0e3aa8f08957f048c55dc41f06212ade0a595dc956b15b42b996f8956711ac4364aad80825bfa554c7ef10512a663598a98953b0e9450e495b88f2256a54dc5710ada22b254cc5710ade1a54a174a978dde1d1a0a9c15306212a56029812b01092a4e01d856f0ae602ccb544a8f8b56575a544c5072a42228c42e810a950b416c7c582c920552a0e54182cb059e0b047f34a8395063e0415f8f8695070b0c1668f7a95030af41874a7984d20d72536c4d11e45299633086630e89133e2678f2494c702ccb404a5f84d20bb208dc019003e046a50bc63f0b6a146c30b4a05921e483c97648ad8d2e1e821dbc6e92a6222b415443b5876e0ed24f1c173034927161828b2c934722ac88991812049199e1069426845329d4114809d0cce03f408a8a05138a02741148667022a281407e8a7513c6252cbd981511276169c4cb890f2456298a333c2290cce297c53a842d013a10ac29085290a4e1cdc9c18a630ba224f44ab8a848ccf08a453a809d085a199c50289a30aae4e0cab880fd138b27142ea81b326ce278a4d1c2290cde19d404e842d0856268c3a289f902a2147a4d1ca7514c6152c3338a0504520274216842b1346155429089e301fa3fcc0d982411389268e5318229013a10b4215881f1346147c0a8852693471cdc53a8a652b2224f44ab854b14f21c4cbaa4667847e08a6544822914ea2a0453185d11276483c487823d14c627149768a168b2f0bf42cb42298cde199c53a89a315122a0453185d1127a255c49d920f1206243c2a8809d085a10ac00f8019023608a429389f90ac61cdc40f8a79151e1b54366876714da2a0cc5089c494db1b3453c86790cce)) (q (ReplayFast.packedGroup 6 0x234ca098929124e08ac1d586ed0162016c355857b0d0a4d126b3c9231a2d34ee69d8d671a6934ee7338d3b1aa632a44678d489a77174c3c1966f2b6a24ecb678d3a9ccf327469b8d2d124634aa6b3cd471ace573c6534e5f8c5e5022727c5e1263d391e8e2890b1b4d39064a5893d12ae188418094b32da64f1c8ed4e358e960b9a719c545267138b6310968b2d1e60a40fe80fd26911fc62bc87f09c3318b48f64d958fce0f1a6c2ca831fe240b41628f8e93b7483c4ed8d0d82f2294243fc62d0a92034c389887f25a5342e366854f0ecd33de31092f12191338694b87c699bb069c4f1835c856b0adca1c82b50422185a66dd0bf23212f5615a89c7056d2f3e3918500967b4be461b4b398c62589a599c7a70b464d5a4bac207079a25d257fc62d26b5199e1fb8666829b017c28b814d15a12b4e1a895c495a302f408f46878d0e0a6c85d4acf8cc23b2a564c63309fd2b163179266938718bc98d4983a29a43dcb9249138d361b5a440c551160d21fe2fa85f7122613623f1c20510fd1a363cc91fe871718b42ed8da1071633b2284c5c723063632208c6110c0253e20e9c9c30a121a340e984110c5a2204937468d8a121f8c0e98ac50821142634687e30822074c4e1862d0a12260c5648bd50ba61e04bc98bce9593081490b893910f614cc6d8498397ae626471b45099b6618043f1868d0ca6270c0e98411040a142456489830bba08fc566d69116712b263f18653047e2b6a284c2050c5a180428485510b8e17743238939127621ec8e28903241e086c8f18bb702f2568c6d5468d8fc62edc56489c303a610445668123040a18b43e581b31b6623142ea8891242e4d9c49b893911a621ec8e2821b043a5d048f19127030605ec05483ad01be1a34be74acd8f96180466f85db313222448db8cdd19b61de48fe8acbad223362564c7e3048917bea0080090bdd2b16a298bc68fc7074c4e184110fc6194a284c5510a1122462a290f328b11f8e3e58ac524e62b1444882410c021f8c3ed8ac90aca1e7ca078b2b0a92153c29e8e951d1e2b2c74b4ac59122090411e8ac5167e15242a7853d1c6638b471a8acb90265cb2562c60d0a96154429c8aff16722cf449185e108ba2af459945098c5a192c2848938912318043ed87e3047a2b1456587e71b665b2c0bc889095971f8c3ed8601159215943cf940f28a63802564c62d02f222049874ac5840a18b43008ac902f207b4987888115892b262b2879f1592337c6709308959334347ea818d28a6342a562c7cb19be54248db89390a123382561d74328b2449a1b3c3671e912ace2e4930c93071424a32497d80164e42441c1c522760e4a440c88313064962208c1d308221f9c3e588811c3249cc72f48818fce369c0e989c30c5a1f8c3ed87e70f961804559897d047a33dc3c181ff0fea260444089272532399c954856492fb2acc31687e70f961e0c3fa898112fa21d44878bed030a4ea2559c7cb24e5270e55989c2956f174c3c196af26152ace61f81d328a6313a4e1c7e7188526560e683ef0f7210741c648c5840e5ae2408c1890f0e3f321b5c8cf1835074e3ed8c5103a60dac11e89c286d71f6c1b58411118a074c4ca88111bc929b68bb8392902307fc3f187db0fce1f2c3008811102a29b40e28399071a58042b2925f1d3126563ed8d0e86d71f6c1b58cd091e71a6434b91f686d7074c46287e30fb61f9c300836b102a23cc3dc81c507320e34b0085650fb6174c951893910f607fc4ca48f3947a1f8c3ed87e70f9618040ff8a39257a05e42b28e69238e393a1b5c7db082223140e987e30c02235c74196730ac9074e1b581d3156623143ed87e70c42061490b8f41127206cc43d926f19f1074e20888c515660dac0c287e30fb61f9c300862128ca21ec87c926f1cc20fc4ace8e69242e24ec907984d290a074c72081af0f7208fc20e8b55071a01f4b0088f31cc52ace3ed8bc894db39ac68791c71ca5270e20887db1bc9265695e8e02928b1884a5848ff8aa22d3247bc00d013d23ce2ee9182918b1f6c6da489787964a1a448c5651b66369cb568db08d630c448224691860a2c721b3c36720391a0e3c19257130225f443a890f27511a063c187f28ca71f6c41445658bbe460a284c62d0f96180443d91c504364bf43fa44cf85ca46f46bc44118fb6596a1b5c7db1c0d0da646988e286cf0a6c7ed42ab8ae65fea13cc4cf14da3c9a130c39703f5017611b815104910016002836715863c4a01ac3631002391a002c6830676142401a865305561a04130889111360d9c0028ed90aca15b436384110d721a44400836306c21ac477f8f131d363b4ca8a827906d60da4691805d0b9a23fa358c5710ae61ac2348c6950c1a15c42b985b70d220d8c1b09549103a1ac61d8837306711a462b8856d0f3513462688f028d0300d4761456f8af23132155c2ab006b15bc1b380051db216d42db8035057a1a0434440358a12001476c8d1305b615bc01a4689859e3c3a340c6a10d0209bc47786c48adf15bc341c3671e1e1d44789456f800a3b64a7184c914421a0435c8fc90a120d9c2b688011da63a9475b8f131e2a04c401396d700aa227445188f31096450c3484509800a3b6428482910ade1a0c16d88968d071a0c284456f8a120a2c1b3856f0a120a4c1278367018e3adc77b8f0f1e263c241a483570dc2) (q (ReplayFast.packedGroup 6 0x5d02534c4191fc525d692e94a091bf32545ff81a70f3e592471b81851fa91aa6264859b9c0201a462643e3901a24dcbac859d0b3649f2034c06907c61aa44ba88291bc2237c3ed823b1656154452fce411a4528fe3108a3e92eb01a43548de1199a18844ba49498c02184427d48df8c4238148f88de08d530f8c11e80690c4235d45958a691aea2cac03483e311be33ac1f78399234a0c4cc0982050c420af44a58937127224f4469887b238a255c10e80c701923fec3e99453236e1fdc1d6877f0ef61c0c1528db114be1544372825114d608a46918ebb262222bc39b894914661aa49054ffb91be3f3e40f8e029aeb09041f14ceb929624dc8888fcf1b8529a64a5893910f614b46ba48df80d20f8c11e8ccd25ca3812458c7ab296514b6102968a87c70f8c5e29217128623b42968de087c733ac1b28069040a18842018ffb1012207c5e28a6914d6380c4a292170fa636c449b8939072a234c43d91c5261e29043fa87f72e8205e406387790e0635d41af8d23062646d41df83ad05e2449c0558ebb00f622bc458893f0e86237c08083e29ff718847fcce050f563fcea598d229fdb53946914fe3883e414a7e7d329199901a662680691ba53de617e98169bf303c4ad94a038ef220d2034c0691bc2252c4a188ed0a5b4ab469143df87be4e121f9c551306501a66f883f3047a3334675839907ce604c0e28a0325260c8c51791d3258649b46b383bd071a47848cc87b5048201a47bc852d02f207a459585d3280a031c0688d75055e19f4134872706ba1a5c35184ab2ea501a659583e706460ef495091970c2601a42938e05129624dc8888915139e37e2034c069298d280e6758fcf1b620904595879f03fe0f9c31088212c9a280c35f841f129624e443d8e030f06087482f81312a823d9a7e7cfcf103e38127e7c62104822cac2a8864b1276243c2e987ab0f8e1b3c6914ceb9b86174c4a5893b121e33aa7e0c23d19990fce6268dd31fc62f147e08fcf048e073493a83f31fda208c7f8c3230fce462a7e7cfe3178a3f047f8927504c6092c08a8151034e36c46fc81850a723f3a7f8cfe3048d3f9e95585a72965143e29c850e9fc7374c7f18bc51f823f9c7f68323132a20827f6ce030c4236c4b1b93f89fcf3f047f18fe71fda0e541f389271c093fb640488209fcf2f147f18fe68e87060c3a14fe79b6225666669217127221ec0ff89591c053f8e5e28fc11fc6374c13181a7083a10146d84fe39ba63f7690b893b121e0f9c7ee8395257e1de4a118d229fbb3334a348db09fb7039c96a4fc19b8631347e08bc49fb35a2c2fb94a09f83485c49d890f0baa33aeb898d2291d713ac17748bd87a6175447547d58faa0a4445e9530996f3f0465b8cea9f9b52cc6a24fc19d0a333265bccb7256d23ae7e0840b0bd223aa7c4c2fd01a23e227e4d1b506bd393e04c8e4e9f8b05ac8a04fc1a34e47427a3c28f1e8d3ef617782e52d8a57a27dccf7f04c93e5606183b49417554c7bf45d98bb202045054f8780d616d430b8a172ffd0cce321833506665d9c3ba9820914346f44504f858cbe1ef401f95ea9f070114bd24f8184b609541a14f7d92663f946894f7b8baa4bd27b6c5df03de5f927a5c5df1e8315b45e9970a9e4b3c948004f2b8012004c07c4f278fc20f12792d03b057e415a28fc42b085a147c04e4f23a08a3e4c167907e9e270ca48a44efd8fc25ca26cdc0b70571365e5d9826e9b273fdc81882bf208936466c88d9b1b2e14fc6c94edb92fa006c005863128f23ae42ee94189dab4824bf14ed3803a557a767d5c3199d3b3682f8fa305824102757cee31db60b047574a85950a3b3476782c11f413b3e81f8ecd859e0b0c7c24d878036003407c4d838ada607a657cd831b0e30dc6be92e5195d0c560c283149d97003c01081aa9d93097c17b8fe89507177c76444d78a8210c426b42d195060b42764c631266a3944c404eb98c62165275ac2c11f893ace7e09035068240ba74dd46917753a6672891f69b0b05d410942d19b0a3a641688fe29d333df41638f829d2b00340ba916c9d1f46646c4865e9d0707a401e81a29cd34c9c15c4e678d4a50d26b3c5b90b6e0e326b2c81f18a5358e178813702563dca69dcaff127128961ab94ba94470fac36b889f0f6e4ffa50ec3ef1405260603994bc92ef1b4496b493f8aa2510c861492f8aa252fc86146ad8d5a0e22493d2c32c9a0c8c356c6bf0d5923663068a32919b15443b44887a3325502437c6cd1ac520d63f088338c665d2a373c613041e454c28046ad85060a143dc97368d571994138457f83865d3a2bdc7290c665d4a1b7d04b052e3fea02dc05b19350da60c6857e8633187ca2c854527e1062e1e5922f06d2101a02dc05b1a3102c63d7946f11c205ec2b58053106620dc41a88a3143a24bc1b7405b9a2e1fbc1108d67185e34ec8d58d5d0c5a288c51283d700b635940c5897b173e067c3738779265202c4443831311aa0efa0c5ca25144646ac6ae87af0c5a0f5c10387d3037a05e437387790ef61dfc0c5896510de21e44bb87f72652221c44488d5119a0efc1d5831306321b940588b9f0ad623840c18a4106e202ac02a822b8d5a4d120c5d11111a63c841df8b9f062602c61cd835e80b71ebc31683d7040e1f4c0de863d0ace17343c0893f267e4c1446c818b030225dc4c0831b2222) (ReplayFast.packedGroup 6 0x4ab64a5893921f221ec49b89151276188494c822b177647bc0bc96f5177e4edcadc915717822f0c22993ce9b6336c4953cbcb2cb6100c123840307ee4a9c13181cd24ea1ee4869964ca54f2f1c94dc621252f2ee4a728b96a52b100c1254db1978e252c4a188ed080e36c45dc5289956e2e2a8ddc62723754a163d786cf060233828ddc187237549ee3d79236a37746ec2d3927aa46f4a5c3e1418b8796062c91b817927324e9a446c88d1a294a0697d91cca4fb26441e151c3a3861032937c04730ed274e30989d28a4b147c2924bcf8c662f3a936c41b105129fe3428a7ea4bb1ee4c2b42878b720a1a5e2c3ef178940263f390088d0f00ac34349af828626ba92dc3512ba929263138a4898f711c463d518b8bbe462a92bc0472685287e2ed8a1ea49b5b44bf644bb8bea12ea47ec42711f9279e2a789e6a49316f4b8d49d38c16274a144c5db051148fe03997208c7f18fcb3c49b38c5a26ca91dd16509591fa685f967e8f231fa43c85239a396369a130c1c504c1120636685d709011a46348840ca46b5b6c203522fa836481270cc75f2141259e36796f725591a0e3c18683030a17dc57f8e1912ce4e9a913c32926991b5647986d4a447068448b5213832e561a901c68d0cf9118e31f87bb08c547c633e8793088661028f6d289242d478e2b685df157a558c3dc81c50c8240541fc86bd2dbe476c414863123c6203c3a3851d08ca43742579119033a47fa8f1c1c514db29b41c651db8f720fe42ef83971f9947463c990e6a39b435493551c7830a062a8e1c305166146de41a8daca36b46d459551a18ef246828dad7c500d1469e380977b0bfe48d48ff518b833a245a6cad14d004a0ab46ca46f7a29a1bda8b9c56d30c14316be190dc917b45cc5e4418b87965b740c547f5a7de6164be288bd127205e42fb842f238a5af43fa48bd81a64fbcbe289390bea2424862480fa32a1bda3eac06b0a3a2b423d8c6f926e10f4e220859286db485c49d920f126e475446485d50f620f4c0db88bd28c25e0c8e8880f06da076c0bd87d4a2eb180c0fe96e2a2e725146da51718a420272885d335221545b621f85928e7f1c4c39f4ac7a76e2b1c8fe516382d213a417751538de61cb2700c0691c014216842835ca28f0c8c8f283892bc6359c15791992a6909fe15782ad0cfa00943dd827e94f31e5453c51418336099c1ad512fa39a2ee2295c3d31b89142e22a852b0a152c9e06c8b269303151c4c051298c1e08e2893c2290049447e02482ee96a72cfc5a592e116a543d6a248db8a1e7100c1e99551198143c6266937ea1af40d41c750c1803603d2857d5811c19217e2a485cb00fe1b4421894bd10be1212842d2a706b540d62e291992fd1173e0c385cf0dc940be36884848e431c9c390502d82ba0bba815c78f247d0d2e0e683f90f72408c1a583929fe30fe47f8492d925a2112814c3cd2fd53fc60e68ff124e9178e04e98872406178a812c0eb009d408e3dc83f926b140563dc83f90ca5404e3599489113d194e329881ca0130fdc10683c69ff7138427786169f070b9c7c182ea9ff300540df94149a870b9cb0f82ea9a83466c7bf4a3b9a8634fc51d8d40997719b465d4ff38602326a7e6c1c10c823f341c84fdd831a36ca7e6cfcd276232e43069199226d3f361fc81c10d7e5414142823900de183c55e4fc1a3de28e46614e0582ca13f2701c20515861f4c1d64789831a1e226d8c3cb177532ee339874694bf04549094a2d875a257e16491268f171d1c37784fc8bb314d42ec473f8a8a1d92372d2f319751a0e31681850d051b2e088807086e3081451640abac76239443d91c51c06238c469862d040a0f2c3e9930f24b229041df80ab0755033e1fb982c81571fdc06780ab1d7645cc0c8431bad0e4b24b4d422b88e2209c6ba859b1b6238043ed854514bd060e3ed81150e821cfc11c90d52c8e4aea02ac7af036e18b410287d324620f2c94d924911c62394473818302f60c6c46488d310f64714487920f06e20eac520933f0fee23842b5805501561dfc372822a84f7238c47388c9121e483c1b8836d2e264c2c470856b00aa0c6c36486cb0f1609ec4af4e038c5a3f626d8c471105135d62388de09a8b18b4ba092812d0d11c62388c4c99670a7496d46a98f6a0e32238c4711f821aa47008cb31be22cac0ff97c49a4707fc10e4cb7a9320b9a659c24108e12f161cc91a492b319c433b874688e311c4626491181a625fa238cbc51aea11c4488881f0d5237c470089590d5237c43158cb31fe5256690b894310c649d411f80fd1656034c2a3813900f6348a2afd5a70abd24467008471103e32dc7008d751fba11c246fc7130a922442238cbc51c06256446f8e010d5237c43159217127224ec907890f121224dc464823f1656034c2a38d45036e51bc3d7949711c22944a43877f0ef61b240c184709a8b35147e685a72859237e5e286a91aea256470288df047e2cac6f88db1030a616246fcd7512b2237c702c1cd24ea0fa4be5495992b22f1265bccb71c093fb63088613078125664ac88209fc7471443d938a92b335d43548e0112b237c43158fed1b8525664ac8db11f9f0fac1ca89269e9b0364b1a4d759c0235d47e786a91be218747fc4e37840a5a6a6bacdd31c021aa46f88d8d112133ae89d9856999b1d4c82c4bff86be3d341754a6b8c5a)))) (q (q (ReplayFast.packedGroup 6 0x369443d930123de08ac0bc83d51b8e18c4279827a87ab02ac0d88223129624e443d93010456471444b94591b7e2b1c317827bad2236f2111d65b1b8a1fbc0d880ab0bb61ebc8e381b723d648c41e5827a83af1de43cb89ab045506d60db81d7080d06c6b2d80ab03a2100c0d8952707aa18844a58939127643e490784091b7206d4115871b2362061c9658a49035e33047bd987b0d8e1b3421783f700e6088a0daca4d0c6206d4b488cc11b7a5c24ba34409929624ec90787db01560744201946128de4f040bc8779045620cc1f2c3a12bdd0f56b2d81b12a4e02ac6ea8dc514e21ebc0db91ab199e06d411593071a49088e9c9824b02a212a469f41b5911e40ac3ed856d0f2e18c493591cd106a1c943db922f29e106c605595271012088c310894b23ba24e443d83d51b4a292c52784b728d206140d881b507ca3dec10d821711ba009c101882e87ab02ac4a5894311da103449d920f121e176c51a856b19663452111d65b2a4e02ac0e88403073e176c6ea8db31b8a46ac0c28a350f5e06dc6678fcb1086498433381a712e21de40b9863128f248ac2ee8de883071cdc51940ab9b86102431085d30806060c05592f904460bec8148d188157549c05581831b8610242e994ed0fb6252c49d890f1a32590c72087790a8a20cc6e741838306223459e8397038a100c927882681572cf42048dc31c9e0f543dc894b127221ec05586211f8205e40ff821d030622341cb81c51d56250c476893b121e174ca768407081a34646eb83c91c5a00141c88ab1206a37342ef86d30c725d6a1eac94b128623b42e994ed07aa101a727cb3d030622341cb81c5249e5a8259ec409129624dc8888dc3219a480a486cff32515223644684091b86393c2e994ed1b4d2236b2d8e4f1b862434204894b127a255c49d890f080622346db964d0e6e3454b6982232c86151459e8779236d393e6e181ff030610244a5894311da24e443d86210806438c2068a37043a0bc40bc80c72cb608ac2ef86310b22163c4a7880105f60bbc97c4e2d880609226e1c4091296250c476840d01563fca486c90d0812252c4a188ed015648d2486c4091c5a28dc0bc965b0812252c49b9111219a250c476893b121e18842e981831b4a2934871840d1b86599c2ef86310b225bd42c787791b7a10bc3e187c126fa168c36387550ebe1d6c6df8e4f121a3702716c4091296250c47680ab080e43cc7168409129602ac49c90f919a632fc94c822b198218c40c185df0ada02ac204894b128623b420683050c821f8420383c91276243c49c887b0c42174c3d7930b0f8e1de457e86c722ea0bec9148617195a331c41a8e4f13a538b60558409197e334455b8cc08813100cbce8408910b5f0430b4409acb63f747168e0903fe060c0e28409045617348718db3072e493cb108884881318c4b1681ff23b6588420488e3222208942ce8885ac5a221469251db838a15b432087b90bbe40d41fa839103d647fc3bc966d1a491bde37b87469fbb38b48d58dc49f9b47f46f44e2d8156333a6d8c267009d02ae6d880aa9aa30654192934c93733d4c0928fae83ef1b3c92540ab830602ac0fb823b04462c1c4a5894311da24e443d81c10aa238b2187c3cb1ba907de0c1823b1c1202ac0fb830f1372060c0e084031aa20e5c1fc87b920463f342ef901504565414313823903fa1034472887b2d162cb26a8c183165a03447ee922d045617343138b2d25762394473887b121e14b471f97131aa13f7695d88e510f637545208e06861f02ac4dc8e09057a100c59680d1061e60447708f8b287203dc859882883ef382405586430306074c4dc8403057a0c3c82281eb03ee3f1c7ee8f8b21b303445964fdd857a21f47ee822a93730be4596487d81ee18bca574691a8320bba055c1830382100c055894b12721a44a93887d21b24a141fc87b92dbe478c11d839725060c9c81191db13722cba8edc23b238a5a648ed8b2aa3c708ec4a5893921f2100c58e929923c62caa942c18321b2225c43e823b163d480e9578d16a1b321f411d8b2093731f6c80a86bf06224be4a8282850472004c00c86030e964354403835105cd1a4605581831372436434891c3ac9a541493a4691ac9a4a4c93a823b1296250c476893921f2408c0fb98110faa2af42b6822b25321a4286cc94b128623b411d91c2937302ac0c1823b10fa2c7c3f2c6210d635394583418b8c5e25e2055c1830156062c704823b03061f940c18397138a100c35847e58806478c11589c5081a239487c92991b651f6647986d686e31f94300989f0bbe067c901418baa4e593411d927530221f543dc89c50c86100c188950520463b840f240ab830608ec86c8e091b8a27140c1818b01561f6c916822b0b9a189c6bb8b2d1baa0dc493d80d30ef220cc6f940ab8f5e2cb47038dd50fb202aa0c5c7af138a060c20688e311ce2324487965b1b66375491589b91bd208ac2f08631031543660c1823b1b8a1ebc4e2840d11d22184473890f080638245968d252456033c942966d1bd203f42e6877921b208ac8fe8df2a577271420652b3a4024492956cbbf0bba51ea953c2631045060e0c18bc704462e5a0c1cba5030636c640495268a1f1cf42874183aa464a9c5e586412cb636c43dc8bc7039a100c80a8737255a4a541fc96df0fb62edc9ce822903062f0c29c8e41172d) (q (ReplayFast.packedGroup 6 0x3efc4748f76921b3f1c4868fd312cf20043c38fd4921b0af416682cf05863efc51488e9afce3f0a463d4e11f8522360ee91bc84471cf46fd4217842e088c3f4c241178d1ed6a5d910b04d51446768903487530af43f4430f90023b5210bcdb3178e14ac1118821061e085c1d4851108320e64ae190788a230e640ff85110fc20af42ef88e8875343642954217861e07fc704852b042e2cfc3da8e12842f0c3c4108bc7044638242958967121a223472a87ab118e38fc406932b0752259443c859d042e0d043e1490d8fc2259c48682bd21c60bf423885df12f6106c2ef897b1cda105c83c497b9dc621f47c5496781a224365a583dd0f9d23a677c887d1f2523962ef93351ca26102471c77902f21642465c555097a5b1c93348c783fe1ed68e787b510f217a4b45487180aa034406c8b5a8fd33dfc8de96c5224114ae6bb8db3119614ac3f48e0910e206141108ecf118d21c67038185036607fcaef94850ef221c441a969e919714ac6d087e8918f06cc0ff897b0bd21eac870489783fe5fcc6e2488d96a62d8a3f4c2230a562f1c3f4839904823494421cb2d083e57b23f4ce091cda1f3e20e841920f11ed61ee934e8e1315b43f4463980aa377a2e7c0551bb5159636693308a5736cc667830f0a56088c6bb85cf030a107411f8b2d03a23f2c4be841f208a0fb483c98130e12073431c856520e20e3401195ff20fe37541d3875120621d2c840470987da1f8410683c1083a1c222e7c5cf0fc20fa410683c1083a0614384c6390e111d8e39e8dde8e3701546e5452b8a5636ca388c6f924f918e60e8841f0c711c2611f8b2c8c733f2c0b985648b9f07444658dd48acb3f2c82281a31d06010c7ac81311f2514ae18786831c0d144692f8470880711c40d3941082df05bca3c436d80aa37921a2c5df038a15948ff87b50ee20e3218dc0551b510c3e1118bc704f708f4667422380aa378a09dc0fd027502ae5de805581560744201811d00a906c60bc84f31a090156111894b128623b402a81b11119088e02a8cce836b41141658ff680ab09ec02a894b128623b4b4381b5129624e443d893b0c4206c40558d6d260247bc11581792cb618c427989d11ae106d64a5894311da5a1c4a5893b241e243c0d880ab036a3fc46b588e10ad647b414e8d12836b0e9419d81b10156100c6bd836d254e35aa02ac27b067606c40558403036a088c1a28a7314de375410280551b8a0c3c3f79631202a103439b831b11ca239c4748df310f6243c4ab930104561e5c8fe8de924561b343d687a90ec61f0438887092d390c3e11183451baa351470340559baa29bc53980ab0bb60c3c91885cf0dca0154473822b02f2381c48784f32c7237a2111c1b51d5606c405585db041a1f9c7f88dc50446381cb189811158250e40c38d830455088e0da8ff11b8a0d1475581b12c6202ac3e7822b0ada1ebc3f3820d0bb610345608ce124f6238c47288e702f21de448a8fe3241e37cc2b5862f1636499c90086171bd237ec2d884b108aa11ec7d89204836b088c20192a7074a02ac6e28e090a5606d21a2c1b11aed09ee0d8863904f60d144a5894311da22321a2c3451296250c47696870e350d160e9894b128623b449d920f0c4206c405581d1080612dc9438185309a210c20681af07923dec60081fd053a092c68b834514661cdc288434583a6600488a427b8c720d1444b923904f5225e4a5894311da24e443d893723aa24ec05584b7030a10342d38c01253e09ec3aa880a868b18e41a2890c911b5a1c65643459296250c47681b1068a5a1c6b4471b836235a21a2c20d0c86252c4a188ed1272231c43d893b036202acb809287030a103411583c91802085cb5087e11b0650e41e383132a660d1231cc1b10156176c31c8d771b663754102963124be0c6c206929d045637cc47385a7121e48dc91587791f9918e6a938639199e1ee40d88a6724e918e60d880ab0bb658c420688e7241e18e451a8db28c7302ac709818512ce351a315d2910bba4c8494041b18156074420181b1048d101e87b95b8836306c4b2d80ab080e098c3158621129624e449d887b0c720c0468c930123de08ac0bc84f32dea347231cd28b0c5758b40d884032a4e405439b965b0fb6101c13180ab0c5608ac8dd8779106602ac0c3840d11ca23a443d90f912ae4c0410b8a4921e23992315c1b10806549c80a965b080e1f6c93587030e6e103447489570ec61b3c69244078362073405581d1080618ac4a5893910f6549c80a83f90e6e101c31c85110e3608ac9808da68e3706c40e6965b0c56549c1fc8403202a1cdc20380ab03a218e428887b92dbe190c318871b03fa082c104894b127221ec31080ab043605e4b488dab22ae4c0c8b2471b83620734a9383f90806405405581d10f721c6a288c94b126e245405584b7128a210c2d281fd0bea08e407e81150a223742421c94b127221ec310921d015518ae201979d01563824315822b23761e1c6d9462b9b6658b405581852cb618c420181d10362101c80a863907f21ee42ed929d081a169c47288e7246e21ec6008779108607f4104821b28f218ac2ee83a31abe1ab4b76982e9087073438dd0d3047118e60e683f90f7210268699274880f02ac0e8929487ab1d2c175427b815637644a28db6844737548e58e08836302ac0d882230c42252c4a288971272) (ReplayFast.packedGroup 6 0x1da411c87790e064bda1d5c303172d0a963e68205077e468cbb483ab06261de438182a517fd4a2e4588d16a50f2c849198b1e827f244409f8bc12e5a61b2942c5510a962d4293ec0f1243949ee4d58470a4cb2f947ec8adc96f717242ea8b7a833717840cd5261888e3ae292fc5390b921b3422a847d0af246b2912d2250a96395a912c5390a8a396c9128e58a4a712f42aa969328da3f6a60dcc1b030e2e4a91ccc530a5a2cc2917c5c9245d48de3019264a46b0db4628522f830e4022044c8d30baa187c31b8427040a402456183ad02f6094c0445009af5259ba58bc6cf162d2a7e12d825920122a7a90ec25912a212ba493c3f5124d480e2578025021a092a034c53300d147b6bbe92a28a67081429951eb8a96376a454c8a912e115a68fe8b74884f109c2b49174832721ac0c951e38a72312a8eed4e51ab11f460cf91ba80af1f4402b418b8ef21e040c551db8ba64a8c49b91c7a222471a7ecc62d1fb1062e0c58470925b18b4c4a967c87a70684144c5dd07a5015ea7288e12c7215ac52882890d9200a402b892d0109473eb568470a3975d14b3e51c7a652371a8b6c5dd22d946ee317969493cf153c03e890f1206483c4f34fd9947e24e443d91c51fb111feb3e93090a9a01f449d8903241e11fa4f3c47f13cd27fe4ff8470a36f5ac4ba151ab8f5e4d82872c66121c9066e1cb81c50336025c0fd51758fa6081447d517183d25f928a2c055164544fe02a8306a25b1b3cb08512180aa310a88ac055187d340602a8c4c982f340402a8c1699fb33f402a8c108ec71d8c6f34625a38a1892887cc5f10222dfa885c3db07ba318a0ecc54f0d9a01f40ec922a880f247c20350f3a76e311a7b7c0552cc53cbe2178909238a59a23b6c055189104d609781351e5d04ce0998f6e8c4b18943b650f180aa307a871c055188d3c6623d8f190d0d425e2a28b5a9ebb0b6c44a4b259eba425a1bfc37f1649438637a82db0d42365a53fc19909e500b60168a7e8287050cbe65041a0723f0c2bc9040a12f427c7af8479212d3a1e97d877721a925ee743897aa1b300fc138501185823e72215c42b085a45c27a2c6f51e8a25027fec0551cfd3dde7618ee105963ab27a2c7e10569399e7338ee09e6f3ddc7cd85791f45395672a8f531f1604cc82b4ed59e8a436c07b42c59ffa40dc1628f989ae33cdc6b890109c7f38fc8224dc39b863fac7a9829b20b135166a28ed51ea53996bc5804d06ae582c73250d3801260f2728c2bd056d26e672889b8a19b10e48875071816e0b642654ed59daa415a814c46b0ac53fde3598a4c9fe72c8c02a8aea9fbb01848964fd5afa6079c6c44fcd807e5712079c2bd01e53f2e301985e9e6f35c479b8fea9f8f253c3cb93d4976709b4135866317653f06300913e9f6718049da4fb18c064fb27d7c1c104713e566f18055189d3d6680b8f59051a3fda0d4c66103513dc67b8907c92cf61b44b38ad89ebb3e5484c847b1eb93e5623984751ec13dc680b828f1fed3d262d8981886cf0d9c7a4828f052a3cfa7a4d0031ec20a3480e4f37851a3d4a4dcc9b91f153be60b5882e9dab04b47d74ebf83ea078c2e24e838026002c05048c781863e544634e559d063952755c62f11e53a8634d889e9d27190cc154e8d838e08e20d4c1a905093a2647a89fa9d0704dc0988f9c9a8b35147af812f1e6d038e01f8ea081c3011402685008007038400180e29cdb009c0424e67800a3ab2732d4d7313a0e8a72acf33026a3d7a728ce511e66049c79b4e51825604c47b84e4f82623e82720cf151e0615e475b4e3fa0fa0a747ac4e2d859a429224fc0630076056424f4dc39b863cfc14e90029b870a6414b8f609ae361a414b828b1e91357e235844c9abb11ac23a98452135351609b812b1f65338616986fb1b2d32ce359954096c7018c5604b53821614143a34b3f83e6092a59ec49322492c961c085c4893f079c04f848f093e51d2560c03b02b23afa558c6a105c23b0206ec133099a037236cc6b30db129c634f93b894cf02a409280da949b145c88149c5938a59441818d5c938b27145af43cb988a310c1e58c409453598c622497daab2314a37ec6fd29d525ee7448e8d0a823a4a111c2231c11259e5928081160d24363668c1091d31bd48ae88c781f60aea103c2072c6522368ae91448a571994339872c842f085c6d94273857a439c40397991fc9085e2958217104223a4463890d03a2069c31882bd04e61ff4400888d1daa010c27a84e51ae62a3cc40488d918e14ac15e88e9042e2434139960503a225f44464411834635cc92942739042085c0e881a70c6225f429582bd14e248240218d7312ce5db4139815d0821259e15e955d1fca5cec5338d82921b107c41348c78a56085c410818512f629347e381850456259c7e9890d059a0b3c16186331f7e231c5144a4d842e0614526497b857a18c45268fc712f60af416682cf1f7e3ddc99a8e671d712936413841b1f95243615e8fd3059a0b3c1618fbf14523f0c0228e67016e439cacb48e9842e061441081d10a56092c47481a708e2107c48648e98a56085c0e88821057a18c4474897d274229345389605111929c615e8a851efe5db4533c7e12f31293610b81d1083e092a474c63103a2061412582bd083e3f1c474897b9fa6200475c97e3266a3ddc1658fbe91d30af416682cf0586))) (q (ReplayFast.packedGroup 6 0x13e02b871b0fc61bf402b80ab242e075c49e8957064a013c12543258dfa15743ed883307f21ee440e8737039a5b7c9ce80570c8601542b6863124d623a43818725064a0f7c8e6941b2e3a1afc811834b07260d24bf182e505e21d92192c055142239bcbaa8aa6809f02ac90b893921f221ec37e87e303ae0fe40e687b92dbe1f6c40e8205273a157402b86210456061c97f8a49018e10bc216804f21aa4bdc1ea404f87f207343dc96df0d7e1af4811834b07260d241928f7b00e6013c3659202885b10b42f144d5a24a1a4225dc0551d8a36ea1eac239103a04340a783d488b303bc25d4457ae5252d49d844318c424d74218853f144e115c22c818109aa1df43c293e490ff015c411480ba42e24ec9078055278236ea3f1c057104d15762ae86fd00ae02ac3f08263041a190c90b893b241e209cc0894391b0608ac0c393c10e770154c3d8d3c8157015c055455d8aba1bf402b80ab061601546b783a1104e1f6c39d98891a951cee90b893910f61cec71b8069128249aa2aec057061602ac37e80551ade188490b893b127a483c4ab8827202a1cdca5a873b1a963f9c2ae9225169d1cee90b893910f618841028e3700d2087410d8797018e05e48de88951d711bf602b88288d6308a493b46a9864e1aa2312c895136d0efe3128938854b24e4b3e40c98a8e52f203cc7d3270a262443d88d5238a0a9202bc0c900ae01e440f8621147e24ec90783bf1fce349a1dfc81f1791032620e80c8827b1e640d083628193032402b8079027a249c2a8977f1276483c49c90f910f618847f392510456345c0db856b0f5e61b49cf887f1a3d04f61df80c900ae1544bbf893b241e18847f38d18819303241ca929a819318841df805700f21544064977f1286218c49e8957027a4a5a2cfc695144504f61f887b9039a493c5cc83030d9e4c443b487370e06207465c841f01fa04f406386fd05d50efe02b85512efe24e48e2887b126e234c0648621040a2904987933f0fa61fdc06381790ef21c0c09fd89306bd032603c80570aa2207c51f893b1286483c43180c9027e0efc6bc859701fa0fc440f8d790c423f9c09186431aa61fac3f39393120e107c20e85b327823e2443e822a877f188451f893b241e3f9c7ec8d12827f048c40f813f0fd60efc39d8d78877f3f645d240c980ae28fc49d920f120624e48e2887b126e01e42a88123103e1884c398d790fc61f4c520933f0fee031c06487030e1a1c141df8fe71a250efe31b89bb175a174cb56877b175e2b1c3178bab2ea61b34217847d0b3e23f47c342898cfa482c51986fb0dde0b9a02bc079077e015c11f92171276483c48783f1103e1884358880b0be25b44c088667055e0ab4194889129ca4f04528946f2c72267411581790ef22c3c2b6916d0512177492096aa9123485c49d890f127243e43108b09134e2d34a59987b140a508c92887a702f22d1c3bc822b0bba0a242b68947038e4872405cff116411ac603c83bf00ae08fc40f862110161ac490b893b0baa2c245a68a05245e22445a3822b158e2d22405c3f1103e1ee40e68395071a2cbc10292171272471449b88d30c425adc3e980c70fee1c0cc4945f190162d0a02bc3bf242e24ec907890f1272471449b8079103e188431b823f14d645c45848b131a2626644cd946f29421dfc3bd85f100ad45c6a728b1e94d70efc11f8079103e4ad41ca8a6b22e22c2a535d217127247148b88b1314d6344a8b8d2171276483c48785d50c4252ccc3d94230b4e05e40c381db0ef20d8c11588950b2617744b34ff98ef205e41b14f878c5a45d274ac61f239539362ef917081bb11d406e45cb8b964b0258cc5751631390e21594729a930154b414a67804e299a60bc79324c12a0e2388c168b7b48b454142878b7a0a1a538c4f514e102c60588a5084ff096413f438bab9a0e2a5ffc663234d2ea600d8e948dcf180c373485f8606217a50ac5731ff1203e155880e8b7716ec7c34a138ef21e5c93d492ba42e24ec487922a920f3f9c6a4480ba9ca2c2a39dc62124ca3f64315d4e5174112ee39082ee827f2fbc7ec8ba880f3208403c813e87bf15b49ce862a840705e42798e4c8403390ca728d5480f3485c49d920f0c4201e411f820116623f9c6944201840218843d594b3242e24ec907890f251658e452893c123463472100c6210f5652cc20c8263039a34641ca98130c421eaca599217126e475410287d71e764e5c39c873b273a08a490b893b160e284c50a8d21040211c431889e71a3a56e494887bb2501080690b893910f6188431b8567030e26ac3c2877d120e12ec49540798832485c49d920f127221ec3218621047e01e46bd92391bb2098c10687e11b920f0c9e094391b0611c203cc419242e250c431893b241e24e443d893723aa1754321822100aa202c5ff9287041a1f841e194391b0611c49e081871ad62c7c5278a4b01a20bf42a892ff125e05042fb82010406609403c83dea50f485c49d920f0baa18849438db9287629449e08dcd234705e4279847097ff175431083a51d8a61d4943480b8c42098c3d594b31a3218843d594b3160e61cc689413f904204fc11f83ab15b10efe11f8ad8827f2f2c31092970f5608fc56c8a3f126e475420c8263039a2eec3eb8f3b10162f0c39b8a3f127a255c4a188631276243c2a885d3172e04fc36780fd0f7e) (q (ReplayFast.packedGroup 6 0x107c40f83f1075611c43179217127247149db80690ad617dc99f8779240216cc0e983e907aa20722fbd4971c5d15aea4b8e1a87ab1cdc1d584710c5e15442b69217126e2454321856b0bc6185c11c83d509624d7a2b5d2171276483c49c887b0c4207f4117821d018e26e4039856a8abb24ec907893910f6086c1028a511c190fa62d887b323050eae90b893b241e26ac9e08ad68697076402781d300ae207c08a832527620fa42fb841f132a0d2c1d5855d0c06082c6b9917b21721d2ca4a82e48abb107c40f83ab041244642ae43ab83a60fc40e693b1075608e22aec60304124654b819575066d0d2e027811500ae076440f83250aa2074c9d8873707d217dc20f89950c42485c49e89571276483c2ea862f069605e48bd8173034647f4a4a80f105de1c0c2ae87650ec24024181886e8697013c08a805703b2207c192855107d217dc027862f0c8607640e993b1132a203c20f83f100ae045436587470bc607f4104820b22321d2c1a546cb8cda1d048628336869718bc2ca84450baa5dcc4a7834b05cd17de90b8939238a21ec2fb8d791afa4cfca2c87791b0247f43179217127221ec49d85f713ce35fa2fbc6211fb214b47114325864a2d021f4c47128ae36d20ecc5f700ae485c49d920f0baa1b2c51a8185121e07641f4820d10421f841e0804f2e024ea4c3d8c010d9a11c43bc863128f6177469f46cb80ae485c49d920f121e208402786cb2782238423886312666177469846cb8bee013c6d24691966a34b4bb28e0c8bef07641f6820d10421f841e1826300ae485c49c90f9030a1a4415783c1065e49d4b6881cd022a190c31085f708e218c42d285bb0f76455c4b38f7a8d230fb410687e10786015c32187e12872360c34845f7a42e24e487c984883b3045402b82630c4225140ec85f68d23612423841d9a42e24ec90781851242243c49c89450c4235542a88f170f564ea460081d908e23dec3bc86c71a9a01cc8fe85dd27924de46a745f796ae1eaca598b0a8be7437419b45a5911e18c486a91d10cf9098e1318057009e188490b893b241e3f9c68a455d9fce34b229bc07b060624fa192d2171272471459a9459245e2cec2388ac70c5e2b32131c115009e2c720ebcb55128a2d0202bc1d7041a14dc027805703a60fa440f81150aba28fc2a88939238a098c19286670b4a178c5e4890b156e2f822f1c56d1589169686298648abb14dc0278057103e04545708adb156e2b7229bc1d700ae0f96b26927507571074a82902280af075c1f4820d009e14dc3f083c100ae0eac5ed8be72356174c658894b08e224ec318890f26161de4a3d85dd233e2fda1d5c3e500ae075c1f48537041a1f841e0804f295628fc49c893b21f2243c5db929908e218c42e98bb92616467c3bc92ac80af2f2c1f2853703ae083493a80fd04c6252c49c90f9253211c431887e10ada188402b926717820eac488453784c614dc2ae8c05156e2f9a29bc26303ae083408a927501fa15745718c050f12252c939878308e224dc49c85f70be61f2c57f856d122a5f140bc8bfb0c5e4edc9338bf70a6e2ff22aecbc924f2098a286c3bf1295102655b8bdc83af045413181d7103e1434310840915be2fbca54927311be252c2a885f717d624e449d862f10f6471457f821d0fe605e40638703276e5d4c5f4853f885e53ba204c1d7103e1022286c471031a2c644b141d79776075c2048631040a18841f297c50a1a2fec4a58939127621ec8f78179276e27445fb450d87ca075c204850d0c62188451f8939127621ec48791ef02f247fc3bc85d3286514362ee84bb977e1eac8cf440984c6514c5e443e5822a2b620ebc263039726f423841af831a33da08ac3e5047e013c08a81d30c420154204839f03ae061490b8945096e51847bd893b035e38ec039820d07ee30040e593930d8e053c3de8d3c881308fc027811503a607341fc87b927621024027811503a64ec439b87b9039a0f9411f805503ae061490b8945126e24e449d891521f2243c90795cd096e61249d48e610b4a39743bc856d0c624894b488e5723fa177498a8e5925ba396a216c16309490f96027823f063501a6264893910f63834707806907bf18bcb4843d58992485c49d890f127221ec7088e1f036e01a4b1c87af273e38aa1b4c5390a962fd2192c471064a43eca2043258c4211c46c68b1906d1098e0278bb6822b04540eb92171276483c2ea823f009e01546d48a351b75045611f81d71046485c49b891500aa098c93a80fd02a204543a487630c7214e4a27850f0a1a3ca473e84b12165098e027823f03ae01546d489451b95075e02a823f177902ae2a586cd291d015e5e185390a1e5dc2027c04f0dfa1f8c2ae80ab03ae20d4192822b04c6015a192d02b07ee08343f095670c86223c1ea4263a42e24ec90793c080af1bf42ae804f015608343f095670fc60fdc0eb883504c640ac02b864300aa2a44192822b07ab360c8e689d30f6e1d049024325830e1cea027c05700aa372c19286fd0fb602ac90b893b241e013c2ae8057101608ac3cb883307aa29440bc83e487ab157419286fd00ae013c055880b04561e5c3ed883307421cec0bc95ee810f47a4043434b818e5b9cbf1432590fe013c02b8325242e24ec907890f00aa12ec72496392782294473a970904550c9602b804f0c4201545ef895d17e5) (ReplayFast.packedGroup 6 0x24e487c8621064642147f68a2f302624f44ab893b121e24dc88881ff00aa3f3c4109777257e4a845098ba313ae1de440082110d9e45843df842f2366529487b8bfd04ce011429c80ad0a025bf45fd4117848216ec238804f0c4216942e78117103e18e6a728caa8b9f013c31087811356173a2d2c04f1716169464f45bb88e20e54120804f124e32ac5ca85a5830e61ea18ec0cf0b7609042d2847106760e942e495811496293c5dc831d0f5624aa2ddc2410b75173ea728b828b7711c42e48621019e1694324893b241e013c5c393c10335045e02781168b4b202423885c907ce0e5412090c91276243c41092bf0ef2284c3d587bf0d9e2e5a286c25b04aa4212285c9e306c5066e0278cc0819f033c40f84710a1a066c067850b0b4a07fc2dd8ab31b4d169602782411601142e40f850b03fe16942ddc9bd1c45169655994571799142e0278cd70f1233e20cdc50d0336033c40f85a50a1a11c419d85bb219224ec5518aa517de142c18e45bb88e2432449c90f924a22eea2d2c4710a1a013c0678b8d030e608c40f8cf88ad7013c65f450d819e207c2b58471219224dc88893290a1a09042d296ad16991696067850d048211c4864893910f624dc46991c5178a0c4c7018b2e8b2f244c883456b819e207c2868471009e0904b568b048a67013c668450d819e207c2388e8b08e25ab45e4411798362e4ca308cee819f11c408b80cf137a369a067c117019e376218ed0c91276483c49c90f910f624dc88881ff0b92061c4d581b326da4bfc5248a5130f60c72285c6cd2595033e08b80cf0337090459040cf88e2045c067833b033611ac285431d8efa0754c1280a9063a5e82285d0c9126e1724ac0893b241e24e487c887b222207fc3108bbb14a6295c0c389ab03664db445892ff14921df40ea9825015239b418ec033108a22ec415831d1075066e08b87ab177624ac6e640cf819e045e08b819b04824b94598419b822e09040278afc822f045c23891b1033506b63fe980883374b945e5411788e2432449c887b009e14cc5c340cf809e330a04ecb87009f013c04e85df0cea0454286819b0476033c07e81c1022e015454f86210d2206b46b780d1069b15447bc41ad8fce08343218d830c6215b42dd98110b8a1bfc3db87b30b49027604e81150cea154411585c90c4206b4323409d80aa0454286804f033608ec06780fd038219d42a8822b0b921884323894310c6165c6b7958925266044285809d1052173c3659139122102762f0866730221f9cac4823b07ee0274568924d00121184414834d106a27d21a6c353069a15fa285c50d0336015408a804f0476033c07e81c10cea154411585c90c42191c4a188630b2e35bcc0895891276240c28588290f0a15ac2e7c11907ee083431987292cea49f4bd6450b8336015408a850d009e08ec06780fd0cea15442e486210c8e250c43185971ade1f9c49d8903126e24541fb88290c722ccc2e7925f235a280c2854675809e08ec38d456b822a01546f08ddd12d2346a28fc66f0cea1d1428f455d80fe40ba285cddf1bb6142c6ee43bf8c420efc32441af8c421fd20cdc055022a372c08bc6210ba6015402781150ad615740d7822b022e191c49d890f1272471443d82050dfa066c92c92a9022a013c02a87e32f8a35643e58e7a8fc72c345b087cba572590a0cdc6fd0c42174c02a804f022a15ac2ae81af0456045c323893b121e066c1028b371a5e38943678899133e38a40bc96710b211bf631085d300aa013c08a856b0aba06bc11581170c8e24e443d96ef276d045e2a886fd276e462c0cb8116835f066c08a8055035e36a22e5c5450a722aac9be8e76886310c42e5478580aa04546ed45f78bbe1e122b5c1150336015441486210ba615745ac86471276013c2b5822b0bbe18c43e485f68f0b07ec9988e4c8bef045402a88290c42174c2ae8b590c8e24ec487893910f608140278d572c86238c10d456b80aa045431085d316b2191c08a81ad80aa24e487c92991b51066e2ae804f040a1a4491681ad0335045e4d485390dfa045c5ae811921d5066e2ae81150c4201540cd85f70ad628fc49d890f0ba6045402a96bb0f8d17de58694e51689066e08a8055033615ae3678d1a8337015402781150bee15746a8819b072e15fcacf8117129624f44ab8691074a15ac413473b8606032238dc1152289045e29485510a721bf44cb8b5d004a045c87546fd8aa2425a365d1dd1c891a4608a88288bef18842e98055022a15745ac8647127a255c49d890f0a1a1b6cb2b88290fb659c42fb8563213d17de3198833100e4fdc9f1456b83820fe43dc9015072e4a0c1c895050472180c10587370fb61d9c3b082f127ee1c0c40383511c69157611d804e8a1b045441343f180fe50321eac25b258906b60bc81ac875732dc17741ad8c42086c0d691b4869719142a586d12db10c963e6850c84c736dc7058ab71b91076636d85e12e31075e3a69066822b08f40274057845253d2027c1150496015c13181d9103e175490b893b241e28d40278dc704c6573402b404f83b20f9402781d9103e015c08a92171276483c1928185128a075c49095cd1aa5075eae681d6864b015c90b893b241e24e48e2804f03b2207c08a8621064a0d2c7f383ab0d2234dca2c8d328757485c31083ab02f21572034d2171c1a385456380688757)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7fc49c887b068e061c49e8957121224ec2b3863707e2021ca2481bd0f5e29ec53e8df70b5220b44e5871709ae089a043cdbf149e292cb93871709ae021a1f8c2fd0aa2192449e89571276243c3f086370c660fc4a2481bd0f5e29ec53e85a9090620b436486cd08490fc63198dc91b820fc48758dbc89071efcacc973287e35c7cb22973e833711c4310804f0b9202b409180c900ea207c324893921f2169402786210c9224ec487870d0335032603a80ad08e217243108649127243e424181ff0192258ca02857d133e1de406380d1085e0fc40638dcf27ce35b21f8c07525ca207c6fb93e71af5032623880ad00ea120c064881f0cea0e6c6ec85c90c42192449b8915222220244e7871b1ba2071468c855102f217243108649127a255c4a188631276240c487830326220fc439b8dcd2e5a43f44c08dce87e317242a6921f0da60fc2064c4830cea02b423885c90c42192449b9111265224e443d852d25ca07fc1a38075103e0322286c0730e75032603a817908e2172431080ad0c9224f44ab894310c624ec481890f127243e41cd8dc9038a14346fb8d290606217c064981d1bd914366bd85c90736143469484c914f615442e4830326221b3c46686e10aba458490f87bf0d161eb43d4865a8abb07144b0822902f21de42bc836310661574134860d25f65f5c6f64483809e330c03a881f009e120c3908cd288631b342184721815a081423885c90c42192449b91d50246159c02786370fae3cec66488fb272e332c06984b10e6e569c07e897f0606326a241c075103e02b410284710b9218842b3804f19a61544324894310c624ec481893723aa18dc3eb8f3b11f64e5c66584b10e6e5cb4663848319351bf64df8bb48973335c66a923319c50efe00a88f6864b369c9728db684eb5b64324407588e201d446b847100ea1e24299407580ea36d419283bf0e4211c405681ff0972154403a82750b921884324893d12ae24ec4878dad0e8a36940de86fd26ce5b546d54745ac9a1cdc9888d148e4311c42e4862100ea192449c893b121e471449b91d50f0250946db43bf88e2172431080ad00ea192419289371b5e4f441df43258ad601d603a8621064a5394693432584ea19d4192929300ea371a192c4710b9201d4192804f0c4233441accdc72892382a192c0750cea0e6c13a832307ce0714354944502f20f9c8f280ad0246013c1918fed145e11c42e486210c92258c49c877921f20d742be90e120e210bc2808cd103fe267c6fa40758e4209d433a832525261f9c1f59589073602b423885c9009e15447ec94411276243c03a82292f361d1492683588e8b02b423885c9037a4d9c07f81010aa2510449b911103fe508449c887b068e24ec48785670c6e608c3c0936b0f5e1bf40c084230f7e24a45308864844f1b242124075815a11c439081ff0aa2510449c887b068e24dc25c82750cea0c9494987e707d62024ac4839b00aa1d1403a982326d605e4211842f0bc20e941148a4b1b7e493411393db094e154c6e04075815a3f6402780748e8b11c405687810aa2510449d8903121e36f490f8d168e4311c42e48621009e09d419286491276243c33a92930e42066a1acd8230f024dac3d78179085e0d643df47218b921c36b898c9a8dfb1ebcb9843598d8e51c2192c6fd0cea09d41928358897315442e486210c9224e4484870c844f4444113941f284212e41f081bb0372620a1acc62108e217240568649127243e41ac8909126e44440ff85510e4237240de9367284203f46ff90eb1bee1c360698713130a1c32390c4710b921884324893b121e37243d797311bd90c9619284708e1b17243108649127247140698713139a1fc44cf46fd88e2013c1928cd2890701fc24146cba5ca3a4213ac2751b6a473c6d382758dfa375c37e86cb04ea19d2150d885103909d620f84710b9218840568649126e44449948dc725ca382c50e827507de0e6c0e286a9178a08a449c887b0a5a35e44b081ff21f2143449d88a50efa0a840bc81ed069e50144cf80c71bea0bbc39091990d7e2362150c36304ba349c18186cf054201cc03f90fd1bd51bf623885c90c42192449d890f009e1bf4b5685c91b725c4c02d46fd8d9619d423891cf064a376437e8471015a473c17885c90c42192449c887b03fe0d1c49e89571276240c48785510b92294c68c878126d61b3c90f87bf0ed21eb43d487130e1a1c1432d46fd88e202b41cd81c5239e1bf41f786a9178a1df40e2864130461e040bc87448efb576c3cd910d2b411d161b18d1906061b3c77881d920d91c6e87a8dd88dfb17243108649127221ec4d98d6c8d97013c668804f239e330a348c62125ca51245ee41879276483c49c887b126e44440ff818703664db4c0392fe8ceb02b4323c04f2a6d02b623889bd0159033e31996e8815b033c0568b1c819f090423880cf11ae11c406790c912725b24056965d08e1173e07580e5130656322ddcdb7039756046d241178c8a340a067c0ad039615aa056c0ad0fca033c0568471163e045c2e48621252646fc1ac45a5848a0d661cd832307ce474c96191e1145e47940e28d67210a4664410831da1c25504873835904c1045e0278244815b0904067831d08e2432449d920f0c4202b4a7293c1172d02b6056811708e246c45dc40ad822e09041f383952586479423885c92192) (ReplayFast.packedGroup 6 0x7fc31086370baa5adc0d99217201256d49b38937127205e43bc80a911a6109c43d91c502061fdc18983ad04a20b2475d88af0e86040456140d79776252c03480d71b9e24e4027893b121e016c3898545010e1884439942330f604141a640d79776252c1928821009e09141b288090676021c091893722224db407e92b7127a255c49d890f12723f8c2ba862100aa1c4c52b83e114a6237446d88b501ae374408383070e7e5c7c39b96231b99041e38985450c4221cca11987b1b9a04163bc85dd0335035e4248713126e44449b681b30baa24ec907862100aa5ee4082810701ae1d0c18381d52e3e39b206bc8f5117e1c4c2a2893722224db40d9893b120624e448481ff0c4212ccbdc85d9020a041c26980d70e8620bc21a970702d90c960348dce863f151471994db2efd0a263bc819b82f23cbc2c94181809e368a0bdce1d015a2faa08bc04f06322e3a034c1811bae06040bd81ff022e01a40438da7015a066c20485df12961e0c55b893912762bfc487890302f215449db85651c79066e08b819b030205ec043862f07de2eec1cc96730689066e0c08dd70302066c93c894b0f0624ec48796431aa9066e0c081171b4d060604382890bbe06040bd811700d218846da819b063e4edc0bc91ef10f624e451f431f8246252c467893b1c9623fc48789030d9a0c94b65419b822e066c14480870c5e18841cc83ef068a05e451e91ee8513045c0c088bc833706040bd92e51c150606043819b030105ee0278cc3009e33440bd819b010d05ee08b8069010e18bc0278ac728a6336423f8b88822f05ec03480870c5e06042ef8979033e163c3bc93b7085e045c1a98e62822f1884027806902f6021c0c0862f12f21de40cf93b70bbe163c21781170736567c091831f0512252c49b893b22224ca447f94ef1c950c7e310804f022e1b2c18f894c822f340c18f811682f701a404381810bbe05ec4a5893b010e177c0cf862f12f24edc2c7842f0ef21544a778dcc86a7252c18fc5510d9a4fd449d41818c8e01a60c08dd70ba60c7c951893b121e24e443d818100d2021c317824106a62cd4b60927914722d0c5ab817907320fbc1a243538bbe18bc0c5819f276e163c5a892850a7d0c7e0c08069009e2c0467c804f010e28249be8cf30bbe188432286cd0a9624e449d890f12064cc40bc819f19ae1e0c57f4181810e01a42ef85d30c420c7c97292a3030224dc49c911110f64ca4120862f16ca26c45a683ef07320a24b778344851328742ef856d157a1b0c0e28399178a0fbc32098a10c5e1f444bc86a906e2496c20f828910fa28cca5a84ce864b05e4998431f809e334404380690337177c0bdc5d30301040e1ca835e80d305ec6eb819b03fe05ec4a5893b121e2084043831f2b9a0c941f8806906a658e408143f183fe074c4a5893722224db407e92b7079218bc51983f12d22040a1f8d1fd21d65992192c31f02f60c94043862f06a65a441a64353810e013c9db817930f6016a1a6c04f0c4238f4a72805a864b066c18f817b129624e443d80870c5e0c941a6969116a10d3604396c3276d0c961ca92b7079206cc4a5893b241e174c0438325030e3732192c3df010d0c7e0bd8bba8337013c0bd8b8d009e021c0cd93b702f261ec650419b809e18846798873194105ee2e9819b254624dc0bd831f128a471c6da819b063e05ec5978395256e0f240d985d3254624ec9078087064a061e2ee93b7087247f42ac8179030d0c96043862f2d2237aa18fcbc902f7066c2e992a3126e44449948939238a21ec46982050992021c2ba87d31482514c98490091d2a00bc3bd832526da05ec4af83ad063e230c42a91ed2f110c9601787d31272471443d893711a608144af8fc50759066e027819b1726013c043862f064a4edc0bc987b19510c9602780872d22340a0cdc0870c5e013c1929453158e066a192c5d309924c24804877902f20c94189841d06bd0c961028621129624e443d821d238a24dc46987d3145a3a52113c69117e1066e5658b88830f07541a9807326750606ada91a12011050616790568207386c5f48e63015b222c90b408780ea207c23885c90c42192449c90f9010e4a646db80ad08e217243108649127221ec03a8087028207fc1a390f9253224dc2dd818702061f844a188631276240c484891522221eac4e78a43176e291c6d781c5073206046d680d3133e10c40bc8dab21fa143468a41818b921884324893921f24a6449d890f030235a44198779235a1efc8b08dab0d8e10bc2f091e6830318cc2a886210c9224f44ab893b121e03441a6848301fa1b348758daa828317243108649127243e494c856a820717243108649127243e4027929901930c9465f408788e2172405686210c92066c0278123019201d440f893921f2169449d890f010e040ca2497131a51040e05681ff2f8a36fa043c4710b92188405680c900ea207c324819b126e021c0ff9111020651240de87af1af64d9ca10883501fa37fc3bc90eb235a37b2081c0750c6611c42e48621009e02b409180c9103e192449c90f90b4a066c49b80870aa207fc43d8d6b106a1ca43bc9161085e348c063857b09fa14042a984b1283e3702043c0ad08e2172431086491272066c0278123019201d440f90f90b4a17240689405030218841a680ff0202040c07e86491286218c2a882fd0282)) (q (ReplayFast.packedGroup 6 0x6be68a92ed1b5506863ac875d20b1062e1cd819f0bbe0c8c517826106b61a34760417bab12067c2ef89792f0a0d8c1af86010852099c0bd857f022d04f6044839b010e067c2ef813d1042035c04391df0ef2013cb3e8939238a5a14bcd413d8112208402d83eb0736090404380d70fce56240cf85df03fe1884b1485d32cfa24dc49d9111121e240c0c581bd0f5e5ecc11480fd2e262c1c44094211a4204f40f1924d1a3a1b348d685f70ef249540bd8362827b1f9c0cf959f2b12177c9ed81fb2b0a170c08b93ff2282099c09e832b2835062e043967d127a255c49d890f01ae345c04380d70315041636d8a230cc204120c5c6cf0ba60fac58f83030aa21d9c46687370e264ffc6df87a703161efa0ccc69b144502260278089048904fe27a9802822f5b44ae34089883a0222082ca2322a245b2052c5d5036621dc0664089811207fc02d80a507920fac08b4103a8721cd429340a5883e016c04488210fce58a404380a5020a040c0d087bd0cbe3a0c7608663056e51dc31283bc82071f9c78996292da215b42ee813f02c6055404780951e8600948a689c7078218bc3988fb915a6040a09fc7bd1a262e5c31080cd12723f8c68b8b1b1a3d0416043804f0db6288c2ee86630d3623cc34a9477056e02dc7bf979a814b016c04488210fce58a432080870ada188409f80a5077a3fb41e082af020a06843de865f00e6058c0aa803f014209a451094c528da01840328fb112f6171432590870b8e24ec9078199173506863108b97019a24ec4878d172c723472082c3bd055a49543f38f132c525b449d1810502c6023c7a18d94820b45942ee87bd095a14a4325893b172e4ccc68b40a58fce3c4cb1496d10ada02942d785b30b8e59bc49b893b2222483c0d0858724b616042c2865f138e2e5c0828073033104168128104834317742e385b30b5e1f9c78996292da215b40d783630cbe05e40d08583172e271c0d981d500e604120d7c7e71e2658a4b68856d069e099c0e7862f138e26dc082842900e6058c465819906d206ba0e7d6d12e0617fca3b82ad020a01cc0b180a128da25ec0cc81af9736421a0ccc1b303b504163de8b9726da03f4072c071224d029619587e71e2658a432096d10ada02943cc901924b6197c0c18b9701ca18bc91180ef0b1e0b941dc810481cb1884066893b241e243c0d985d526ce03f4b68901903061f9cb14865f02da03ac0ae80e52f8e500c21580250bfe180ca3687110f6e119c3628737143e28ea0c1d3b702da03ac0ae80e522ca0554256416d85ca0bbc157872a814b1f9cb148621014a05ec1b1817902da197c0398b970baa06cc90880cc82db1ef45cb85d5036605b49b3862f01de03f48b191f682db18842ea81b3019a4d9ca028939127603f4063920f02d214a40b6417b869e4acc2c940a58fce3c4cb6891fd07a602941b1817b02c6055404782e5055a3d0c93b417b82f60574072923a82f70b947de82ad0b12592a052c3d323fa1f9c78996290c825b442b68621069e09a4b81859328ee10a416c82ad055e490401280a5011e1ef40b485290c9624e449d8b97241e05b668b8d1f14a21c4c0cd413f8fce3c4cb6886db14461774134813d11e61a6434a947705de0ab40ae815522ca129a08bd215225e2f2a083c9f902a2147a082c44d01de138c1774103869e2c5200cc3230712040c00c96168207479415782ad06461e44080835b06ba06840cc879913a904068f282ad23c25b44133826921ee451a069c4f92aca13ea044c05b00d33f3c410405b809e016c04485d301a601a4683949f1276243cbdf408981a6022402d91da81a7013c02d8cd100b602240698241040a01a46fa97c5165d034e069805b179206cc25b8db481a7013c122805b020220845e4839507de016c4a5893910f6022471b8d7900d2021c693822930261ee44a5893b121e188443994b3284661ec6f5877902f2034c9a38dfd0c02060c55c410180b601a46fa40899bae016e080808900b6013ca298cbe8203022402d806902020c64027967d1276243c2e98ce92e263292080c0892cfa24e443d8a41018e24dc46985d3201205e43e98e950e064c243bc820500d2021c1ca83630202177cbc28261224a10fc09f8ec08203022402d8069022e0c643e98e952cfa24e443d8a41040a24dc46993090ef2174c804817902060c4c1d682c9072a031c49d920f0e06013c3108cb51f920c246528fe71605034eadc891f080e073c93b8095088203ac6d84089809e330c02dc08900b601a4a298dad0632022604380890bbe016c034967d127247140698241035e242c59a40d3acfa24ec4878e1d0f06590c6a7408980d2016c0ff817b1296391c49c405b80d2022402d8319124636fa02dc08900b6021c2ef81ff0c420c94b3e893910f609042f8854701a649a438991c5121226148c3819a8113016c0ff8069010e090406b808923720404be28b30820346e404380d71bed0226043805b0112035e0cf85df04c207142b686410f72287489a919905090226192805b010e177c120967d1276243c49c91c510f624dc8ea85d303fe18845908dd90a8a1c4c93482892849016e03480d70202016c18c892317c1016e3e9833b009e18842ea81b3118a485cada8937127224ec43d91c5241e1fdc3bf877b00b61c1495594b30f5a0222080c0d7063201a406b8bc10fa6) (q (ReplayFast.packedGroup 6 0x98c410841d2526078c204879f2c924142131c24501ea09d404381e300b60f9c20e80870032252c49d890f04d2098c68896cd19c509a620e862103b622c47054263856e33420f1c5df0ada073a07ac0f504ea078c02d834483c7107c07a8275068a09d407a82450832021c20e894b0ba624ec487826303c637246608dc7064a0eb20f1c5df0ada4b6c0f186c72a7a5534afd42638832252c49d890f0ba6021c2ef856d083a3b7cafd81e31982174c192826283c74b6c98586c70ef215ec32f40f584ea03d402d817b14d2016c204417b89aa375207ac41f02f60fac3f39629048a09d407a8075081210741f587e72c5229d4ac4900f0d9e412c51186db04d249347f4828d07b505ee20f83eb0fce58a4122827501ea01d41b440f58bbe15b41f596d10fce190420e80f502f6067c3cc81050f7a197c133912b24b60abc92a83c1201a453492097f881eb0fac29f841d0bbe078c07a856b0cbd0f6e20f8f5084eb09d457583db099e32621edcc4f0c3e22c21a6c3db188509d613a8c52820310741f381af00320c8c080908508e109d61a6841d04ea091420f86410f720734811858107c2120c5be807b0d9e3d44a8f904a890716242418b7e8b1359f449d920f0c3e3f9c5b6458187c22be457b8ad50b02187cb3e88730d9e24ec76e8c0115e6412c81a81790d7217742cb4275869a0f842c48aeb083e2f1413a80d7064e11c43be85a50f0231422d2cef1039e178404597fc84eb0fbc0e98a330e6e09d22c4c3e12526593439b858104eb314413a8c4e8b032bdc2e985808b075ce4625458195f22bdcb3798392e2909d636782748aff013c20e8b83015a2e821eece0907ba333a2bec05b1c0d09d62e9861f04e901e63168078869b0d34620457b82f6078a2b5ceab14450d361a68c4e8abb1f9c8a683c28a7f0fac3f3801e8a5b1ef46934483a18612c449d85a72b79116e5f68c03172247245f1436b888e14fc2ae845b06d50e2e40f852d18ce31bc4b58c0c862b016c241838b06291576a298c6c8a7f318c55b8c74844f2fb45c685d3044d14b646788d118390c5672983151a1d080e31092e517ce21cc101987a8a3f2da46518c068a1b1eac36787c72c2225944b791d523ea3ceca4f8c152dda304a284c5d323ea21d4a4f97612946323a26acdc507ae333a269d6af2c85120e2418e6a899f1eac258c5d30d9e4ba4bac43d987b60f64606448397da1a0c71042758aa209d223fc217189d111e60c8c9918d631cc8e48c5c86d311c436783688883184c30184fb05c613e21b4d24b06d21ebc709443f8a7622b208bc095011e045a0fbc1f717ad10c63f088330c6261042c890e714e210ae02584d4884f30846178c2b2b6e30a2212c3552e0510261818b2c87e31ca46a1883487d330cc6108f17185d0f861818aea87a713a447542818cca0cd200ac283050219b400a8334875b07fc3e690df24e636921accc3316d2301c7428c22868b333c44b8e08864b188409e8358856f49e465f4263929624ec48786210ba60d6415b87ab04c50ade2e987c30f06174c2dd42a5868a11c201ec03d082105b61928be4803f007c0b641e38bbe0adc0f1416d8026002c00d811681eb05b407a82a4873711c42e68087219224ec48792db0f821e04636437198462adc6184369989e1f146d9434586d2021c1a28c2286d334d46a391ab185d0d4e30d94b2869b5394310861f18a10d1668a8d25156e349a0cdc54503350c965bf8c030c4218aa18fc5d30f8625bc8fa86490c3a312218cc5dd01a50c4e5b88ab716fd0b266d08e06830b013c14485d5009e1884324893b121e0a240c284b728c2169c4e48cee85134a245c9413fa3b21dcc1dc89e881a751ec8a4947880cb076c02d8087015a177c09e8621048204fc3bc82b701ea01940bc858b20320ef47f682ad02da034c2948d3b0c9505b6b3f8fbc80cb09042ef82b701ea5b442b6858f085205b41568289276e245c16481c303f60194410864107d21712164c025013e06fc0fd416d856e0ef46a182e529f62f4c27a90c081eb18bc92a947729f60ab400680f507561a740b642b7929e582cae2858f001a53ec92a413fada2177c2b6813f055a0abc0f182a5308247fc0258289032e077c4108429004a110c32092410b8a4ffc23384650e8d0a962ef862f24aa0a242c9819d217a57441d542898512111c023816c851303d41d5869f02d9078e2ef894f3082164c92a819d0d5642f209fd4770bbe61048ff894f009620e4172813f05cd076e04381d50159046e08d89f883ab177c2b68821039f071432087b9206a28720d7c32f212502b602780ad0489060e19a939a819b51dc2ca40ad90420c240c181af00b60fac3f39629027a021c3108105019a4a5c3bc81ff015a073c32f946f1a55073e0ff80ad1f9a1ef468a40cd8c424a5c3f3962903fe188405680cd1276243c90781cf0cbe34520c1c05b027a20841f583092da207fc310964d0d5a0cbc0d781830f3a502caf095a928fe1d1c17780c702ba173ca3685ff0a1252dcb3741af82f228e443d82a48307016c043813d10420facb2686ad065a0c240828183035e5fc45db41af8e6e021c4a785950b2618bc2d985c70bba4974b3786bf2a8224e48e281af1c7e242c5ce41af97a234c418f4183ada207fc31080ad019a24ec487920f039e06bc2ee916d0305073e4a785930bba) (ReplayFast.packedGroup 6 0x1ab40d7807b24b611644b791f52cfa54242a28c8c80f7502c0e98a332bc21d1c3cf877930261ee435681af24b651fc17787c101d6101c045407998a2001c184841d07de09043c1967d1276243c03c967d1276243c3c1861f00ca56bc3e081790d8e03348474079800e10741208471034e2044032d64316d1008e41080650046283c02d807b13c9008e0118679066a001c3ce84290022074c20e83eb0482104492a8595151a01e40568a8a80f301e409f406580ca06140dc8e132f6a337a0dcc00700b6317c6058c5518ae23141208b6e830b019403d844702da0c5422d416d8482001a08dd0830f06381a03dc05b06d50196003824100ca1de403d8db3015b30fc08d946f015901ee0038241027e01ec0038309083a502c8a88283039e0dc209fcc4f178e1a0c1648d0e815b107466a80ad1c29046e20e8bd9015a2e2203dc185000e090420e811a80f311c40d3807510220c4a032c0070482208403d80651c72317469a807904e9019641083eb027e05b40328079800e1074184824107d6074cb148079007a035c2cf87bc80f30fac0e99629083a001c18481051f0a1ef432f807902c6052c0aa803f129e5c0c17582710b2617fc15786610b5e16c4290948a80cb001c184841d1a6e019464e416d98be3154c338c20827f0a94367839a80f701ec20e80070612090409f83eb03a658a4627816d0822035c075804905ca4e6c1dc90bd0ee6178cae8416d883a001c120813f07d6074c0668079080a300c5fc9661173d04fe23881a7054a20440fb8b7c80f7001c20e830904820facb6881d300f605b40668411001a03ac02482e5273642f4ac186652ba22074317813e819b5fc44a782db019905b61f5841d000e0c2412081d32c5205b403d807901ae5fc40828403129e18642c985c70c9224ec90781b9030b51a40c241b9a8ba0dc48fc87bc82db10745b6811b851202b40b640d7882203ac88f407b883a11c40d3807510222db203cc007083a0c2412080ef05de253c27e81630ab21b6c3de82a50c5e52542088594800f0ebc06b8225000e0d1c596841d039a08f43218079083e1eac0dc8edd1a4a01ec367858907b6412c4b780a3094621d4990892102f2046a03cc079068e16021d7c34700f2207c23f40d7800e035c1a3c00700f208f429f827b022a430c49d890f03761eac13fc589183d06ee08a8d6483731024692411ba2a2244c1b140ff8bbe253ca4995c53081001e13f811b048a089421884b1165a01e440f8ecf048a0af466787ab0c76207c1b281ff14e629bc6ea880d2b624cac3eb8953277a259443c89551312263c2ce85a1037206ec07e80ff11aa085c19d922d08e2189c1a385f9000e20bc41b88af1186120c6f984b505520ebcbe79432890737ec26490eb10ce120c6f444b180f2207c08d824504fe3824218c079103e10c426784d50f5612c464d44d58f564b942588d18899f252c49b84d515f910c64a5893b1206243c49c887b010e177c3108b31086233ec2a8820523de5f140bc8d09276e159468244318c42021c4a5893910f62cc449d8903121e177c0ff8dd90aa247bcbe281791bee4edc2b28dec84ff046c03c881f189e314c575826384c6302208dc41f044a091403c881f083a0f9c08d84cf086216a413f87ab038a36cc69284090d9e4d8476e8edf209611c436d86310bbe4c843ec4431883e10c403c45a9899e01e41128245103e382403c881f0236107c218c0872426177c318841d07ce09fc0e2985d0fc2007c21888010f2615ec4ea82af1a8515eea498bd305dd10c69098631038a61743f0801f0862439c94896e50e3e2752267cc4f0af62bac3d584b1183d09fe0e2985d06464794ac48a79228209fa112c4cf044a371408a8c408b4b2bbc0278b4a844b089412245978ef21e5c4ff44cf899e165c2d295e71a49169611282450b2e133c08a95e7183d165e11282450a7e2cb2267c225048a2f1c13dc11516d90896267822504f5120e37187390a9e5d52112c4cf1b8a165c24184cf00f208949168216844b165c0ff8483047a133c1ee81bd044a11c4444890f0b9a5c4c6924597989e133e11e8079103e133c57e85511812330466985d31296021c310895d127224ec31885df1986243c9858779106a47fcc20981b1991133e03c881f047a54e426784b10f561ebc6e445898bb64a3a2c0c81f1c1115f63d585d3291e17a4975457b9aca01e229fc11515d513564068b20899f2c7c5968ba71661120e40f807888075c0cbf843e38c463fe49ae43e1a47e3d7a1d6c57d18a10da60438c50868b223415d42078c7a081c79043319f7e3ffc2bc9006864f4e6c8f997f0864b1be48a6802507820cc438842b78d062f1a13ac4710806491c70992cd17ad09a61b1817306b9098e1f18c4283eb07d42e08465095d07d687785270c263a3203cc0791a4e07d403c826883eb07d413180791a4a10740ed8c9a84c701e4693807904c60744122826983ea0454692426380f207d4134807904c6326a134c23d022a2e7a131c079027b349468b813d156e34520fac079183d073e3de8fcd0cbd03d68e1902281af08f45e34079883a09d403c8115108501e620f826304ea09a406b8ecf042e3754703841d00f2382206bc26904c603d4122841d178a073c06b832708e21df42048e070f02417a0e7cbc50556073c0fa85e10db638fa134c0f5048a)))) (q (q (ReplayFast.packedGroup 6 0x22400c8087019201e4082cb9519561884c3d8873036101e60808007004601e411f881f02da022400c80c91796252c003841d1276483c043823f103e0414af7817930f65462082c1b30792174c0c383df1bd9040608081050f5605b4003823f003204fc6078b67270e262c48785890a3d04fe080810502da001c011823f0ba600643878b732b6220344c689371232527c5bb96ed0a3e2de436785390e7a50742f394410ef255ec2b4847082030414003823f0032035e1a6951d181d01e620e80230032035c0b6813d00f2021c08081810c42013ca5391d71276089c4ed92b719c90406027819b0156013c4a5893b121e18842e9951904025c4c10140d78ba60064044802301ae18c40b6813d030a013c31084b91296040409f893a830b022409e816d0032318462b8c5516de2c5c6104101a5ca42ba06bc08701ad00660808087083a06141f380190046022440f8101010e06144a5893b121e0f9c310816d035e22c468a41af8c621f845ed8d3910e6508c7188779063106160c28101010e008c3cb88350c6210749a38179013a05b451b8b87242e24ec9078a51198106160448101030a02742e981cb197d0616011881f02da04040438631011210744a5893b027e1e5c41a934702f206120cdc6210c7233c20c2c94b1276483c5e58a511b9104fe5ed8e172d224ccc2ee8e3082031074080807907ce006406b41018ba6008c40f800708e2186c03c90c9127243e406b81070201035e0448c3e80f3041404e816d00f1027611f8006811304fc0b6808901ae013c04e89451985035e06b813f02da02249728e9a827f0224043802302da035c02787ab0ba6252c49d890f030a04fc41f87c6830b02244a5893b121e174c06b816d010e0614a3484ba830b008c09fc33b0bba5c1406940d781ae05b40118089103e04fc4a28bca827f013c5f8946919f5035e0118089010e001c0b6881f009e1074184841901ae18c44a5893910f604fc201817914722e54c3d8caa827f252c49d890f0ef2046a06bc7e10c420cec0778729106a035c17787792b8a245c2e386491276243c08dc62113ee590c5d140aba56e2f2a044c0890ba602ac3d58007047e05b408d813f233e31c46518c10827f2d9c5b996a52c21046e04485d30156001c011823f02da046c09f8c0f0a1a301a09fc34d0e1d046e2e98007061208fc5b38b73101a24dca4f8b7701de18cc39482eb22ba614a044c0ab0f5602248cf8c468113008c3f0808907ce001c18480ab0f5605b419d8b6d2e0211c42ee80d30ef2200406b93b7063d0226003823f015605b409f818502360f64044418582da02ac09f87ab004646bc0c2847128ba4e7c1c58c0f22161c3a09fc0ab0f5605b409f8185233e30447428c648237066c387890d023630420cdd6a502362dd2069c6310fc210640694185ade22d9a09fc0230fc2174c05587ab101205b419d8007061210741ac86cf0f8e25944b791d523ea04fc23886310bba3674a59864d079217a429480d3272e200439b874f209904fe05587ab02da20241a98358815705b40118007083a02ac40f823f17023074b8084710c625a4464285dd0a1225bc60f970108e20cec3e794230b120f243bc87a728f251ec0e4838c8157001c11f8023103e02aa09ec81f004502ae0b68023000e2e0463780ab2e025174a2d8471273e18c42ee8c8f2666566a08dc54b0af904166b28022815731bc60e8c85037a516c2e980ab2456179430e8965191e490cb768c92819b0f6463783d71839029631798408047001c11f80228113442c607407996da30247428c4080472084011808900f2029470380cd0046022403c8fcf014a0fbc20e8dd5313211c40828ac70db6349408bc6cf20f904166928df30d9e1c4c83e907f0db63bd4844973507110336011808900f2001c1208bc7014b3f3c02d4089814a02240bd87ce814b02240118079014a03346878ced036e42c42388ced0fce0fac65386cf231e01ccb148104819b08a47038dc50fce0facb1481b31e26001c8588471027a033408b81058f5e001c184841d0b121ef44b7810510ea3432066c0070612107436d8d612096406c8c78291027902963f480068113008c03c85d30c42252c49d890f019a022408d80a52f7d046e50394e514010296044805b07d61f9c789894b1276016c3f383eb00ea001c08d85dd014a33044a5893b241e243c49c862129ca433c5288ca515421de40cd411b921e20fc4708c9f140a339a052c5dd022e4562044c007048202244a5893b241e016c3f383eb0c4201d42e9800706121074b1492b1014a05e403981050a5903360118079000e09045c38089179101e66278c5102da01e40118b6d183e59f449e89571276243c1f7861f083a508c43986cf18021e040bc847121e6508c3bc86cf268e180451987371c66312203cc61f00f23102056c179020901e6a728c1e804708a44108023015a01e461f805b1b6502b6410802300f202b402d8e07000e090415b40ad80f2313c628807ba8a61e0c2698c2480f301e46d98c3f1b6a10740ed8cbe80f301e40e98007061210741f78a33015a502c35681af22a201ea056c41d023501e603c8007048202b406686212966169c25b8bc8819b15fca348ca8815b252c49d890f083a076c3c186832c862e0a03dd25b28fe40b48464079800e0c2420e83ef03a628ccc0980792816) (ReplayFast.packedGroup 6 0x194120807480cb107c011803d103e001c95a81e30192593403c823f07ce019444a9577243601ec37487bc80cb207c06480071af203dc0458bd905ee61ec36780ad209500f61f3882100f2001c01e8065072a09048e991e5258628bc09e92bf0f2a23bc1374065807a0f9c4108007297652b48738bb328ed00f6410803d072a0c8c1ad835d02f21de43cb896308e100f620e8101007a021c23881a70c3601940558c2080cb432449d890f2fe21de44b1818900c900f6080882107ce001c0698d69083e00f43bc8c3525ce24ec4878102807b001c68987e10079034e41086310ada04043f08079047e0f9c003841f023650e406986db035e061c0c58dc3183d06be36d8d151a623b4432f836f056a464c7b0418b8316046a069c41f0c621f8400385dd01a620047bf955d02ba603c7a0418b8c621b6c0c588011efe05748cd9090807b034cbf885dd007a1b6ca68836f1eb5062e36d8621273651ecbf89313065a171c0d18649008624e4a69887b147220fa0c3c7e102aa00f47bf88012fe1046e31883bd237a3f94196880122ce5f8a080c24100f103de62f8ec91861022e08d825f05ee3faa03ac07508e2069c3cf910e80f301e41f2808b048903260c38c308117008c03c881f000e35e41cc8007256a207c0f1830d01ed01e600380790fd6022c12283e7072a0c8c6b38a2f23c24b0c8f291d3245a071423891990b92186c864893921f20c74842408b80f2001c3f58245000e01e4011818b06d101e603c8101000e091493a80fd01162ba45b585371a25022e0808079048a49d407e80c9035e001c3f083e728fa0f0c186808b295a41c40c0c41d1e4503265768c210a6e2dba045c007035e1f841f3807928fa0f0c12292750c5203f41e0832f2da2040420e81cd000e140c1c887bb011603244ef8b6905fa0fa44978471018e06047bf40c985ea097c7f4408b9d922b9a03cc3e7035e5b443f08101000e0e640e2985d00f2022c2de94bb2aee09ac136921b2dd611c420f90fd002219840678e3f084d01e608080788117001c18683e707320714c2e81af0202061461f84710362432449c90f90c36001cace878702f25fc44008f7f00d200ec87e80c901160bd421f904a83632bec78b8aec835f04040cdc02318a1061e0278d37023732a4a348ba08203013c08082448207174ca19811a8203021c0808187083e0e6400383e7038a18c42de87e10bbe15b46898ed110fa3a3c3ec8265050a144489b8887002601bc1c381fb1fda0ef41e08f45232e040c873858b0dce4f242af8d9129a20dbc7b440898bbe02220c3c101010e001c1f38399038a617418681858c62001c2de83993026177c0e2856d020a07ec0ce8069100261042148181159e1eec27a83912a1640d20c0c6311daa436c1d441058c6216f42ef81e922f2164440080688203001c0118d790a6607fc31083f3165d008e3f7802300ea001c61a802308e21e048648939238a5a1207bc3e70f3e59340e98007038a469450e832d0dd21afc1e1821101ee52b42658a8481ef3f948de9155043e2304a6a97f121fa34c2075c13d0c4a578a03dc3bd28ee0cb403d40d181a22c9a034cf7f231a3f92011c023022a01e4003802300d21fac1ca81150fde546c20f938d047e03ac39880f708ae2a12075c62f2e6a18940804069804604540038c3500460fb43f780692a36074c519841d039a0fb4003925d083e4e34a8290dd066e1994295826d027d01a601183e52a35008e3f78007004603ac034810481d7008c3f7806900b603acb3e416d885a12aa09fca0b1fc904f644a89c082031b6c04594d32aa65352011c007020230d420e8022815722c4630407ba4b604f2011c101004601ec8db8c5680470f9c080861f000e02ac2e385dd0a0659bc49c91c52a36593439b86e90046107c09f8007150a41cc7f2413f8e061a02055c0ab2a36107cb2680070fde0f9cc09816c827b52544d64107a66a3a62080c41d000e060408085dd0db6534483e41018fde016c1f39813000e02ac0c08107150e1ed409f951b03a6107c09e81010e2641fa09ed64d07ce604c2b680070c5e15ac13286e9077a0f0c19683852cee494c09e4181883a02ac3f7805b07ce187c003951b03a6593420f81810b8e140cb3786e9127251dc1e1887b03fa087410d80c702f246f454295d304d9060602d964d083e0f9cc09800702db1ed409f8d411fc904fe398862f150e14acb5a947f2d8a51eca3c867d0df2083c37a83c6827b1ee43208cea820f02ac122410580b630d2080ccb51b0236845d640eb92724714ba18c42819330ccb9f8c2881571fbc0ea4089833a593a03cc0071869008e61b8c2118b60bdc1a540198a3e3092003c019027a05b401180071c1201e411f8cce80f35acc5e340238112008c0038309083a207c3f08079273a0f9c191801f1e2647940838a79055e2754075826705de0276400835c80f305b404480ab0046107404e881f00f200643188797106a4d1c0bc80c9178e333c2ed8d988157006403c809d02da11c40558023013a207c00c80c987ba3712055cccf24fe2f1a044c0190046207c10b8079989e00660808079003218844588007047e326a00cc10100f218844588101003201e49728d1880f3001c01180890032207c11f8101010e05b4064810500f20404011881f02da02aa03cc101000e008c11f881f02da)) (q (ReplayFast.packedGroup 6 0x1f479c407b83d620042c84079a45a18c407f8399007a00440e285df0fc226d407b807b2ee60b9c1f88079020a1c9438f87d90c125654384867d04ae035c49980991ed901ee4da87e1007a18c412c822900f64354baf40f7936a1f841cc803d0c6203dc12c82d7055e201c3c9867d313e209a07bc7e1038a177c03c8609020a565407b89b5007a4354318922d01fe040c176410586fa0de41de4103873204060ad831081ef0e64b6883f5104d035e50c805513b901ee12c899080f30f0c1b98f26807b01ec01e8241000e0c3201ec56d0bbe071403c803c80fb1d4c3a7900b204e0a347b5403d80fa00f4188807a81a73e54064c04f187d01f603d841500320e64916863101fe00f42ef856d038a1eec008839123321ae4ad58ea31a4901967d68fab076e3eea01ec241245a18c407f86710cde01ec2ef856d002200f42c8940302b6200403e846702ce0324564802524260c2c8ae82ec807b065c916863101fe1eec3308011038a177c2b680d701d6019407795290b8a034c35e858b1cbe00f2032c0110cc203ac916863101fe1eec338866f038a177c2b6844d30821feca9480650b8a0bb4233958c81d718c44008729089a610206bc30b00f5034e9c088068193039c2608ac8815b43c468d407b8f7619b43358011038a177c916856d00f616f405680c907220e3c06993211b121714132846701ae0ec473440d78ce219bc2ef86310ada46f47f28a713082163c3ff81972441034e3dd81c50ada177c064838f0722190406988270047008c6bb40d3aa16557441283b1231103263dd91990a222ec468940ad838a177c2b68399015a46641bd83750c0e18241e08ea91e0102b61cc9529073201ec2de87bb002207142ef86310ada4c846c485c508a6119c05687790192034c7bf92f91a2624cc03981ef0b1e10bc61c967b220a1202069c01100f615b42ef81c5264236243dd85c508ce02b43fd80c9002201ec1cc856d0bbe07146c487bb0b8a119c2de84630ce219bc3358631217e3d2c0129213032e0ae42c78fe509d64be46898c3b120214e461e40c9802201ec2b685df038a4c846c487bb0b8a119c40080ad8b7a1984318856d0b2261040cb81ef243224cc68980ad09ea3d1445040ad8ce219bc7bf8fdb00d101ee0039529002215b42ef81c50f761714233807b0ce219bc33580ad05de0b9c05b8025242653a2056d22d0c6203fa055c04f1f29022e045906320d21d3c835408b81161d643a9906e8117075c83240899fbe1d5c3ae90b6810f1d543af90b480f71ca40038011038a177c318856d00f60b74400984100f24f0a03dc8010e52001c0e285df0c6215b42c89841085601e6a94932080cb177c2b681c508c6030c3dd86710cde4c842e286172806119c0609262802300440e2856d0bbe01943dd85c50d7a18c40448bd3292606741cc859100f2002c400803d8cd60bb415d964d104d004603d856d0bbe0714005800f0022462c3188bd32926067460b85910f1a01e401e8065001219f497d90d50c2e15ec17686fb010e148c0a794c6810f18c42ef81c501120e64b7280090ada11a403ecabd104d01ee03c819d0b221e3431896e52316004400785df00fa435403d857a80fb15b42ef81c50c625b948c584630ab501ee0b38562807b00f433e90d50dfe0bb203cc19d182e18c4b72856d038a177c04480652c3216441cc949317a645e403ac8010ada61f481a830b0b31019631881c501120e64a94403d8cd6118c2634019883a0062011c065000e00f440f8023186a32b43838d7a80cb001c08a8c35047a08fc03283ed039a045401180750472184c6218b6d15d61f5c2ea90c30aa224dc49d91d512063cec9cb8c4b0e6e4eecad3972d24e2311a03ac23f022a2bac07e803d047a019408a82fd2f6215445b68c49218624fc4978633126e24f403e850f12ae031c2c18c4680cb06ec01e4019807a207c0328019022a314a032c019047a045413d823f00ca430c57540658f5624ec487827e803300f440f802300ca01d412080790ba600643d586cf1886035caa393871b3a187430d898f0b121efc5bb847123ea1de42e8856880f301946b2803c80eb019401e881f004601d462982630ba62bec572912d15cd01d603280231885019620c803d00ea021c3188621103e008c00380651a264b9c045807b1272251487c8caf0b2e03ac1b1817930f5019601e807900ea021c3188023000e107c05580d30f2e03ac13480ad019201947bf40d38c6256b4056911700ca3dfc0ae80e7301e0ae436d86fb21210196318856d0ffa462403240ad8c6215b48de8fe5104a039c40087fd09ca2214bf140ab8c62252c49c893d10f6255c05595ad015a361c064830f1fc9032688b80b72312084cbcc955d1b0502b67bf91bd10023b6caf940ab8c6215b407595ef1d8e05e405580c71efe06b48de40ab8c42543410c820519ea5d8c650408b8dfa2e1203dc8b11b1d01e612280758482106401e80870c62071404485df245a001c40f802300f601e403a8cae80f714ec3ec87bb0d72576203cc03d083e021c31881c50112177c916800711ca15b401180751a260994a818dc303d256ac2c7848b1d7e457cb0e4075883e177c91680070c6223942b68185020a01a433987dd0f1a370c2c6988114e22284032d50b301100f6011805b0335008e20e803d000e4ad440f80790046) (q (ReplayFast.packedGroup 6 0x8c23881dd04fd009620f8007004609ecaa586630cc219940678d9b083a4114012907e819f09543f090e7019e538420c947684f74bdc1448007112a008c20f8419054a1f84935956d04f50a96003841f2ad6029a144c007295a41cc144864f083e029a144c00704d60034005826d0cca198ca5692f70fc20a2419a83e71fc10a263f080072ad109fe76695791e6e0b047e18579207109ee133847084eb2c440278ae684cf55e479b82cf1fa6426c2bc90ac84cb428480082cd20ad098e37d81b6845308a419241f5845207d212fc2292855033e11480ce847308a474342278452232a112c2291d25086e1148e8c842f08a43d842058452591a0e3c229038d080e114924c840308a492441fd845224920fbc22909b5078e11495fe83b708a4ac641d7845243da0eac2292755074e114914c839f08a4a0d41cb84524bea0e4c2292481071611484ae837708a486d41b9845243520dbc2290cf906ce114855c8363055c70241afa00638b482c413f800e04fc01141ad8b8216cc98c419d8e6a01e20cdc0070e5d065e67f805518250626b8e8e730a6a39fa0bbceb302ee06220c5c62f28fe16520bbc34102ed062675a8f74830f174ca4f4185800e554a0bbcf912085045608a815f80aa278208ac11514b504f612c82552be246f4011411b85ce3f940114115800e008c08d825904b605dc33b82550cd204540c2813d02be3fd4163872d2129045612c8255000e008c8de8fe50cd219dc08d873309ea291433d947f022905de08d8a45000e008c33d825904aa096c20b8fe5082651fc9cd411b8236291420b80070046096412a8fe504aa096c20981768237046c0c2c25904b60ef452a411b948a001c011825904aa096c08d813d02be3fd41639095083605de400939a82bf04f41d3841b20f104f612c841b2061046e003802304b209547f295fd04b2001c0118255237a3f9427a8a45100204567c0970d014a3b2a082c6612911040e114825912a103de18d8c3e81d745ecb008775100d035e20f8fe4814f2a141758022810f0b7499e407985da4f84011cc3500f230d401180552f3635ba011cc3500aa008c6b74079809e35da03ac7af24510196178808701110096161903080031ee40e2881f00025b7c1fa83f901ae00944f689eb23522762012c05514b50006318856d0bbe2af43dc8641038a009403a83f507f2206403280012f8216442c788010912121c848400180ca01d440c87b9038a0094adc989f007a207cac780bb0182040c8fe80eb00ea0fe440f82490ada177c55e80250c62627c01e8065018201d440c80bb2b1e040cc2084870f720714adc95730c8212242c880a708d6207c0b481eb21ae048c916863107060002032c07510320fe41fa87b9038a0094adc929108d6177cc4f803d0fb6207c008922d0c6215b455e86411b06457403c9165014e563c26080bf098a040c33e98410eee1224ab9848706e60e0c124812302d203dc000cf5f03a203fc18582bd07c200040328845134640ca07bc0f7020214bc7fe8c90820339e402a8c8a81ef14e42e5854500aa321a075cf9500f714e42a28dee80f300f431881c50bbe065c0bb858f06e655cc0fd40758f7219040129655038a56e4c4f803d0fb60044318856d14661bdc3dc8025038a56e43ed8a33007a48b431886410e8e203c07540258bbe627c01e87db103e004491686310ada2af432081c50daa01e423296e101ee009440c85130a32185c075807502ea01ea03ac6410ada1f6c3188617245a065cbe0958f01824464b0098410cca01d490c40eb903e48b43dc8641038a177c2b68a6c80eb18c427f844301d616f403a8055020204142a58c7119fa30e41e682c4820b015460c8c3d2c420b12080d4cf213e1b3461c40759ade533c8f58de2804b01e40e2989f0ada177c55e8011103e00f423280f702021f6c318864100ea065c01285252b1e130c30b80c102066104c278631313e00f403c81c50ada177c55e8011103e119407b810100ea065c012958f0c821f6c26186170182201c081c7930f1a2004bef867c80eb01e40e2989f0ada177c55e8011103e00f423280f7020218c436a922d0c8216442c79403100203fcba6855509d6027c18882ef00e90406008856d0bbe2af423296e10fb600f4318989f0a3a145428d8a1729ea02ecbc785911672500c3c688012dda19f4159870081ef40541fc9133095d01e601e922d0ada177c55e87b90c82071450a8469227601ac03c927507f2408c44181eb00f744642c840798f72177c320856d157a00f42349135038a44ec31886d5103e48b403d964d01ee1d1c88180790dde03fc1858f7c80f715b42ef8abd007a11a400986410f722854c4f87db0c62084c6c1915d269601ec26391f10ada177c55e803d08d2004c32087db0f7228541098d8322ba18c49a5807b098e1e34c2084e3100d01ee32087db1b061ee42ef856d157a00f42349135038a44ec50a86310daa627c40f8011245a19cc25f86f3066e2ffc1c7978b00f63d2c03a40f78f72071432085df0ada0fd481a839080fb18c4b12407b80f648b431880ff073200f40f585910f1a4354173810105d901ee916863101fe0e6401e81c50bbe01ec17382ed00fa61f403c8399038a5b7c1ff82f101ee2abc02789ec81ef01544f583cf13f901f612b86310f725b7c3ec9123081e055c0af80d707c2) (ReplayFast.packedGroup 6 0xd061a0911487ff059418843f3863216d42d597a7094a0594003831087e316d42d583f113e20b7c18c84aa87e30fc403e800687e31c2c2da85ab07e212ac34d856d0ae21e8430685fd100e20a21f8c5b50b565e9c25281591dc21c2cb0f8f090c1a17f440383f30ada0fc21f9c75b1e590fc67b78e2687cf0fcc1f385590c1617f4267850105d21a841ff8ed90dea0fc226dd0710599133e1f384f107e615641749555059911a676c83ff9d5a0b0477043f38c1617f41f98501056e001c41443419d6e3c541a08ef287e70f9c2ac800704920b7c0038ee107d33dbc4e28469009e0c0c61343e78c1616d42fe85ab09f213ec25384a5065a0b8a1eec56d2ea10e3e81e82c120b105de0bb8eb3071e0b04828438f82ee3e5a111c5450aa22bd20cdc007306e00940cd8223083e0f520cdc6f50446066c3508269883e001c20e81b5836a3e4a0b9c4c504d205cc1a5d39b01610ce681d901120ad0afe13f84708447001cc1b841d057e1a8438583df071e207c40083e503965f741a5919d008a03e405a80b907d209041f38399047e106429197910446006419c835f07fe133c6c14223800e088c1f98f1f1e3a0cc215fd565000e60dc8ce824107ce107c4128289100a1ff440083dd057d13561f583bc89a70d0c058444186a61102267d5131e01132e0cf988e87e70f24bc88ece86630cc437983f32fba1ff48b542bfafc60f5448e82be898b0d8c26244c7800e107c20e8d928663201427b9836857f0f54003847108a255e482082bf06611316bf880b089870d7405844bb8e2e37ca25ac02514410ed67ee809a81cb16e42da857301c901c62d785b300e10acebae912681e7467407984f7016a42fc3fe83f285030da41da826b86d20dc407d82b2843b104cb1541dda22a316207bc6f509690036135826d001a0a02065c4f1233903260ee800b145502c607b8db30162032465f40b1816212ec6db40b1800e291c5218019187e36940ff8621129606f449b893912765ecc88888c910f64714487920f2652207c6da94a1125a4a7c10e8b1d019600bc12080b1176d12ee5d380191b49075633181d4864f0cec19344b9804a399225bd7ab07a90b96a74811a84c7096413142d185a20b9225ace51000d0f568de82c8879b0f5408a436b84b61dc40db427384e60daa11cc2d704710efe2b983cc85cf3dfc17342cd9db23b841618f0e826b06941b041339d863c3c1668ee0825343a41df8524824b04947af813502523cd2092c125026512c61d18323074112be7b18f53059a3cfa251c2b709f912260e983c4826b04d46b18f5e89070da430b447f9dd23bac30b41359ac604d2131c6b304c511b6191839706b511a65af804f15e111961c8816888c701548a540a188d60282152c1e9049504be32182a4825b37c459585470a623a5a094c12f02523cc2092c12d024904ce7b98137026511669ec90ba802b0dd400a436f86de116414d8fe888b713b426f43938f720e4a0f5c1eb048d116614e836e87fb15142a48b5e8313062402a83fc88af001c05641259ac63dcc0928f8c88a71a84163441b8d42106a223c23f104d0ff61fe8c910a6a320a1fec54b0a723202045c76929b61932044d22726a60ff2032c08b00ca1d6c04441d58cd612fc0ea4443808a00fc0b44441871613e2218d0531f320b0481b442d86aa0d249a6442b885e0af68df916084f70af413d4429857a28920cec2bd0339109e15e8efc88370af48a7407d857a41ca011c07d0045041e15e810680d30af403442298452008a20bc4410045097e12f8022882b37e401143ab8756008a1e9c3d30045007e00f8022800f001c0114413857a5ad2208c2bd118108e611c8022881f0af48694409857a3d12203c2bd0a55101615e85bc88070af49d043ff857a481a1f9c2bd22a5077615e81dc87e30af46cb43ef9f06008a1f6cd4300450fa615e936e87cf0af46c343e5857a3b4a1f0c2bd1e550f7e15e8ace87bb0af466d43db857a52e21ecc2bd09950ad615e82b4879f0af44d743cd857a2ea21e3c2bd17a90f0615e9808876f0af42f743af857a4fda1d4c2bd2be50e6e15e89a487330af4c3f4391857a11b21c7c2bd27890e3615e8ec087170af499a4389a7ce008a1c3c2bd24350e0e15e97f68407080c011437d857a5e621b8c2bd2e510daebde802286d30af4a1c4359857a4dca1a9c2bd2b910d3615e960486970af4a2a41e383c6008a0edc1db00450d1e15e958a865b0af478d4325857a553a18fc2bd271d0c7615e873486370af4a004319857a55da18ac2bd286d0c4e15e90c6861f0af4952430d857a4822185c2bd23210c2615e919a85ef0af444a42f59262008a177c2bd222d0bb615e9100837306e401142eb8e3e008a171c2e300450b86170802285b30b6401142df85be008a078c0f100450b6e16d802285a70b4c01142d585aa008a157c2af00450ac6158802281d303a4011426d857a09b2137c2bd04dd09ae15e826a85d30af418642b3857a0aca07cc2bd01f10ae615e82b885cf0bbc01142e585d2008a16ec72700450b5e392802285930b9401142c7857a1cb2156c2ad00450b164198022856f1ca401142a5839a4c82077c0ef00450a2676c8ee1057e3b0a13dc9c1020d00960038023083a0094352954b1002107c79140cf88d61b6a012c41f000e225401286a104de012475c800b13de))))) (q (q (q (ReplayFast.packedGroup 6 0x426c8568fd30af200b40b5907506920032110c15b010b02141dd905b010a42ac180901f04420a647b1422184523edc02c905b010a42ac03982912a62228c3ab884b10ba08848504301a0b61ae414291852a825f5400986631ec6401408d8e51052e115a14cc7572c0e4282110c15d1ec608a47db812304410216042901f05325f5414c8085203e416c1148fb702464294297952d1ec6014c14e83011f4205a405393250aae1554892909b08f239b46ed82fb0ac50a6682d900502360b9c1848533214a0a641148fb7024605540ae8f632142014c28f4533810a407c08d82e7061203bc802905b04523edc0918cb31ec6014c14b815d2142357477d909b0d324612042c5330d6608a47db8059024602140ae8fa1014e02a437d8569108a215c5a945698a6602140ae82e71f42058c7b1802720b60a441148fb7152a11ac36c4563908e212c42888b9227e299a042c5330d66021448982e6810b428429982291f6e416c09181551ec60a442b180ef1aba021480282d90d3640fc8898845152a00a47e9960d20fd021614880590056021442288471136224c31a45638ac60c2408d45658d2e0daa2b1c3250a6742942998f6320b6058c70c4533a0b608a47db865511462174425829300b2048c18082219f4202a452c810903a20884299430182ba3862114c151214205147d082292136133427e852f029e416c6ee83011a3d096e850875720b508a60a78145014e02f417390a120b613fc02686a70eae096c85590a50d660c7c37d950f220644c408982288abf015463f455d853a0a5c85283252009151e0aa82e68a7f0a4414e8537a03e45fc8524533848e14be20e907e898f1d5c85044039bf614bc6f943a5874a001c02d91b718d90c4e20190ac856b0c4c26382b507a90f6e412828907b514c605b80b5104a0a248b544c790020c4cab284c71051041e3188d83151e17ec08388248a5b4e6c261452b883e5f6228ac5df17a608021b7c36f0a291446a6e85111e8e3cf2288c29b132513ee27196fe834713ec60f40a5834602940d5445980621162060c0c10a21149612384470495148e336866503960b1228fc02b1e3109ae82b8ccd20b9083e00d836904d60bb4107861681ef001c07b8266858f1bd4163451d95020f52115c22b0a062a0c64a898718f5131625f80e086530ca489344838e9a4172201d05f059e3e8a1e0c0b30636044489341a18342427c3ad90568777416c852875521550e3e1c78f9e86e3190c27b84f50ada5f8c8fb83db0b5e297a079c0450d4203ca134c26913de0612134c269004a0612134c185000e0bdc1b88185069e001c0cd82690776107c0038471144209fa1ddc62f136d0dc60cd8185000e09a41a9983f069a0e2c20f82bf01930324003426986261dc41a888012eea0e2c0c54185883e001c134818506b30f5417382b58dea20041ac425b8eb21d7c82d4185800e061420f819b023602dc1cc83c12c1e39420c2c2690ee2096c20f8007056a046caae8133016e06141dd83b906e239421e0c41f083a42321b8c4bf06e1061620f82b5030a046a1b8c6630c2e0754317879a856b0ad48c484c6856b001c15a83c1098d0ad613488010832001cbc88358836b001c20e84c72aca06d2134c40303360ad427b8268856b107c003848307aa0ad41dd8370856b100c241841f07aa1bd4003950b1eee0ad2241c4032aca131a1e0c6150c12183c30183b90781100e20e841f023614741dc83bb05ce02dc00381332aba131402184030616090466e862f0905147620f813e8a370aec3a593f28a333e9c7d2874d1f5114567ad95011e79144e6f1804f188914468ca82ba87270fe41c9421f82e2087a287c1c91039143601380828a1349d42f94393839a0e4a281c22b18d10b462d8827a801b0dd40064135817a02cc168403d81824422010c7930f1a00f40db400f84b6003c0108134867f3cfc7ab833f1ecd03ae87380ea89ff095412c811a89bf14f42a78e7081ab21c406a44d1ac3a0d6c05844cf807a1e821bec7e106f90ffe3fd87ec81ab2bc406a8c7683070e740b9818301610fce83d90810e9e41fa1f8c2f709f90f9e852895b21350d0637d86ef02350cf67798ec3067a3ada13cc15b150100de20f8167150100b62118037005a610c4784005800a0bdc0038aa904f23bdc2b6857129ad09e62b6800527aa183413c82c5000e48d213cc2f7000b0d0400283551ded036675686891dc100161a0883d01b200141f385b50b5627c416f84ab02ae467206ccee1000a390406c815d04aa15cc2da85ab094e1294196827881b315b459583f107ce036416682f90336378206cc56d000e03621f8c3e729c109e604781da81b30c0c1828d5a800b0d047338e410ada11c42d585b5000a133c2534005868200145588e66800b0d041f380d9000e15b47208df107e23ac4002827907fe3bb21f8c4d11d59036630685fd100e0364720856d1be2325c38c8f0e81b315b47208df101b23ab21a0c4df063215c42b683410d4a1e821a0c4df007e57ac1f883f3156a17f400384df007e0954306856d0ae6029c40384ff0122449c156834089ff001c2da85ab09be5e9c25281630495137e2d585b509562ad41f9856d15363b8472084de89f70c0462244df845630b463d43419e2a389c2b98571066e0d021f9c5b50b560fcc25584a7070e001c267c1670621) (ReplayFast.packedGroup 6 0xc9a016d7d9005100869168021073900ae330866d099d00a600382b700f203bc188811a804f02ac1e5400d8576072490240098a5e00c4013905b00123edc0958f630a5e003459f907e80130024855802d004e003428b94630ac213242358039200a046c17380291fee053418f84eb06ce00aa01cc02d004e416c00490ab0072053418f8f6305b2393a01cc02d001a00248559463004e029c2758149203e145c264803907ce050c7b14039805a003400490ab28c6138427785170ac214bc7878f110d66123424e8249045e08cc87690fe805f0114078831f023500b6850852f0aa23e52015c039213500a635f8149149a01e2004c52f015a009c0168fb70056003482d800920fe00bc7b1805302560a742ae89a1214a0b641f7869b2c1a40fc1a48fd304a202bc8c09075005201b2017c02b0012011482d802d1f6e095439b800d005e038c051901f0526429425090a102522ca2017c02b00120034838907f03f200340158009008a079c82d8f0f1e2240fc01790a50526221c80f402fa0fe07bc7e981f9001a00ac004804503ce5e2c856802d1f6e3c3c788869b064a3f548c090772c3222bc84d846b1d11002683f802b00123d8c01f802d1f6e416c7d08127001a0164003808121b2583419d83491fa641d48a2816b04a600bc09389a10152456c429886b105e063c02881d10135020601587370d360eea02cc9f31f42416c006838d07360bdc179831904ce2cac8dd852f01a900260168fb720b63e84093802b001a0a74148907f214a407c34d805904de09b417980091dae0e54591402d805a3d8c013853f20b501b677c88ae805b00ac006803f2bba07cc83f402ba00a00ac06d806d010a3d8c02f802d1e1e3c4456090a5051e020480f408585360a3429b406d81ba407c03682e70056003406f8a0d2c063d8c207808481bf00ac117806d01ba407c015813505ce046c06d90051e1e3c4406f808505da3fec1cc40df9436426c006852f1fe6031c29480fd1ec604e41e7949b10c2132449e80390ba23e5206ec06d20b600ac00682e714c614bc00683e8810b01b4173905b01b64014b6b916f010901b6036800701b6054c01540db804e096a036c41f00d9020e023831a80b3001c018402b804e416c2638fb7004e416c02c8f630256401414b802b00a600b406d81d10106211c44980dd0109036e06d80dda0fe009c82d800d083a0eba06dc00d000e092a042c687049a429492b909a8103127c83f4059804e416c263802d0076009c08d80b720b63edc802800d0102407c02c828b2a2a22744498085049a49bc84d4085804e00340344081805a009c39b8b63077501b60068a80806300347f9402d85ce009e0068aba802711ac3fc401189361b6a006c0271ec608a47db80110026429404281672142014c0069005024614bcbec851e8023004c852800d200a021414d8010802708840068079010a00b433086630d2e00c480f8283050a004c15d907f06f60dd492a90e724d900c604282291f6e08847d0800d200a00c4016867f0d32426c0368f63051a0c0423a84cd109a5e82036c08100da42aa040c2291f6e0214a8f901f00b20594850802d0d3206c484d867f04423e8400690050062048c0828505099a02a4085885b11ea43446f9406d805a1a6484d82211f4202140b290a1099a06c41148fb70e6e141c6f796230db500b6042801104523edc0429185203e003480282211f4202a4091828d113e42ac18080591511009e0b08084801b14bc0568085001a00460b08f62801b08a47db82211f4202a40428053004e0034852869b002240fc169911d19c20bdc1c3826f203e42ac84d800b0092093c35784231fa641fc2148349215a41d4347816b0ed64d1441b86df11862a7415c4011801a429434d82211f42009c1148fb700a602a4091907f2c1a3f4c0088575005a42b42bc909b129e4f541a484c920ea05ac17b825108ad00b61ab843e80230034852869b2faa407c83f960d1fa600b4003806d2f4a02041d1853b073a56a400887a081035f5480f869b2c1a3f4c036894f213608a47db80b104423e8401380530152048c856868f010205fc06d80dd10a6428447a97d1228610d42c9986e8103108c12882291f6e08847d080a9105620dc47888b3086a460423586d9215501b600382291f6e08847d0802702463c3419d834920ea05ac036865d14ba24d402a8193115d01b60b58251004e014c054882b105a20dc427886910b222cc06f8a670322042c08482a9054e12cc10a86eb074e081a016c00d214a1a6c83f960d1fa609441108fa1004e08a47db805301520bdc1c3842921360cec1a490ad084641d40b5882b10d223c40c8808113f500361108fa1004e08a47db80a9010a0a5483f901f223a40fc006829920ea00b44a780b12136108c342847900da10d447888ab30860c5c153406d929e426c211808504523edc88e903f01623c440038f0f22ee0a6483a825104423e8401380530152048c2ba806d1fa607c40d4960c80db05ac0c6920c805b02141148fb7223a40fc006829920ea09441108fa1004e014c054812306aa0d5c7e990ad02d600b484d806d0aea4f54264845781be214c427882f11561942036c08500da0c060b390a080db3c4423d875321566144a959561077a425403683811b9a57d46e9402d8af200b214cc3490029003617b84290736)) (q (ReplayFast.packedGroup 6 0x15407680750a9604ac06f9441127a255c6208b6d202a08ec39b8a290ecd037e06f8d00825703b406f854b0bae01548cf85d10b4624ec487890318024cbc2b7847c80eb03b42eb812b00e9037e076807501be027409a854b0c621f6c2e8919f127624f43d389d10f92255c40e85872e1d04d602a83f91882175c095d2db108248c206fc6cd01d901d60038f9500ea152c0764075825604d411d80db01da53cc49d890f01be015403a8c40826b001c06d812b01da175c02a81350d9a152ca798a29127624f4487895725b61d9cb4485a4826b03b406d800700aa28a4bbc893d12ae24ec48785d70d9a342c96d8737202a3102095d12101b504a609180e681f7001c8908dca81ef001c0d140f5800e3fca076d0e3000e376a073c0070495038e368854f2e5d037e0038667096203d2056c0070159037682b8f5308ea415206dc0070a2500fe01d803f05cd0366003882281af001caa240d5a2ba029a069c779085503360038dba8193001c63b804f020102be0038de4815706fc0ca81fa814b001c73785450a96157a04ec0071f290216003882680db001c036835905ee0204319880106d21402040c007105101b60538801105101a6003824680b3001c1244043a0b2120c7c74031800e3112012c00707f500668818078800f1064018806900b2009400c800724aa0ef47f6804305ee288428040518ea21d3482c4043800e107c034819b01b2006401880591fda0ef492a802500a220843f389c71e2601b4021831f03320192021c19b00d2001c014803104aa010c0b48443224e51b4047897a80db0064018806900b24954003819b083e03640128821138e3fb41de831d0086054400c87e70c82001c17b881d0b62170c2df97190a4e05b42ad4069806255540368069104101b6012803080d3006426a8269000e00641f58031008a09540d983e10fce0f0c021815d05ee3f2a018c41f0832010c0da82e702ba001c099811b006202dc00c8ec700860904003841d030a49547f6835b061613e488d820f123900c620c80190162010c1208007083a061492a8fed00624e6cb0e82e7034e162c96f830c808701b40c28007083a107c268852d056a0b9c021806880fb0bdc1cd842904cd01b6036800705ee009400c807d00b2020425a841f083a106441080d924aa199c4e382450996394433195db061d020600c8419077901f600c802504aa001c0229071081e10640d9882080db001c03e805080b71d240324059883e09a4003805106923c8a028c41f004a014402c8471000e0e2c3d196fb04fe03241334059800e0094058805108e20e2c02c834d06a6002c20e879f000e03dc0bb405180a201660c0800680a30094003838b03360d34203818a806b0b3c0044029801205047ce4019803200a4028805b006a381a028c0190052314401ac0070e2a14ba014c025083e04fc00cc0070052107c20e82690062009400c4031ac3a0ad49cd4029806200d400cc19b003200a427a84f71042001c22986f10836106440e82d1070500a600c800708a61bc435082c70826106c20c841f0336208440e83830b6218bc13d84e9219a0ce4135875f071d0066134841d083e27bc00c86a1000e0b1c203819b06be0e2c0c582be80331a8400382c713de114c378841b04aa012400c8821000e107c35082c708320ce40bc84530de2106c0cd881d0b7e1e940284019883e001c2348eaf0832066c22d8171003208fc11e822f034a07d4c024019883e001c20c8431003228cc0bd805b18860e941eb8c0880333b3c02d80190051014600383ad00a2375462787d312ea4c3a028c05b23c500d6134841d083e001c26182b509a100c60cd80070c66107c3fe8025001e46241d482ef1eee542c07d4029819a310a007c00f005a00a420e8269013900a6018800f80a21c8c016802900b220043fe8035010213c427a80ed01ce01b404291fd09520264047800f224d0216014802d00a21c8c40087fd01020164319808480db3b1c2b9806d0661021607380ed09e23b1c0ad814505123c94198806d010a08ec118818909e20dc40078e42810b084c0c482272e9a448cb68408180525f641ea403580525f6402887fd00b200b4763802907aa0a2401c853122d61b6c40080ed2c2a1ff403684f523fa020448e803506c2209c258957f07424054109406d9d8e05c403640819d8e07f40ca806d877e0d8202cc0290a3a01443fe8801005a00a43198a81104e3b1c14483db22d65f8c01a8249302208c41258397075e009c8294051823601e413c802880730f54278811a805b00e40168826807302c40188801083a09a49cd403181ae00a2016c81f0fb604540148633005a0f5408d853105121c7439181c9006200e40288801016203b427a864122d6045402c8213014a089c1a183b3291a0cd202cc3bf02e20d0a028c031049100e60188249022a00b41ea802902361f6c29880ed00621c7439181c9051219048b5803907ea59341de832f03ee06ec35e81e5074500e608d97c11b0a20042694031805a0f5408d8029051219043ed916b09e214c408a8633041200c41fc93b101a6200401c823b01da459c1e08e43068632ec284403981a60f541ed841106865fc41ba8d71045e351413a4031805200b4144811b0c821f6c1ea916b04121394319833300620f6c0698801068500c6016811b302208ec0698801073e) (q (ReplayFast.packedGroup 6 0x18cc318804305ce4f547cd8803062618642bb8579030a04c60279441280a25cc49c81970bea24247a640c989761c5c0648197031e37c40ff956e8237081c7c540438c66010c07a919d05f23e2c17480438086056c02182fb02ba415a06ed35d144e05e43bc80dc808718cc17d80430976041e4028f8f02ce3e9a021c0f90b9201540218633189103e631880df02f203e43188c4c81f301540c9804f2f762a0a06fc63101be03e40838055009e064a083c0f9047618c431980df1be2325463d8b7b00871864325893d12ae1c5c17d95930086022a07cc6310c66037c6f8861901f2325463d864b127a255c38b82fb2b261da4021c7370d8e201428c8167008503e63188a830c6637c430c805503fe064c2f5864a81bf200c06e81671f3903763188633100a0b9c9ea82668197088462840bd8bc203b205cc5490a7a321a05ac36f0159021e30d936480a301440044047846e1f5440e4045989601540a9402f92fa01540fe40078a56001c0178045008e13d434f845107ca03e404380b5017260dc1ef81cb020d01d625580ec808b01d4022407b80f6100a041c19900aa3242022c00701ea01146a2813f005e1a5417e8ee31dc2096c1984045805e032c003402f805e001c041804500ea0c6a017c0bd0262001c04180dd02360c9412380ed005e01d4004813309de154c1ec805901ce02d485f80df0bc22054be490ff00a104ce03a919d000d04c60178075000e13ac8ce411b810601d426d800681bb01d407a82fd1dc502f603a8206810701d407a82fd0236001c184905d0012020c3a681ae810701d4003840f010612bcaae8133005e03d435c80ad251a01fc1438ed701da0e046c540839ae202b2017c07501ea001c6a28083233a0c6c017972d076d02ce30281bb0881020e003807501ea351405980ed01060f64132408380ea020c07a80071a8a02cc09b83d9095d020e07a8d45000e020c06e4075828a001a036c1cb01790126004905704ca0b0ca70903a800f001c02480751f6601b404080bd8c66201a03ac00700121c5c1194049800e0bdc173400782d6001c1c780258d9e02b2003c1ad017a05440d680bd00ea02140b583d52faa124c24e8559306e201413d8eaf026211a437988010dde12340128cb9302208c40038430804b11a41ea813d00d24b8cac2822b004a09fc02481d280eb06b40b583d5043a1b1c29486a10e0602f403a81df0b8e200465e97dd09d201a404e840503da022c13f82fb1ae9077e05e816b035a087440283d500ea1a842348eaf197a5864bee84c909d201b413d806903be09fc2cd407580ea111a0d6c16b07aa0bdc05e824f02d609a407681f107aa3abc2348169035a09b448983d484db252435986b503b208a40fc881c84d30ce406e826908ea3ccc1608f4e84d33e6c1609038849f0d1c0f8c13f02d60bdc1ea402583e20094218416b817a11940b580bd04d213b4274855901da093c510826d08123c2c78284791d4d09b67528f0308f23c22127c2691eee09b406c86f509da542c127426d89da0902134d83729c6095e402824082d71bd405e80cf01da1194098c6950ab25f7205ec0f51caa05ac05e8257026226e41c88eaf01021ff412d845a817b03d44dc80a7017a05ac03680810c660df4403416b82d603d4afc823282d703d44dc816b01ea095c0988269306d04c677081311d5909a607a86a11372538c75797dd100a1bcc12dc22f00b1095e17e8f52844f0c1411342538fb6201a028c05120ba1d6c85342479ea6091c82c425186ae1092127c281078d0926128875d04a505160ad80ad02aa093c004815d034205140ad80ad02aa093c0ae97d51d420024056825104ae3d94124905c84af1d3c004425184b6415a0a2c15b015a0554127800902ba051408d8d711b864a3405b825104ae1d7412dc7512145095e0a2815b015a0554127811b1ae2370c94680b704a200240ae905704a71d3c82e4251aa0e1d2c99286db0cae3fb49c1424f93de35c477a8dc2849b3f4484c85792151092e83e90450526405a124c2912041091e23c9054848b3d9484e8479214d090e12182e902b63e7a121c2df1f3d09061ea950b1eee102211fc2e72bd20f52107c45d01d9069618a851b056253aa0d1c20f034a15440d14127824e0934349889308b222dc231423d84c205e40cf98231c0108ce3b68188804f046c0ab8078800f001c0134021800e0082114c0070a49041e0038106844f001c89c4221800e0db210ac00709bd060e003818283bb001c0ee4213800e0a92044c007011107ae00381ea832f001c0cb420f800e0ff2103c007075d04060038100823b001c08e41fd800e1d8a0fcc007064107de00383ca83eb001c32941f1800e29da02ec00700b9079e003987c83cb001c8bb41bf800e10020ddc0070bf506d600395288367001c1ce41b1800e296a0d4c0070485069e0038e76834b001c73c41a3800e2d6a0cdc00718f106660038e7e8327001c7404191800e31f20c7c00718ed062e00383a28313001c6ee4185800e378a0c0c007177905fe0038cc482f7001c1d04177800e379a0b6c933015905ae1c883d482cb095cafd81d72069054e0038dde829b15b4002886c8293026407641418f7a02b209fcb25027312a40764135800e0004413412b8cbe02b203ac00700ea20a206fc0071f5e092a03ac0db000e3e5407686cd000e) (ReplayFast.packedGroup 6 0x11ac224412588d6113a076c4ad01d9047625380ec8237154c0764117892603b2083c49501d9040621c80ec81ff10f407640f98ab203b2079c55701d903ae24b80ec812b025407640e7891e03b206fc48b01d9037624380ec817f10ec07640b7892203b2059c49901d9023e04780ec812302440764097812e03b2052c5dd01d9028e23080ec8133117c076407b82be06c2031c1e1031500960318055019a174c4a587af1276243c01287c680c70204031808500020472031c05502fd006654b801880831de43c080cb0077001431982b704a500a600281cb0051006e026801b27aa1a9ca6c8251129d00a60dc8806804f0684004401b9f8e253c9ea804d0d4e5364b818027167a010489285dd029a006c002803b100e0b8c02b81bb04aa5c6403380290d6100fe3ae874f209d009e7e382550d4e0134a6c80410036009c01f880703961b040a0403f84aa0014175803583920212013c01b009a4f5489286a729b2009cb81803f036a018c01a808480c700142ee825522d208e41a7947a80af0494024c16901e900d69ea9125090e455c002804d0d4e5364b8182550bba0104013801b006a01a41a78235015a08e40fa86bf0f79010600282e1009a1a9ca6c8fc7007f201c01dc7db0109009e9ea804d0d4e009a01bc6410f6e1712014c057017e008e0da8d8280370104011801b0d4e4f54013d4d9245a03fa00dc0230082006c9a88801000a02641d580991575006e011801b03e607a41b1401b8046006c55681e90b21006e08a80230082006c01380990122517c89380790ae600a440394d90cca54bc0c1817303de561a014d2f70c02181c3f08344804f008c22586311eda00a42c8401b8046006c22586311c99006e020801b0046009c0d581ef0c6200a6075852c804f0014020801b0046164489e866501625fc41a18337066a0dcc3f082028047008c0aa8029006e00fc011c0ad004600a4a73932300c6062c7b84023806e00a402080050076113422580230fc2010422686631d06028c15d8026807706ec01480410932122c01d85fd0c6253643348795009205ec05283612996075c0f385c4807700a4020803b227a01ec0bd8041005200dc24c848b007644f403d8795100e18340dd80a506c202cca649322816705842a340a586f20dda03dc7950093142c1ae403b893206ec01b802929ce15b4948926b0f2e1f843ee803b079a446ca6681cb025e0124990403b806e49ac53f92910ada12640dd8029000a00ec047802704b2076c01fc16105cd00ee020807b076a05ec3dd81ca806f00a4a738041000a0b5c556983b29b21254245803b006e00fa03dc017264500de0bd84f30bba06ec2b6800506fe02b403d808f014a1ac40598037120102ce0478a30814b023c518825902aa0b2203dc00522e6026c00b81e2807f2ab4c1d803b092a010400282d729b200a401f4049870a06a40b0812a807f00143cb83cd14fe13cc0dd856d0ffa00fc04781db0d6200f40b083d4807f029483d403bb076122c020800505ae53645568029100204542ee856d000a47fc01d95f703c63b6c11281ea80771774a3d834a806b05bcb814029800a00a416d82e305c24f5402086a729b2539c25b8251022e02b2014c029224a122c9ea80410d4e536447c94e71f8e09c440382510c2202b40b080f52bba14843678035210d00a69ea80410d4e536447c94e704e209448464005800e14ac002802905ce00fc13780050a5600a417386a5000a14ac03d8029805202dc0038049082100a6002852b059a001c0248029036a02143ed90bf0821001600380dd0a56095cab280070076012407a852b0052037c021800f09e213d427280b301e60cb42da80051526148407680e705f2085478340e78c1e18347728ee708e611fa06fc049233901f603e83d4817301340e984fa8093012429580df0052090405c40d1845a034206fc0b9000e0376350838c817314ac02480b9004a037a05cc52b009201f4173407b8172029a01bc037123e01ea068c22f04620712064c5b9225102e60148427100d011e29a80448087095412c800e806b14f42a480b900aa069a014c5ff0c6600a4023803500f600dc0a79382806b2014318863300864f5401480c901a2037407680df08e63e6c01a905481bf416401a8f9e81bb18cc0148007008e17fc0a5938300f503460038155008d0326021807d865a001a023c8050c6218cc02193d5005214a430080f5233a032407682e901ce029c2f0807d065a04947a484a700b2011c042407d81ea0324076919d0a524f5417480e70bc2129422e812d00fa3c8a064c54d0a860402021c805005218cc02180a581ea068c2a4805504460402021c0290c6617fc02182e70093055400340438a5201ec01b93fb2706247c0a3819c806f03b40528541020100a602180c700522014024803705cd012601480370c6218cc9ea8043100a00a4003880302c6031c0688c890426099a014c8050086031c2958028808718cc021919d100a001c0ab81590091010e06482e901920bc402186310c6618642ff80dd18f6063c0c894410e2e24e449e890912ae136426b8765096603b439b93fd0335037606482f1020e18c431984bb0e2e37c431986190b9204c40bc80de8193046c40286310c6600a40218619019203e463d818f03220374a2080ed1272155c48492d1033503e608d80f9100a)))) (q (q (ReplayFast.packedGroup 6 0x38a015c131000a03bc07d4001804a0774066800f004618cc19e961d01c205bc3fd8085031606cc0da8001005600f4a3591032c9a0aea070c0cd004614a4098802503ba58740568779025202140d99643000225b4a35895726221cdcb268abf05c9036e01281dd2f460cf2009c6330262047c009943e81ab25bc8fa80d38bae193404e4097817a177c0924077804a00c2007c0250c6604c40078077009e038404b80d30a52001413897a5129e2f3c07782df03ba02b401286d320b20bfc0c8972318f501de069800f0a5218cc09880050992587c4a783ed0a0212f408f8025015a1b44178877904ba033cb3d824320fa25b400181b3114e255c429836505460a7c3b3883100ee1abc13e40978ada025c2d685b10b665f6c066878d01a6003c25c80ad014b1b4c83e4097801e025c4a79880812f04c431980970149034e06680f50262001405280f101832afc05340a5ab8a003a011c0d5023603343b886330262001401185ab0b5a16c404280a5016e1e84886802d05ea03042808613068a041406940c1819a035401180a5221a00b42d685ab0ff603047fd4023819a1fec06a811b01ea001407e802d02d2138406d802301da3fecbb382ab03ce1dc41d880850f42041440e416981fa035407a813102572afc173411d8c26181430583b12eae4ffa07ec0d5019a18cc09880fd023a1404080910c823b03f408e80cd0d4a03543b88633022a137425f84c1036e0264042910d006e524c2c781d72031047631981310c16053428040fd819a1fec06a800509c2036c011910c81b703c407481150c1e18240ba94fb04be079c0cd40d5819a18cc09880d50c2605d488c83b9005a0384ae240d5819a03543f087df0fb605a206ac0d509ba008c06686a32895035606a80cd0a5218cc07e858f203204d406d40fd819a04c40da946b21ca443436685651e12618c7fd811f01f7059c17340ed8c86016206ac0cd0ee214a406a87a10bbe036e3bc86cd0f8225bc8fa802516da4d5404e40d5819a1fec2d885ad0b561dc400286610cc61a9401682f501aa05d41dc911881ab18ccc318085068a1d1c069c3b103e9033601d8084812f524c5e9807880ab025c02a40af83b203b2049c2d505be003a045c2490011021e0c980d880f71f9c06c40558122449a027c5ff277d01160e1818e804b01540c2802500aa06140438045019a432449d890f2d4d011602a80db008a035c0438055030a036c0bf81ab03120114027818100b207fc04580b102ee024c046839700f6058c0f4814b02c213f405780d304de105c870955b0565034e1cb836308da1de4bca80fa815f198434a86a12a8204aa043c05501b606ac0c480450aea013c0c080cb026202bc02c816302c205240498199010e0b9a057c055030a036c0bf81ff219224e443d862123f5022e864893910f618840c687890432032c0638182808b015406d805900aa036c0c290c91276243c49b85c90ace06ac0c48637009e06040bf80450b6602f44de80b1010a010415e842f015e0334045800701dd02be0de87af272a24a2045c397249e03ecb5680cb026218cc0cc850102ce0352022c055030a036c02781810356062402280d300aa06142e480af280e02c4864893b121e06ac0278181047a022a069c055030a036c02781810356062402290c91276243c00280ef030605e40c680b104c2022e06693e90159011607a8045000a04c4319819901de3f040698806808b03d402a817f008a432449e89570b92001c07781ad0272047427e89490d8e16fc10780990e062a5c045876105e200bc024881d01fa0f2421041ad80aa02bc0bbc42f26d501162a580bd0089021e3538124808b01142178086808b14a408e820f0a720112043c5c900aa021c15e8179031a02c413080cd2b0201040bb41ab80aa06142a280ad00aa0614310864b035601cc02a818501b605fc0278181004a24e443d8a3902f207fc87c84c90c4201542ba92bd0162539436780cd072e098405e862307c6033c3bc93d5049906ae02a80db00b201540c281ab004b00946ba41ab80aa061406d817f0c42192c49c887b147205e449d89030b920634058897700aa0614310804f030202f40a4826129ca0332027c09d03a2013c03441a987e20b9a0d3c53d0089068e04c80ec834304c4040419d89d2357a050cfdd0141038e18186d101c6047c9eb87668337075c0c74123897a048a0ccc00501de055a0cbcfdd0b8a027c06f4193800a03bc0a2418f814617120c1c963010e1de4217814682e70294080858e8247083c290409f8246027a097c1232051047e091812e8137048c04d40f98246047a02cc12300b103d607c80f481e703cc07a4095812a03d2047c08f01e905260a480f481df03bc07a416f8aaa03d20a8c15101e905760ae80f482cf059c07a414f829e03d20b0c16101e9058e0b180f48223044407a4113822603d2086c10d01e905560aa80f4811b023407a4093812603d2087c10f01e9052e0a580f4824f0b2c093400d84b200320b5c005010102261048088810f1724043406d826201b2015c02b281505a63b783fe82bf19dc0ea4025809e0092060c3b90181056e002852282b300141634157800a128a0a9c0050835051e0028388828b04c45644141800a06e209fc005058904de0028412826700141754131800a0ada04fc46b013d04be2358560825b) (q (ReplayFast.packedGroup 6 0xd602f80f8805b05740b382e70d3e08fa00dc01b129d0086010826b0ebe1d5c853401b8022006c0404011806a01343538255007a02b4034802d024a00440a5814f045e044408686b1224e10b403193532402555c01b87bc80231a9c026802d024a00d411480110b0a01fa01bc5b30b6206ec03540118d4e01340168125006a08a4056807b00221edc7eb80a480231a9c026802d024a01ec01a8069015a00f407780110376053405080370982082c06282d3004a01040e682350056411a020c14d206a010201bc04d029a00d40dd802d01421a9c092807b00d202b401e80ef04aa071c112803701a201bc02082e102ce3ec2020c06b0f7900de026803500d209540e3814d037600b405086a7024a18bc01e80ef00220d14020803700910106026814d037600b435381250c5e00f407782e102ce01ac4e19757212100b601a8229009a01cc1a4803d01ea040403480ef037605346c6817b008207341c987b9206a03ac05980572a0a00b2039c03d01ea040401a80690452013412a8d8d008201cc088810d224e018c03fc03b010101ce07a8101015a03bc026814d04aa0124a7b80b3011e037c0688073098203147ae80652a56092a039c255044a205c10d4041815a03bc12a82f105c20b4c0a780771f625d74367821b07920fe420588e7121e4b6cb2180410a0501ae0a690ca80c7582c1a8934c807b04a401ac04d006a00f40a4810100e61a9c04b81bb029a097403181c1032e1e9c056830330e21b3c15188a90f8d018e01a803d00b2052201ac0350c2200f408086a7009a025c12a803f06ae582c3b780ab03f6070c0e0825f00b203d47e081452b8100fe0668080806b1a9c026809704aa00d407782df09d6018c055808704bd00d601e80350d4e013404b814d00c600fc0e181fb2c16016a031d78b00b704fc040403f8376095405591270982185c05d820b00b203d402482e11f6100f6353804d024a48b404040358c660202008c05b00fe09540269589029a06ec01e8083224e1a9c04b803f002201ac157808b00c600d4022408b84aa013489386a7012e06ec0a680551fba04940e4922d01b1004605683032b120954026912709d60044043c1c30d4e013404b81bb029a018c05180ae80d702b403f8255009a56240a681bb007a020c89381c30d4e025c01f80a709d2021c02b806300d602ba043c30300230154008854f0da2418a041c21101d20ab427180a680ff04a401f4063815a0c0c03f8f5280b72afc01fc05b007a06ec02686a7029a095401f80f509ce13740b181250c2e08340e9806300d101eebc5960d2401018e02686a7012e070c4bc819f06ae07ea01fc0ef00c600fc024406381de00f40dd804d0d4e095417082d3007e3ec41e183c501060c8c031862f024a028c03d806907ee08a203dc04d0d4e053403d40639f620f14191832b04aa013404181bb0d4e053410b846700c601ee04b97b680c73ec41e28349078608a440c83f280b7018c0a8805b0c26019e0c9808080b700f40a8814f2b121a9c026809701de06ec0a6825509c6029c157810300b607248be406380c60834034405b83761a9c0a6811100ce044c0df82d300b648f436b406380c6044403440638376053401e84e301de0134031814f014d018e08181f91e2500fe0a581bb029a00f401f80ef02c6018c2718011009a1a9c12a807b010661e41568065224e2064789408389125d74194407b83760534271804d0d4e023c092926b0101018e0268255041a074c0468068807f058c03d81bb002209540a6804d007a00fc317806309c6058402d407b8c26021a031c16f24ce12f48e081d2807f00f40dd804d0d4e053412a812529ee03d404781d30172058402d986301b100f63f0807a806f13a40534031817a01a2016c065027206849ea401d803a03e2012c02501ed00ae01281f6800700940014027804a3022010c26b213e1d548514013a3b20212000c1310002004c0108026805318cc0ad803b14ca00a2010c013001e000431981310042051498d84bf009e00ac8728747212100ae0ab81010d9a153c84f40238d66022a009c00f000218cc0988005157e033c1f7802301d255541398697087e45440da942907ba05cc35b86b500c6004a011c0010262055c4a782e6804300140494013a09a00fc8459048801f02140128001033204c40c9804f0d461de421784bf0c660014077931b002601cc01082f1015a253c01886cf2c8600b4007896d21ca1b7408084810bae1154242854b010500867e682e68027045400081990262064c02786a3097e07242608633000a03bc98d8013014e0b9c024915d009a00842c28097221a07e47f64021a2ba1814305917d0242199c0e3811c8027009408a8001033204c40c9804f0d4612fc0e484c10c0a182c17880ad129e00c4016800f21ca04042c28445019e059428880210315003e05687792c8625c4476915d06d659647f64001815a003c00280cd0ef20004b21896d12ae18cc09895c5098a1a941698529022a02140e4801301aa03d2009c0ad06064c448228737036607d41fc8058800304c4015812b019a02b4000802b0ef2590c4b686dd10c2255c00981b50ff6003c0118633000a045407480f109c20b5406d8617043e05c46b985150b0e097c08a811f010a04d402a80a3006e06cc8a880b480270c0c294811b00fe004c2eb80c70276) (ReplayFast.packedGroup 5 0x171404c82048013001c00180590012206440a82310c7e0202004c003025201640b5800b1f5e068491b40078006016402e822f000e145c00487db0101002640e80810b6e618a003c05d000604a402c81c10c8605ac005811f00121f9c00f981101f2001c15794c48013000c007805d001a079c0d281a10011001e05e8003001e03e400380a30541003e00b801c801b000c02c822f00ba190c0b5800b001a06847d9881d0a1e02042db815e801b00ac409950f00123bfc22d40098182000a003c0bd000603e401a80a3008a01d42fe860b15321402001c00d01ea1b340098007001a002c0ae816702a2058c007816f01ea14a426482471ec23e7c7da909908ee11bc00180a900a6214c4278855106223d442488ab10ae22e400480a7207a1c0c8c0810b05521bb448d400990ae014c01980a905b601440049325086e407414886590a1a0c1c13b810902fa0f443724013800e0034005816702a2058c0ae800f02de03d40b68039264a004c1238dc31f3e3ed480180372131001e0068163000d004e12387550489003e00680cf01e90036006804b001e02b43688047213d003e067800d8092003401081a1005900360b081a1001a0064848400d810a008400c8049005e006c05f81a1006201dc024801b00f23ec405682f10326003c0278027098212fc9bd8779001a004c4824031815a49b48c28f58805f055c0404019804201240258959005e010409c801b029e006435f81a30b6600c403897e1038901060828cbb0d66098c54b804109f900be024802f01fe1acc3c5404b897a019a010c52b0092012c0108049009a04dc54b81530dde048c1ea810f1ca1013602481a880970014065871500121a540ac807c809303bc0aa8006805b00b427e4041803601e201fc6b50dad00de0548126805f025407f8138805b006c1734027800a064c098801b22ba01e200ac0610382026a005c00b0159004e6a480268017004c0058117020e006c0168013157e006c0058107022e3a741b7801301ba02dc18180151dd23af414d8e9e805b2afc499401586fe57ea009c00b022e041c00d816702da006c0ae816705ce002c07a802d01e60f5409e8151022e037408380b7015a3a741b7932510021ff401280150162004c1ba85ed2bf658a40178eee8027201440087fd018604cc00983610282367c0f586c10ada231c01b40159d3a0dbc19d801503ca0cfc82c829b1d7900de06485c5045a185a005c01b007e05740b382e7006e012c00583d30d3e04b41ea81512bca00b43188801010a16448ff80690b660fdc9c9403f825e14a4217803f0d9a1de49fa893b01a500f6097811f023256ea01bc69f0339))) (q (ReplayFast.packedGroup 3 0xec067878f001a002c0e780d7007a027a007c0010376000c003816b015a002427884ff001e138427780f101d2047c05e801300160334809853b2c1e00348a89543007e02143ed881d0402362402e80e4802702f406b81430122039c02a8015038a03442b9819510360222007c1290005002e00086cf00060c0c19d816b000e04a427884ff01e203a400584c91eaa418483480bd00ea1a2c0518433224e3fbc055842d00b1001e0b5800700160b747d9805b000e0204006c7950001002655f8002800f02140038009000604a402c816b0016047c04080bd0382190c0218131000218cc0a392370a023ebc30584bf102e) (q (ReplayFast.packedGroup 2 0x1a6c0364003a2a20006098863300860004002800700ca000c0148205097e0d0400884f8800704c400380650006089c0069245001500363a0808480171af435d8005000e04c40168003044e03a400084150086069c02c8ee7025202f4112400781020214007811b0002001c278800909fe05ac05680f10006) (ReplayFast.packedGroup 1 0x25013a00044a188ed081a01da000c187046602040048007026200040118001000a001c098802d01d218cc021800304e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35347 : (runProg 6 (evenMask 217) (s35347,get4 s35347 0) p35347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [29] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h84 h87 h94 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3195 128),(R (R Z7455 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R u45 Z625 45),(R Z4192 u84 84),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1623 u87 87),Z5045,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2316 109),(R (R (R Z5572 u23 23) u87 87) u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z161,Z3456,(R (R (R Z7738 u28 28) u30 30) u94 94),Z161⟩,⟨(R (R Z983 u84 84) u87 87),Z4424,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1861,(R Z5158 u78 78),Z1861,Z1861⟩,⟨(R u49 Z2523 49),(R Z5774 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z305,Z3653,Z305,Z305⟩,⟨(R u56 Z1219 56),Z4773,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1994,Z5271,Z1994,Z1994⟩,⟨Z2731,(R (R Z6572 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z466,Z3878,Z466,Z466⟩,⟨Z1395,(R Z4920 u78 78),Z1395,Z1395⟩,⟨Z2193,Z5435,Z2193,Z2193⟩,⟨(R u60 Z2958 60),Z6942,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R (R Z7536 u30 30) u94 94),(R u65 Z31 65)⟩,⟨Z724,(R Z4292 u84 84),Z724,Z724⟩,⟨Z1678,(R (R Z5075 u78 78) u84 84),Z1678,Z1678⟩,⟨(R u45 Z2333 45),(R Z5603 u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3503,(R (R Z7783 u30 30) u94 94),(R Z191 u84 84)⟩,⟨Z1012,(R Z4536 u112 112),Z1012,Z1012⟩,⟨Z1882,(R Z5197 u84 84),Z1882,Z1882⟩,⟨(R u113 Z2555 113),Z5984,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3708,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1279,(R (R Z4815 u23 23) u87 87),Z1279,Z1279⟩,⟨Z2044,(R (R (R Z5333 u23 23) u84 84) u87 87),Z2044,Z2044⟩,⟨Z2770,Z6624,Z2770,Z2770⟩⟩,⟨⟨Z505,(R (R Z3995 u23 23) u87 87),Z505,Z505⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z4950 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2218 43),(R Z5502 u112 112),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2996 u124 124),(R (R Z7005 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,(R (R Z7603 u30 30) u94 94),(R u65 Z65 65)⟩,⟨(R u80 Z820 80),Z4365,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1772,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5661,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3559,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1098,(R Z4632 u112 112),Z1098,Z1098⟩,⟨(R u109 Z1925 109),(R (R Z5223 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),(R Z6312 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3763,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1317,Z4836,Z1317,Z1317⟩,⟨(R u56 Z2061 56),(R Z5355 u84 84),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2830,Z6788,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z545 107),Z4064,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1515 u94 94),(R (R Z4971 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z5525 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7217 u28 28),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,Z7668,(R u65 Z116 65)⟩,⟨Z904,(R (R Z4385 u23 23) u87 87),Z904,Z904⟩,⟨(R u107 Z1819 107),(R Z5126 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2506 113),Z5715,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z271,Z3613,Z271,Z271⟩,⟨Z1134,Z4749,Z1134,Z1134⟩,⟨Z1973,Z5245,Z1973,Z1973⟩,⟨(R u49 Z2682 49),(R (R Z6458 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3848,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1358 u94 94),Z4866,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z5385 u84 84) u112 112),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6851 u30 30) u94 94),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z594,(R (R (R Z4134 u23 23) u78 78) u87 87),Z594,Z594⟩,⟨(R Z1594 u23 23),Z4994,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u107 Z2277 107),(R (R Z5545 u23 23) u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3141 109),Z7408,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,Z7474,(R u65 Z19 65)⟩,⟨(R u109 Z657 109),Z4210,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2321 109),(R (R (R Z5580 u23 23) u87 87) u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z166,Z3463,(R Z7755 u28 28),Z166⟩,⟨(R Z988 u87 87),Z4448,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1866,(R Z5166 u78 78),Z1866,Z1866⟩,⟨(R u49 Z2527 49),(R Z5791 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3668,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1241,(R Z4787 u84 84),Z1241,Z1241⟩,⟨Z2017,Z5291,Z2017,Z2017⟩,⟨(R u56 Z2738 56),(R (R Z6582 u30 30) u94 94),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,⟨Z1407,Z4924,Z1407,Z1407⟩,⟨Z2199,(R Z5449 u112 112),Z2199,Z2199⟩,⟨Z2965,(R Z6972 u28 28),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),Z7558,(R u1 Z37 1)⟩,⟨(R Z749 u16 16),(R (R Z4313 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5079 u78 78) u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2337 45),Z5615,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3515,(R (R Z7789 u30 30) u94 94),(R u1 Z195 1)⟩,⟨(R Z1065 u23 23),Z4560,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1886,(R Z5206 u84 84),Z1886,Z1886⟩,⟨Z2575,Z6000,Z2575,Z2575⟩⟩,⟨⟨Z357,Z3716,Z357,Z357⟩,⟨Z1286,(R (R Z4819 u23 23) u87 87),Z1286,Z1286⟩,⟨Z2049,(R (R (R Z5339 u23 23) u84 84) u87 87),Z2049,Z2049⟩,⟨Z2780,Z6662,Z2780,Z2780⟩⟩,⟨⟨Z509,Z4010,Z509,Z509⟩,⟨(R Z1489 u30 30),Z4955,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2225 43),(R (R Z5511 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7024,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3353,(R Z7646 u28 28),(R u65 Z69 65)⟩,⟨(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R Z4372 u23 23) u87 87),(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨Z1778,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1778,Z1778⟩,⟨(R (R Z2458 u16 16) u64 64),Z5671,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z249,Z3572,Z249,Z249⟩,⟨Z1105,(R Z4676 u112 112),Z1105,Z1105⟩,⟨Z1943,(R (R Z5227 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6330,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z383,Z3769,Z383,Z383⟩,⟨Z1335,Z4841,Z1335,Z1335⟩,⟨(R u56 Z2065 56),(R Z5361 u84 84),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z6797 u30 30) u94 94),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4076,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,(R (R Z4977 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u43 Z2243 43),(R (R Z5531 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z7239 u30 30) u94 94),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,Z7678,(R u65 Z126 65)⟩,⟨Z927,(R (R Z4397 u23 23) u87 87),Z927,Z927⟩,⟨Z1833,(R Z5132 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2510 113),Z5741,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z283,Z3617,Z283,Z283⟩,⟨Z1144,(R Z4753 u78 78),Z1144,Z1144⟩,⟨Z1981,Z5250,Z1981,Z1981⟩,⟨(R u49 Z2694 49),Z6474,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z402,Z3860,Z402,Z402⟩,⟨Z1377,(R (R Z4905 u78 78) u84 84),Z1377,Z1377⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5418 u23 23) u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6869,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4144 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1601,Z5003,Z1601,Z1601⟩,⟨(R u45 Z2300 45),(R (R (R Z5554 u23 23) u87 87) u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3150 109),(R Z7424 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3238 128),(R (R Z7503 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R u109 Z664 109),Z4248,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u80 Z1657 80),(R Z5064 u78 78),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2325 109),Z5591,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z176,Z3488,(R Z7763 u28 28),Z176⟩,⟨Z995,Z4476,Z995,Z995⟩,⟨Z1874,(R (R Z5173 u78 78) u112 112),Z1874,Z1874⟩,⟨(R u49 Z2531 49),Z5816,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,Z3675,Z331,Z331⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R Z4794 u84 84) u112 112),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2022,Z5312,Z2022,Z2022⟩,⟨(R u56 Z2747 56),(R (R Z6588 u30 30) u94 94),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z483,Z3886,Z483,Z483⟩,⟨Z1411,(R Z4932 u112 112),Z1411,Z1411⟩,⟨Z2204,Z5473,Z2204,Z2204⟩,⟨Z2982,(R Z6982 u28 28),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3322,(R (R (R Z7588 u28 28) u30 30) u94 94),(R u1 Z41 1)⟩,⟨(R u80 Z753 80),Z4324,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1742,(R (R Z5086 u78 78) u84 84),Z1742,Z1742⟩,⟨(R u109 Z2361 109),Z5624,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3522,Z7833,(R u1 Z207 1)⟩,⟨Z1078,Z4592,Z1078,Z1078⟩,⟨Z1890,Z5210,Z1890,Z1890⟩,⟨(R u49 Z2591 49),Z6086,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z365,Z3735,Z365,Z365⟩,⟨Z1299,(R (R Z4825 u23 23) u87 87),Z1299,Z1299⟩,⟨Z2053,(R Z5343 u84 84),Z2053,Z2053⟩,⟨(R Z2784 u120 120),Z6719,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u43 Z516 43),Z4042,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1503,(R Z4961 u112 112),Z1503,Z1503⟩,⟨(R u107 Z2229 107),(R (R Z5515 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),Z7112,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z88,Z3373,(R Z7650 u28 28),Z88⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4376 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1782,Z1782⟩,⟨(R u49 Z2491 49),Z5697,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z261,Z3579,Z261,Z261⟩,⟨Z1114,(R Z4708 u112 112),Z1114,Z1114⟩,⟨Z1962,(R (R Z5233 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u56 Z2647 56),(R Z6364 u28 28),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u80 Z388 80),Z3816,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1342,Z4850,Z1342,Z1342⟩,⟨(R u56 Z2069 56),(R (R Z5368 u84 84) u112 112),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2844 56),(R Z6819 u28 28),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨Z1578,Z4983,Z1578,Z1578⟩,⟨(R u43 Z2247 43),(R (R Z5535 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3113 45),(R (R Z7260 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z139,Z3433,(R (R (R Z7688 u28 28) u30 30) u94 94),Z139⟩,⟨(R Z933 u84 84),(R (R (R Z4402 u23 23) u87 87) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1847,(R Z5139 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2514 113),Z5754,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z292,Z3632,Z292,Z292⟩,⟨Z1201,(R Z4758 u78 78),Z1201,Z1201⟩,⟨Z1985,Z5257,Z1985,Z1985⟩,⟨(R u113 Z2712 113),Z6486,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1385 u28 28),(R Z4909 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5422 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z607,(R Z4156 u78 78),Z607,Z607⟩,⟨Z1608,Z5011,Z1608,Z1608⟩,⟨(R u45 Z2307 45),(R (R Z5560 u23 23) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3179 u64 64),Z7430,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3246 128),(R Z7525 u28 28),(R u65 Z27 65)⟩,⟨(R Z693 u16 16),(R Z4274 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R (R Z5068 u78 78) u112 112),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨Z2329,Z5598,Z2329,Z2329⟩⟩,⟨⟨Z185,Z3496,(R (R Z7777 u30 30) u94 94),Z185⟩,⟨Z1002,(R Z4496 u112 112),Z1002,Z1002⟩,⟨Z1878,(R (R Z5185 u78 78) u112 112),Z1878,Z1878⟩,⟨(R u113 Z2551 113),(R Z5855 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z3684,Z344,Z344⟩,⟨Z1266,Z4811,Z1266,Z1266⟩,⟨Z2034,(R (R (R Z5329 u23 23) u84 84) u87 87),Z2034,Z2034⟩,⟨Z2754,Z6604,Z2754,Z2754⟩⟩,⟨⟨Z495,(R Z3985 u84 84),Z495,Z495⟩,⟨Z1445,(R Z4941 u84 84),Z1445,Z1445⟩,⟨(R u43 Z2212 43),(R Z5483 u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2992,(R (R Z7001 u30 30) u94 94),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R (R Z7598 u30 30) u94 94),(R u1 Z45 1)⟩,⟨Z776,Z4341,Z776,Z776⟩,⟨Z1768,(R Z5093 u78 78),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5645 u112 112),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3550,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,Z4616,Z1093,Z1093⟩,⟨(R u45 Z1905 45),(R Z5217 u112 112),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2605 113),(R (R Z6200 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3759,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1306,Z4829,Z1306,Z1306⟩,⟨(R u56 Z2057 56),(R Z5351 u84 84),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2789 56),Z6779,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4060 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1509,(R (R Z4967 u23 23) u87 87),Z1509,Z1509⟩,⟨(R u107 Z2234 107),(R (R Z5521 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),(R (R Z7143 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,(R (R Z7655 u30 30) u94 94),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4380 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1793 43),(R Z5117 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2497 49),Z5709,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z267,Z3596,Z267,Z267⟩,⟨Z1127,(R (R Z4737 u23 23) u87 87),Z1127,Z1127⟩,⟨Z1967,Z5238,Z1967,Z1967⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6414 u30 30) u94 94),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z392,Z3830,Z392,Z392⟩,⟨Z1353,Z4859,Z1353,Z1353⟩,⟨Z2088,(R Z5374 u84 84),Z2088,Z2088⟩,⟨(R u56 Z2852 56),(R (R (R Z6839 u28 28) u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4122 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1585,Z4989,Z1585,Z1585⟩,⟨(R u43 Z2251 43),(R (R Z5541 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3125 45),(R Z7401 u28 28),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z152,Z3451,(R (R (R Z7733 u28 28) u30 30) u94 94),Z152⟩,⟨(R Z958 u23 23),(R (R Z4416 u23 23) u87 87),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1853,(R Z5150 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2518 113),(R Z5763 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3641,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1215,(R Z4766 u78 78),Z1215,Z1215⟩,⟨Z1990,Z5266,Z1990,Z1990⟩,⟨(R u113 Z2719 113),(R (R (R Z6536 u28 28) u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨Z1390,(R Z4914 u78 78),Z1390,Z1390⟩,⟨Z2175,(R (R Z5429 u23 23) u87 87),Z2175,Z2175⟩,⟨Z2946,Z6911,Z2946,Z2946⟩⟩,⟨⟨Z611,(R (R Z4172 u78 78) u112 112),Z611,Z611⟩,⟨Z1617,(R Z5031 u112 112),Z1617,Z1617⟩,⟨(R u45 Z2312 45),(R (R Z5566 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7447 u28 28),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3196 128),(R (R Z7456 u30 30) u94 94),(R u1 Z4 1)⟩,⟨(R u45 Z627 45),Z4193,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1625,(R Z5049 u112 112),Z1625,Z1625⟩,⟨(R u109 Z2317 109),(R (R Z5575 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z162,Z3458,(R (R (R Z7739 u28 28) u30 30) u94 94),Z162⟩,⟨(R (R Z984 u84 84) u87 87),Z4432,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1862,(R (R Z5160 u78 78) u112 112),Z1862,Z1862⟩,⟨(R u49 Z2524 49),Z5777,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z309,Z3654,Z309,Z309⟩,⟨(R u56 Z1220 56),Z4776,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1995,Z5283,Z1995,Z1995⟩,⟨Z2734,(R (R Z6574 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z470,Z3879,Z470,Z470⟩,⟨Z1397,(R Z4921 u84 84),Z1397,Z1397⟩,⟨Z2194,(R Z5438 u112 112),Z2194,Z2194⟩,⟨(R u60 Z2959 60),Z6959,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R (R Z3313 u112 112) u124 124) 128),Z7552,(R u65 Z32 65)⟩,⟨(R Z746 u16 16),(R (R Z4293 u84 84) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5076 u78 78) u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2334 45),Z5606,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3505,(R (R Z7784 u30 30) u94 94),(R Z192 u84 84)⟩,⟨(R Z1015 u28 28),Z4545,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1883,(R Z5199 u84 84),Z1883,Z1883⟩,⟨(R u113 Z2556 113),(R Z5992 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3710,Z353,Z353⟩,⟨Z1281,(R (R Z4816 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2046,(R (R (R Z5334 u23 23) u84 84) u87 87),Z2046,Z2046⟩,⟨Z2777,Z6630,Z2777,Z2777⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z3996 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z4951 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2222 43),Z5508,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2997,(R (R Z7007 u30 30) u94 94),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R Z7633 u28 28),(R u65 Z66 65)⟩,⟨(R u80 (R Z824 u78 78) 80),(R (R Z4369 u23 23) u87 87),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1774,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5662,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3560,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1099,Z4644,Z1099,Z1099⟩,⟨(R u109 Z1931 109),(R (R Z5224 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),(R (R Z6314 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z3764,Z380,Z380⟩,⟨Z1327,Z4838,Z1327,Z1327⟩,⟨Z2062,(R Z5356 u84 84),Z2062,Z2062⟩,⟨(R Z2834 u120 120),Z6790,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4067 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1516 u94 94),(R (R Z4972 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2240 107),(R (R Z5526 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z7218 u30 30) u94 94),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,Z7673,(R u65 Z117 65)⟩,⟨Z906,(R (R Z4388 u23 23) u87 87),Z906,Z906⟩,⟨(R u107 Z1827 107),(R Z5127 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2507 113),Z5723,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z273,Z3614,Z273,Z273⟩,⟨Z1140,Z4750,Z1140,Z1140⟩,⟨Z1975,Z5246,Z1975,Z1975⟩,⟨(R u49 Z2687 49),(R (R Z6460 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3854,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1359 u94 94),(R Z4897 u112 112),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z5388 u84 84),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z6852 u30 30) u94 94),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u80 Z596 80),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1597 u23 23),(R Z4997 u112 112),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (R Z5546 u23 23) u87 87) u112 112),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u109 Z3143 109),Z7411,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3232 u64 64),Z7479,(R u65 Z20 65)⟩,⟨(R u109 Z659 109),Z4224,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5060 u78 78),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2322 109),(R (R Z5586 u23 23) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z167,Z3464,(R Z7756 u28 28),Z167⟩,⟨Z990,(R Z4452 u112 112),Z990,Z990⟩,⟨Z1867,(R (R Z5167 u78 78) u112 112),Z1867,Z1867⟩,⟨(R u49 Z2528 49),Z5796,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3670,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z4788 u84 84),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2018,(R Z5298 u112 112),Z2018,Z2018⟩,⟨Z2742,(R (R Z6584 u30 30) u94 94),Z2742,Z2742⟩⟩,⟨⟨Z477,Z3883,Z477,Z477⟩,⟨Z1408,Z4925,Z1408,Z1408⟩,⟨Z2201,Z5452,Z2201,Z2201⟩,⟨Z2971,(R (R Z6973 u30 30) u94 94),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R (R Z7569 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z750,(R (R Z4315 u23 23) u87 87),Z750,Z750⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5080 u78 78) u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2338 45),Z5618,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3517,(R (R Z7791 u30 30) u94 94),(R u1 Z200 1)⟩,⟨Z1067,Z4562,Z1067,Z1067⟩,⟨Z1887,(R Z5207 u84 84),Z1887,Z1887⟩,⟨(R u49 Z2578 49),Z6012,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z359,Z3719,Z359,Z359⟩,⟨Z1287,(R (R Z4820 u23 23) u87 87),Z1287,Z1287⟩,⟨Z2050,(R Z5340 u84 84),Z2050,Z2050⟩,⟨(R Z2781 u120 120),Z6677,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4016,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1490 u30 30),Z4957,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2226 107),(R (R Z5512 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7089,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,(R Z7647 u28 28),(R u65 Z70 65)⟩,⟨(R (R u80 (R Z829 u78 78) 80) u112 112),(R (R Z4373 u23 23) u87 87),(R (R u80 (R Z829 u78 78) 80) u112 112),(R (R u80 (R Z829 u78 78) 80) u112 112)⟩,⟨Z1779,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1779,Z1779⟩,⟨(R (R Z2459 u16 16) u64 64),Z5678,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z255,Z3574,Z255,Z255⟩,⟨Z1107,Z4688,Z1107,Z1107⟩,⟨Z1950,(R (R Z5228 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6332,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u80 Z384 80),Z3771,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1336,(R Z4844 u112 112),Z1336,Z1336⟩,⟨(R u56 Z2066 56),(R Z5363 u84 84),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z2838 u87 87) u120 120),Z6801,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4084,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1573,(R (R Z4978 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u43 Z2244 43),(R (R Z5532 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,(R (R (R Z7248 u28 28) u30 30) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3415,Z7679,(R u65 Z127 65)⟩,⟨(R Z930 u84 84),(R (R Z4399 u23 23) u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1837,(R (R Z5133 u78 78) u112 112),Z1837,Z1837⟩,⟨(R u113 Z2511 113),(R Z5745 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z285,Z3618,Z285,Z285⟩,⟨(R Z1145 u94 94),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1982,Z5252,Z1982,Z1982⟩,⟨(R u49 Z2699 49),Z6476,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1378,(R Z4906 u78 78),Z1378,Z1378⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5419 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u49 Z2902 49),Z6874,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4146 u78 78),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1602,Z5004,Z1602,Z1602⟩,⟨(R u45 Z2301 45),(R (R Z5557 u23 23) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3151 109),(R (R Z7425 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3239 128),Z7506,(R u65 Z24 65)⟩,⟨(R Z665 u78 78),(R (R (R Z4257 u23 23) u84 84) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u128 Z1658 128),(R Z5065 u78 78),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2326 109),(R Z5593 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z178,Z3489,(R Z7764 u28 28),Z178⟩,⟨Z996,Z4480,Z996,Z996⟩,⟨Z1875,(R Z5177 u78 78),Z1875,Z1875⟩,⟨(R u49 Z2532 49),(R Z5818 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z333,Z3677,Z333,Z333⟩,⟨Z1254,(R Z4797 u84 84),Z1254,Z1254⟩,⟨Z2028,(R (R (R Z5313 u23 23) u84 84) u87 87),Z2028,Z2028⟩,⟨(R u56 Z2748 56),(R (R Z6590 u30 30) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z484,Z3926,Z484,Z484⟩,⟨Z1412,Z4935,Z1412,Z1412⟩,⟨Z2205,Z5474,Z2205,Z2205⟩,⟨Z2989,(R (R (R Z6992 u28 28) u30 30) u94 94),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R Z7591 u28 28),(R u1 Z42 1)⟩,⟨(R u80 Z755 80),Z4325,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1754,(R (R Z5087 u78 78) u84 84),Z1754,Z1754⟩,⟨(R u109 Z2363 109),(R Z5627 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3524,Z7834,(R u65 Z221 65)⟩,⟨(R Z1089 u87 87),Z4596,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 Z1892 45),Z5213,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R (R Z6134 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,Z3739,Z366,Z366⟩,⟨Z1301,Z4826,Z1301,Z1301⟩,⟨Z2054,(R Z5344 u84 84),Z2054,Z2054⟩,⟨Z2785,(R (R Z6722 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u43 Z519 43),Z4044,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1504,Z4964,Z1504,Z1504⟩,⟨(R u107 Z2230 107),(R (R (R Z5516 u23 23) u87 87) u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),(R (R Z7139 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R (R Z7652 u30 30) u94 94),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4377 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2492 49),(R Z5700 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z262,Z3589,Z262,Z262⟩,⟨Z1122,Z4732,Z1122,Z1122⟩,⟨Z1964,(R (R Z5234 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u60 Z2648 60),(R (R Z6366 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z389,Z3823,Z389,Z389⟩,⟨Z1343,(R Z4854 u112 112),Z1343,Z1343⟩,⟨Z2076,(R Z5371 u84 84),Z2076,Z2076⟩,⟨(R u56 Z2846 56),(R (R Z6820 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4104 u112 112),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1579,Z4984,Z1579,Z1579⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z5536 u23 23) u87 87),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u45 Z3115 45),(R (R Z7261 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z141,Z3434,(R Z7693 u28 28),Z141⟩,⟨Z934,(R (R (R Z4403 u23 23) u87 87) u112 112),Z934,Z934⟩,⟨Z1849,(R (R Z5143 u78 78) u112 112),Z1849,Z1849⟩,⟨(R u113 Z2515 113),(R Z5756 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3633,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1212,(R Z4759 u78 78),Z1212,Z1212⟩,⟨Z1986,Z5259,Z1986,Z1986⟩,⟨(R u113 Z2713 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1387,(R Z4910 u78 78),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5423 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),Z6895,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4160 u78 78),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1610,Z5020,Z1610,Z1610⟩,⟨(R u45 Z2309 45),(R (R (R Z5561 u23 23) u87 87) u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7434 u28 28),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3250,(R Z7526 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4276 u84 84),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u128 Z1669 128),(R Z5071 u78 78),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u45 Z2330 45),Z5599,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3498,(R (R Z7778 u30 30) u94 94),(R Z188 u84 84)⟩,⟨Z1005,Z4508,Z1005,Z1005⟩,⟨Z1879,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1879,Z1879⟩,⟨(R u113 Z2552 113),(R (R Z5919 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3686,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1267,Z4812,Z1267,Z1267⟩,⟨Z2035,(R (R (R Z5330 u23 23) u84 84) u87 87),Z2035,Z2035⟩,⟨Z2759,Z6612,Z2759,Z2759⟩⟩,⟨⟨Z499,(R Z3987 u84 84),Z499,Z499⟩,⟨Z1451,(R Z4943 u84 84),Z1451,Z1451⟩,⟨(R u43 Z2213 43),(R Z5489 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2993 u124 124),(R (R Z7002 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R (R Z7599 u30 30) u94 94),(R u65 Z62 65)⟩,⟨(R u80 Z808 80),(R Z4352 u112 112),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1769,(R Z5095 u78 78),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5653,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3553,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1094 u87 87),Z4620,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1913,Z5220,Z1913,Z1913⟩,⟨(R u113 Z2612 113),Z6204,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z376,Z3760,Z376,Z376⟩,⟨Z1307,Z4830,Z1307,Z1307⟩,⟨Z2058,(R Z5352 u84 84),Z2058,Z2058⟩,⟨(R u56 Z2792 56),Z6781,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u43 Z530 43),Z4061,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1510,(R (R Z4968 u23 23) u87 87),Z1510,Z1510⟩,⟨(R u107 Z2235 107),(R (R Z5522 u23 23) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),Z7160,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,(R (R Z7656 u30 30) u94 94),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4382 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1807,(R Z5118 u78 78),Z1807,Z1807⟩,⟨(R u49 Z2499 49),Z5710,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z268,Z3606,Z268,Z268⟩,⟨Z1128,Z4738,Z1128,Z1128⟩,⟨Z1969,Z5239,Z1969,Z1969⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z6416 u30 30) u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u80 Z393 80),Z3831,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1354 u94 94),Z4860,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z5376 u84 84),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u56 Z2853 56),(R Z6843 u28 28),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4124 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1588,Z4990,Z1588,Z1588⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z5542 u23 23) u87 87),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u109 Z3134 109),(R (R Z7402 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z158,Z3452,(R (R (R Z7735 u28 28) u30 30) u94 94),Z158⟩,⟨(R Z959 u23 23),(R (R Z4417 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1856,(R Z5151 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2519 113),Z5766,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3644,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 Z1216 56),(R Z4767 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1991,Z5267,Z1991,Z1991⟩,⟨(R u113 Z2720 113),(R Z6540 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z460,Z3875,Z460,Z460⟩,⟨Z1391,(R Z4915 u78 78),Z1391,Z1391⟩,⟨Z2176,(R (R Z5430 u23 23) u87 87),Z2176,Z2176⟩,⟨(R u60 Z2947 60),Z6933,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z615,(R Z4184 u78 78),Z615,Z615⟩,⟨(R Z1619 u87 87),Z5035,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2313 109),(R (R (R Z5567 u23 23) u87 87) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3185 128),(R Z7448 u28 28),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3198 128),(R (R Z7457 u30 30) u94 94),(R u1 Z9 1)⟩,⟨(R u45 Z628 45),(R (R Z4200 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5056,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2319 109),(R (R Z5576 u23 23) u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z164,Z3460,(R Z7748 u28 28),Z164⟩,⟨(R (R Z985 u84 84) u87 87),Z4436,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1863,(R Z5164 u78 78),Z1863,Z1863⟩,⟨(R u49 Z2525 49),Z5778,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z315,Z3656,Z315,Z315⟩,⟨(R u56 Z1221 56),Z4782,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1996,Z5284,Z1996,Z1996⟩,⟨(R u56 Z2736 56),(R (R Z6576 u30 30) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z471,Z3880,Z471,Z471⟩,⟨Z1400,Z4922,Z1400,Z1400⟩,⟨Z2195,Z5441,Z2195,Z2195⟩,⟨(R u60 Z2960 60),(R (R Z6962 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R (R Z3314 u112 112) u120 120) 128),Z7554,(R u65 Z34 65)⟩,⟨(R Z747 u16 16),(R (R Z4295 u84 84) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5077 u78 78) u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2335 45),Z5609,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3510,(R (R Z7787 u30 30) u94 94),(R Z193 u84 84)⟩,⟨Z1042,Z4547,Z1042,Z1042⟩,⟨Z1884,(R Z5200 u84 84),Z1884,Z1884⟩,⟨(R u113 Z2557 113),(R (R Z5994 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3712,Z354,Z354⟩,⟨Z1283,(R (R Z4817 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2047,(R (R (R (R Z5335 u23 23) u84 84) u87 87) u112 112),Z2047,Z2047⟩,⟨Z2778,Z6638,Z2778,Z2778⟩⟩,⟨⟨(R Z507 u78 78),Z4000,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1466,(R (R Z4952 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u43 Z2223 43),(R (R Z5509 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2998 u124 124),Z7022,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R (R (R Z7643 u28 28) u30 30) u94 94),(R u65 Z67 65)⟩,⟨(R (R u80 (R Z825 u78 78) 80) u112 112),(R (R Z4370 u23 23) u87 87),(R (R u80 (R Z825 u78 78) 80) u112 112),(R (R u80 (R Z825 u78 78) 80) u112 112)⟩,⟨Z1775,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1775,Z1775⟩,⟨(R Z2456 u64 64),Z5664,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z244,Z3561,Z244,Z244⟩,⟨Z1101,Z4648,Z1101,Z1101⟩,⟨(R u109 Z1936 109),(R (R Z5225 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2626,(R (R Z6316 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u80 Z381 80),Z3765,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1328 u28 28) u30 30),Z4839,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u56 Z2063 56),(R Z5357 u84 84),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R Z2835 u87 87) u120 120),Z6794,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4068 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1517 u94 94),(R (R Z4973 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2241 107),(R (R (R Z5527 u23 23) u87 87) u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z7228 u28 28),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3403,Z7674,(R u65 Z118 65)⟩,⟨Z908,(R (R Z4392 u23 23) u87 87),Z908,Z908⟩,⟨(R u107 Z1828 107),(R Z5129 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2508 113),(R Z5727 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z276,Z3615,Z276,Z276⟩,⟨(R Z1142 u94 94),(R Z4751 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1979,Z5247,Z1979,Z1979⟩,⟨(R u49 Z2688 49),Z6466,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z398,Z3858,Z398,Z398⟩,⟨Z1360,Z4903,Z1360,Z1360⟩,⟨Z2102,(R (R Z5403 u84 84) u112 112),Z2102,Z2102⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z6853 u30 30) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4140 u78 78),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R Z1598 u23 23),Z5000,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u45 Z2298 45),(R (R Z5549 u23 23) u87 87),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3145 109),(R (R Z7414 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3234 u64 64),Z7480,(R u65 Z21 65)⟩,⟨(R u109 Z660 109),Z4232,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5061 u78 78),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2323 109),Z5587,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z172,Z3465,(R Z7759 u28 28),Z172⟩,⟨Z992,Z4464,Z992,Z992⟩,⟨Z1869,(R Z5170 u78 78),Z1869,Z1869⟩,⟨(R u49 Z2529 49),(R Z5797 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3671,Z328,Z328⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z4789 u84 84),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2020,Z5301,Z2020,Z2020⟩,⟨(R u56 Z2745 56),(R (R Z6585 u30 30) u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,⟨Z1409,Z4926,Z1409,Z1409⟩,⟨Z2202,Z5462,Z2202,Z2202⟩,⟨Z2978,Z6976,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,Z7574,(R u1 Z39 1)⟩,⟨(R u80 Z751 80),(R (R Z4316 u23 23) u87 87),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5082 u78 78) u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2339 45),(R Z5620 u112 112),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3519,(R (R Z7792 u30 30) u94 94),(R u1 Z201 1)⟩,⟨Z1076,Z4568,Z1076,Z1076⟩,⟨Z1888,(R (R Z5208 u23 23) u87 87),Z1888,Z1888⟩,⟨(R u49 Z2579 49),(R (R Z6066 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z3722,Z360,Z360⟩,⟨Z1292,(R (R (R Z4821 u23 23) u87 87) u112 112),Z1292,Z1292⟩,⟨Z2051,(R Z5341 u84 84),Z2051,Z2051⟩,⟨(R Z2782 u120 120),Z6694,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4020,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1491 u30 30),Z4958,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2227 107),(R (R Z5513 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7101,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,(R Z7648 u28 28),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4374 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1780,Z1780⟩,⟨(R (R Z2460 u16 16) u64 64),Z5679,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z256,Z3575,Z256,Z256⟩,⟨Z1108,Z4692,Z1108,Z1108⟩,⟨Z1956,(R (R Z5229 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6334,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z386,Z3773,Z386,Z386⟩,⟨Z1337,Z4847,Z1337,Z1337⟩,⟨Z2067,(R Z5364 u84 84),Z2067,Z2067⟩,⟨(R u56 Z2841 56),Z6803,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4088,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1575,Z4980,Z1575,Z1575⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z5533 u23 23) u87 87),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u45 Z3108 45),(R Z7255 u28 28),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3418,Z7680,(R u65 Z128 65)⟩,⟨(R Z931 u84 84),(R (R Z4400 u23 23) u87 87),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1840,(R Z5136 u78 78),Z1840,Z1840⟩,⟨(R u113 Z2512 113),(R Z5746 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z286,Z3619,Z286,Z286⟩,⟨(R Z1146 u94 94),(R Z4755 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1983,(R Z5253 u112 112),Z1983,Z1983⟩,⟨(R u49 Z2700 49),Z6478,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z429,Z3862,Z429,Z429⟩,⟨(R Z1383 u28 28),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5420 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2916,Z6875,Z2916,Z2916⟩⟩,⟨⟨(R u80 Z604 80),(R Z4150 u78 78),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1604,(R Z5007 u112 112),Z1604,Z1604⟩,⟨(R u45 Z2303 45),(R (R Z5558 u23 23) u87 87),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3153,Z7428,Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3241 128),Z7507,(R u65 Z25 65)⟩,⟨Z689,(R (R (R Z4259 u23 23) u84 84) u87 87),Z689,Z689⟩,⟨(R u80 Z1659 80),(R Z5066 u78 78),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 Z2327 109),Z5596,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z180,Z3491,(R (R Z7772 u30 30) u94 94),Z180⟩,⟨Z999,Z4484,Z999,Z999⟩,⟨Z1876,(R (R Z5178 u78 78) u112 112),Z1876,Z1876⟩,⟨(R u113 Z2549 113),(R Z5823 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z335,Z3680,Z335,Z335⟩,⟨Z1255,(R (R Z4799 u23 23) u87 87),Z1255,Z1255⟩,⟨Z2029,(R (R (R Z5327 u23 23) u84 84) u87 87),Z2029,Z2029⟩,⟨(R u56 Z2749 56),(R (R Z6594 u30 30) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z488,Z3976,Z488,Z488⟩,⟨Z1440,Z4936,Z1440,Z1440⟩,⟨Z2206,(R Z5476 u112 112),Z2206,Z2206⟩,⟨Z2990,(R Z6995 u28 28),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R Z7595 u28 28),(R u1 Z43 1)⟩,⟨(R u80 Z756 80),Z4333,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1755,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1755,Z1755⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5633 u112 112),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z3545,Z7837,(R u65 Z225 65)⟩,⟨(R Z1090 u87 87),Z4600,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u45 Z1898 45),Z5214,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2603 113),Z6174,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,Z3756,Z369,Z369⟩,⟨Z1304,Z4827,Z1304,Z1304⟩,⟨(R u56 Z2055 56),(R (R Z5347 u84 84) u112 112),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2786 u120 120),Z6736,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u43 Z521 43),Z4048,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1506,Z4965,Z1506,Z1506⟩,⟨(R u107 Z2232 107),(R (R Z5519 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),(R (R Z7140 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,(R (R Z7653 u30 30) u94 94),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4378 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5115 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2493 49),(R Z5701 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z263,Z3591,Z263,Z263⟩,⟨Z1124,(R Z4733 u78 78),Z1124,Z1124⟩,⟨Z1965,Z5235,Z1965,Z1965⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6368 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u80 Z390 80),Z3826,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1347,Z4857,Z1347,Z1347⟩,⟨Z2079,(R Z5372 u84 84),Z2079,Z2079⟩,⟨(R u56 Z2847 56),Z6824,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z587 u16 16),Z4116,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,Z4985,Z1582,Z1582⟩,⟨(R u43 Z2249 43),(R (R (R Z5537 u23 23) u87 87) u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3117 45),(R (R Z7263 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z150,Z3437,(R (R Z7701 u30 30) u94 94),Z150⟩,⟨Z936,(R (R (R Z4404 u23 23) u87 87) u112 112),Z936,Z936⟩,⟨Z1850,(R Z5146 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2516 113),Z5760,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3635,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1213,(R Z4760 u78 78),Z1213,Z1213⟩,⟨Z1988,Z5260,Z1988,Z1988⟩,⟨(R u113 Z2714 113),Z6504,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R Z4912 u78 78),Z1388,Z1388⟩,⟨Z2155,(R (R Z5425 u23 23) u87 87),Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R Z6907 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4166 u78 78),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1611,Z5022,Z1611,Z1611⟩,⟨(R u45 Z2310 45),(R (R Z5564 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7435 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3263,(R (R Z7534 u30 30) u94 94),(R u65 Z29 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4280 u84 84),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z5072 u78 78),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u45 Z2331 45),Z5600,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z189,Z3500,(R (R Z7779 u30 30) u94 94),Z189⟩,⟨Z1008,Z4512,Z1008,Z1008⟩,⟨Z1880,(R Z5195 u84 84),Z1880,Z1880⟩,⟨(R u113 Z2553 113),Z5972,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z348,Z3688,Z348,Z348⟩,⟨Z1276,(R (R Z4813 u23 23) u87 87),Z1276,Z1276⟩,⟨Z2041,(R (R (R Z5331 u23 23) u84 84) u87 87),Z2041,Z2041⟩,⟨Z2768,Z6618,Z2768,Z2768⟩⟩,⟨⟨Z500,(R Z3988 u84 84),Z500,Z500⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z4944 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u43 Z2214 43),(R Z5494 u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2994 u124 124),(R (R Z7003 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R (R Z7600 u30 30) u94 94),(R u65 Z63 65)⟩,⟨(R u80 Z809 80),Z4361,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1770,(R (R Z5097 u78 78) u112 112),Z1770,Z1770⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5654,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3555,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,Z4624,Z1095,Z1095⟩,⟨(R u109 Z1918 109),Z5221,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),Z6302,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3761,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1315,Z4831,Z1315,Z1315⟩,⟨(R u56 Z2059 56),(R Z5353 u84 84),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2795 56),(R Z6783 u28 28),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4062,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1513 u94 94),(R (R Z4969 u23 23) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2237 107),(R (R Z5523 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3047 u124 124),Z7165,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3388,(R (R Z7657 u30 30) u94 94),(R u1 Z104 1)⟩,⟨Z883,(R (R Z4383 u23 23) u87 87),Z883,Z883⟩,⟨(R u107 Z1815 107),(R (R Z5122 u78 78) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2500 49),Z5711,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z269,Z3609,Z269,Z269⟩,⟨Z1131,Z4739,Z1131,Z1131⟩,⟨Z1970,Z5241,Z1970,Z1970⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6454 u28 28),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u80 Z394 80),Z3833,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1355 u94 94),Z4861,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2097 u112 112),(R (R Z5377 u84 84) u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u56 Z2856 56),(R (R Z6849 u30 30) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4126 u78 78) u84 84),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1591,Z4991,Z1591,Z1591⟩,⟨(R u107 Z2270 107),(R (R Z5543 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3137 109),Z7405,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z159,Z3454,(R (R (R Z7736 u28 28) u30 30) u94 94),Z159⟩,⟨(R Z962 u23 23),(R (R Z4419 u23 23) u87 87),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1858,(R (R Z5152 u78 78) u112 112),Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z5767,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3649,Z300,Z300⟩,⟨(R u56 Z1217 56),(R (R Z4770 u23 23) u87 87),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1992,Z5268,Z1992,Z1992⟩,⟨(R u113 Z2725 113),(R Z6552 u28 28),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z463,Z3876,Z463,Z463⟩,⟨Z1393,(R (R Z4916 u78 78) u112 112),Z1393,Z1393⟩,⟨Z2177,Z5432,Z2177,Z2177⟩,⟨(R u60 Z2949 60),Z6934,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z618,(R Z4186 u78 78),Z618,Z618⟩,⟨(R Z1620 u87 87),Z5041,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2314 109),(R (R Z5570 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3186 128),(R (R Z7453 u30 30) u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3209 u94 94),(R (R Z7459 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u45 Z634 45),Z4208,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5057 u78 78) u84 84),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2320 109),(R (R (R Z5579 u23 23) u87 87) u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z165,Z3462,(R Z7754 u28 28),Z165⟩,⟨(R Z986 u84 84),Z4440,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1864,(R Z5165 u78 78),Z1864,Z1864⟩,⟨(R u49 Z2526 49),Z5789,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z318,Z3665,Z318,Z318⟩,⟨(R Z1222 u23 23),(R (R (R Z4785 u23 23) u84 84) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2006,Z5290,Z2006,Z2006⟩,⟨(R u56 Z2737 56),(R (R Z6578 u30 30) u94 94),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,⟨Z1401,(R (R Z4923 u23 23) u87 87),Z1401,Z1401⟩,⟨Z2197,Z5442,Z2197,Z2197⟩,⟨(R u60 Z2962 60),Z6967,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),Z7557,(R u1 Z36 1)⟩,⟨(R Z748 u16 16),(R Z4308 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5078 u78 78) u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2336 45),Z5611,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z194,Z3512,(R (R Z7788 u30 30) u94 94),Z194⟩,⟨(R Z1063 u23 23),Z4556,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1885,(R (R Z5203 u84 84) u112 112),Z1885,Z1885⟩,⟨(R u113 Z2558 113),(R (R Z5996 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3713,Z356,Z356⟩,⟨Z1284,(R (R Z4818 u23 23) u87 87),Z1284,Z1284⟩,⟨Z2048,(R (R (R Z5338 u23 23) u84 84) u87 87),Z2048,Z2048⟩,⟨Z2779,Z6658,Z2779,Z2779⟩⟩,⟨⟨(R Z508 u78 78),Z4004,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1477,Z4954,Z1477,Z1477⟩,⟨(R u43 Z2224 43),(R (R Z5510 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,Z7023,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R Z7644 u28 28),(R u65 Z68 65)⟩,⟨(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R Z4371 u23 23) u87 87),(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨Z1777,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1777,Z1777⟩,⟨(R Z2457 u16 16),Z5666,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z247,Z3564,Z247,Z247⟩,⟨Z1102,(R Z4656 u112 112),Z1102,Z1102⟩,⟨Z1939,(R (R Z5226 u23 23) u87 87),Z1939,Z1939⟩,⟨Z2628,Z6320,Z2628,Z2628⟩⟩,⟨⟨Z382,Z3767,Z382,Z382⟩,⟨(R (R Z1330 u28 28) u30 30),Z4840,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2064,(R (R Z5358 u84 84) u112 112),Z2064,Z2064⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6796 u28 28),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4072,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1518,(R (R (R Z4974 u23 23) u87 87) u112 112),Z1518,Z1518⟩,⟨Z2242,(R (R Z5530 u23 23) u87 87),Z2242,Z2242⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z7229 u30 30) u94 94),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3405,Z7675,(R u65 Z125 65)⟩,⟨Z926,(R (R Z4396 u23 23) u87 87),Z926,Z926⟩,⟨(R u107 Z1830 107),(R Z5130 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2509 113),(R Z5738 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z277,Z3616,Z277,Z277⟩,⟨(R Z1143 u94 94),(R (R Z4752 u78 78) u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1980,Z5249,Z1980,Z1980⟩,⟨(R u49 Z2693 49),Z6470,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u80 Z399 80),Z3859,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1371,(R Z4904 u78 78),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5410 u84 84) u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z6854 u30 30) u94 94),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z599,(R Z4142 u78 78),Z599,Z599⟩,⟨Z1599,Z5001,Z1599,Z1599⟩,⟨(R u45 Z2299 45),(R (R Z5550 u23 23) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3147 109),Z7419,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3236 u64 64),(R Z7502 u28 28),(R u65 Z22 65)⟩,⟨(R u109 Z663 109),(R Z4236 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1656,(R Z5062 u78 78),Z1656,Z1656⟩,⟨(R u109 Z2324 109),Z5589,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z174,Z3467,(R Z7761 u28 28),Z174⟩,⟨Z993,Z4468,Z993,Z993⟩,⟨Z1870,(R Z5171 u78 78),Z1870,Z1870⟩,⟨(R u49 Z2530 49),(R Z5802 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z330,Z3672,Z330,Z330⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z4790 u84 84),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2021,(R Z5305 u112 112),Z2021,Z2021⟩,⟨(R u56 Z2746 56),(R (R Z6586 u30 30) u94 94),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z480,Z3885,Z480,Z480⟩,⟨Z1410,Z4929,Z1410,Z1410⟩,⟨Z2203,Z5463,Z2203,Z2203⟩,⟨Z2979,Z6978,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R Z7578 u28 28),(R u1 Z40 1)⟩,⟨(R u80 Z752 80),Z4317,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1731,(R (R (R Z5083 u78 78) u84 84) u112 112),Z1731,Z1731⟩,⟨(R u109 Z2360 109),Z5623,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3521,Z7818,(R u1 Z206 1)⟩,⟨Z1077,(R Z4570 u112 112),Z1077,Z1077⟩,⟨Z1889,Z5209,Z1889,Z1889⟩,⟨(R u49 Z2588 49),(R (R Z6068 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z363,Z3733,Z363,Z363⟩,⟨Z1293,(R (R Z4824 u23 23) u87 87),Z1293,Z1293⟩,⟨(R u56 Z2052 56),(R Z5342 u84 84),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2783 u120 120),Z6713,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z512,(R Z4032 u112 112),Z512,Z512⟩,⟨Z1492,Z4960,Z1492,Z1492⟩,⟨(R u107 Z2228 107),(R (R Z5514 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7109 u30 30) u94 94),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨Z87,Z3372,(R Z7649 u28 28),Z87⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4375 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),Z1781,Z1781⟩,⟨(R u49 Z2490 49),Z5696,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z258,Z3578,Z258,Z258⟩,⟨Z1111,(R Z4704 u112 112),Z1111,Z1111⟩,⟨Z1959,(R (R (R Z5230 u23 23) u87 87) u112 112),Z1959,Z1959⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6338,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u80 Z387 80),Z3774,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1341,Z4849,Z1341,Z1341⟩,⟨(R u56 Z2068 56),(R Z5365 u84 84),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2843 56),(R (R Z6809 u30 30) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4092,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1576,Z4982,Z1576,Z1576⟩,⟨(R u43 Z2246 43),(R (R Z5534 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3111 45),(R (R Z7259 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3432,Z7682,(R u65 Z130 65)⟩,⟨(R Z932 u84 84),(R (R (R Z4401 u23 23) u87 87) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1841,(R Z5137 u78 78),Z1841,Z1841⟩,⟨(R u113 Z2513 113),Z5753,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z289,Z3620,Z289,Z289⟩,⟨(R Z1147 u94 94),(R Z4756 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1984,Z5256,Z1984,Z1984⟩,⟨(R u113 Z2708 113),Z6482,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1384 u28 28),(R Z4908 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5421 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),Z6889,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z605,(R Z4152 u78 78),Z605,Z605⟩,⟨Z1605,Z5010,Z1605,Z1605⟩,⟨(R u45 Z2306 45),(R (R Z5559 u23 23) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,Z7429,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3244 128),(R (R (R Z7522 u28 28) u30 30) u94 94),(R u65 Z26 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4260 u23 23) u84 84) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u128 Z1660 128),(R Z5067 u78 78),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2328 109),Z5597,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z182,Z3495,(R (R Z7776 u30 30) u94 94),Z182⟩,⟨Z1001,Z4492,Z1001,Z1001⟩,⟨Z1877,(R Z5181 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2550 113),(R Z5838 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z341,Z3683,Z341,Z341⟩,⟨Z1260,Z4801,Z1260,Z1260⟩,⟨Z2032,(R (R (R Z5328 u23 23) u84 84) u87 87),Z2032,Z2032⟩,⟨(R u56 Z2750 56),(R (R Z6596 u30 30) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z489,(R Z3980 u78 78),Z489,Z489⟩,⟨Z1442,(R (R (R Z4938 u23 23) u84 84) u87 87),Z1442,Z1442⟩,⟨(R u43 Z2210 43),Z5481,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2991,(R Z6999 u28 28),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R (R Z7597 u30 30) u94 94),(R u1 Z44 1)⟩,⟨(R u80 Z758 80),Z4337,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1756,(R Z5089 u78 78),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5638 u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3546,Z7843,(R u65 Z226 65)⟩,⟨(R Z1091 u87 87),(R Z4604 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1899 45),Z5215,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2604 113),(R (R Z6198 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,Z3758,Z372,Z372⟩,⟨Z1305,Z4828,Z1305,Z1305⟩,⟨Z2056,(R Z5350 u84 84),Z2056,Z2056⟩,⟨Z2787,(R (R Z6739 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z522 43),(R Z4052 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1507,(R (R Z4966 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u107 Z2233 107),(R (R Z5520 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),(R (R Z7141 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,(R (R Z7654 u30 30) u94 94),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4379 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1792 43),(R Z5116 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2495 49),Z5708,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z265,Z3595,Z265,Z265⟩,⟨Z1125,Z4736,Z1125,Z1125⟩,⟨Z1966,Z5236,Z1966,Z1966⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6372,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z391,Z3829,Z391,Z391⟩,⟨Z1348,Z4858,Z1348,Z1348⟩,⟨Z2082,(R Z5373 u84 84),Z2082,Z2082⟩,⟨(R u56 Z2850 56),(R (R Z6830 u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4120,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1584,(R Z4986 u112 112),Z1584,Z1584⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z5540 u23 23) u87 87),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u45 Z3121 45),Z7399,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z151,Z3439,(R (R Z7703 u30 30) u94 94),Z151⟩,⟨(R Z957 u23 23),(R (R Z4414 u23 23) u87 87),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1852,(R Z5149 u78 78),Z1852,Z1852⟩,⟨(R u113 Z2517 113),Z5761,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3639,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u56 Z1214 56),(R (R Z4763 u78 78) u112 112),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1989,(R Z5263 u112 112),Z1989,Z1989⟩,⟨(R u113 Z2718 113),(R (R (R Z6534 u28 28) u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨Z1389,(R Z4913 u78 78),Z1389,Z1389⟩,⟨Z2169,(R (R (R Z5426 u23 23) u87 87) u112 112),Z2169,Z2169⟩,⟨Z2942,(R (R Z6908 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z610 80),(R Z4168 u78 78),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1614,Z5028,Z1614,Z1614⟩,⟨(R u45 Z2311 45),(R (R Z5565 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7444 u28 28) u30 30) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 Z3294 128),(R (R Z7535 u30 30) u94 94),(R u65 Z30 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4284 u84 84),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u45 Z2332 45),Z5601,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3501,(R (R Z7782 u30 30) u94 94),(R Z190 u84 84)⟩,⟨(R Z1011 u28 28),Z4514,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1881,(R Z5196 u84 84),Z1881,Z1881⟩,⟨(R u113 Z2554 113),Z5982,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3707,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1278,(R (R Z4814 u23 23) u87 87),Z1278,Z1278⟩,⟨Z2043,(R (R (R Z5332 u23 23) u84 84) u87 87),Z2043,Z2043⟩,⟨Z2769,Z6620,Z2769,Z2769⟩⟩,⟨⟨Z501,Z3989,Z501,Z501⟩,⟨(R Z1462 u124 124),(R (R Z4947 u84 84) u112 112),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2216 43),(R Z5501 u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2995 u124 124),(R (R Z7004 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3335,(R (R Z7601 u30 30) u94 94),(R u65 Z64 65)⟩,⟨(R u80 Z811 80),Z4363,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1771,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5658 u112 112),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3557,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1096,Z4628,Z1096,Z1096⟩,⟨(R u109 Z1924 109),(R (R Z5222 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),Z6304,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3762,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1316,(R Z4833 u112 112),Z1316,Z1316⟩,⟨Z2060,(R Z5354 u84 84),Z2060,Z2060⟩,⟨Z2827,(R (R Z6784 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z542 107),Z4063,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1514 u94 94),(R (R Z4970 u23 23) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z5524 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7193 u30 30) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3394,(R (R Z7658 u30 30) u94 94),(R u65 Z115 65)⟩,⟨Z894,(R (R Z4384 u23 23) u87 87),Z894,Z894⟩,⟨(R u107 Z1818 107),(R Z5125 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2505 49),(R Z5712 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3610,Z270,Z270⟩,⟨Z1133,Z4740,Z1133,Z1133⟩,⟨Z1972,(R Z5242 u112 112),Z1972,Z1972⟩,⟨Z2681,(R Z6456 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z395,Z3842,Z395,Z395⟩,⟨(R Z1356 u94 94),(R Z4863 u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z5382 u84 84),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u56 Z2859 56),(R (R Z6850 u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4128 u78 78) u84 84),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1593 u23 23),Z4992,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u107 Z2272 107),(R (R Z5544 u23 23) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3139 109),Z7406,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z160,Z3455,(R (R (R Z7737 u28 28) u30 30) u94 94),Z160⟩,⟨Z982,(R (R Z4420 u23 23) u87 87),Z982,Z982⟩,⟨Z1859,(R Z5157 u78 78),Z1859,Z1859⟩,⟨Z2522,(R Z5769 u112 112),Z2522,Z2522⟩⟩,⟨⟨Z302,Z3651,Z302,Z302⟩,⟨Z1218,Z4771,Z1218,Z1218⟩,⟨Z1993,Z5269,Z1993,Z1993⟩,⟨(R u113 Z2726 113),(R (R Z6570 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z465,Z3877,Z465,Z465⟩,⟨Z1394,(R Z4919 u78 78),Z1394,Z1394⟩,⟨Z2178,Z5434,Z2178,Z2178⟩,⟨(R u60 Z2957 60),(R (R Z6937 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4188 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1622 u87 87),(R Z5042 u112 112),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2315 109),(R (R Z5571 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3189,(R (R Z7454 u30 30) u94 94),Z3189,Z3189⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35347 ok35347)
