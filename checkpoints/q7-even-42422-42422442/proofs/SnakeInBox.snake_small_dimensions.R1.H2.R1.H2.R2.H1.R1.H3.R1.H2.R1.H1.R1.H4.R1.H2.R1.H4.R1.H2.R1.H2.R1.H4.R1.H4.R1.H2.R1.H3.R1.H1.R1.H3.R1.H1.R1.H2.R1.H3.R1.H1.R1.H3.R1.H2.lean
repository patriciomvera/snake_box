import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s19219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113260301500446) (lf 57349) (lf 57349)) (node (lf 1342130966965346338) (lf 7674485120582419595272) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 103367511432038938879508502) (lf 3195173)) (node (node (lf 900812294652502148) (lf 12483264570) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339638579221) (lf 10737877012) (lf 31339638579221) (lf 31339638579221)) (lf 8929278100447367282850) (lf 3359063)) (node (node (lf 29139004465157) (lf 950363984107126792) (lf 29139004465157) (lf 29139004465157)) (node (lf 1663171) (lf 936838887815708708) (lf 1663171) (lf 1663171)) (lf 16040943819) (lf 8322048028)) (node (node (lf 352291) (lf 950357389318963242) (lf 352291) (lf 352291)) (node (lf 130305886871749) (lf 8707908152260916215888) (lf 130305886871749) (lf 130305886871749)) (lf 2023667) (lf 954846689523925016))) (node (node (node (lf 1204363) (lf 11274813480) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 74770549178376) (lf 130303739125901) (lf 130303739125901)) (lf 104576584825608356753915930) (lf 3178801)) (node (node (lf 1946263557) (lf 13691224140) (lf 1946263557) (lf 1946263557)) (node (lf 134152566751396) (lf 1098976173398310932) (lf 134152566751396) (lf 134152566751396)) (lf 15906676901) (lf 3178861)) (node (node (lf 10330428896601853558792) (lf 950363984509779982) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670172895966150788) (lf 8560226090190170095654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1957999) (lf 13691805772)) (node (node (lf 99517413499013) (lf 129756532932656) (lf 99517413499013) (lf 99517413499013)) (lf 8707854109071898083468) (lf 1711436586065756268) (lf 92366493253660))) (node (node (node (lf 13221568645) (lf 13691617356) (lf 13221568645) (lf 13221568645)) (node (lf 16040419471) (lf 8560145008904202862600) (lf 16040419471) (lf 16040419471)) (lf 6241755165) (lf 3350935)) (node (node (lf 113810124955787) (lf 102262903406650) (lf 113810124955787) (lf 113810124955787)) (node (lf 94905178124557991190806554) (lf 936842191719497770) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16577781927) (lf 3277175)) (node (node (lf 2080595987) (lf 134154579509268) (lf 2080595987) (lf 2080595987)) (node (lf 99135164195684672269221896) (lf 936856480001851440) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129722695761) (lf 116561319805012)) (node (node (lf 26940786663461) (lf 130856044576824) (lf 26940786663461) (lf 26940786663461)) (lf 5436465225) (lf 3293443) (lf 14227767324))) (node (node (node (lf 7305658333200028598407) (lf 12080611380) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439150206995) (lf 936825693676109836) (lf 32439150206995) (lf 32439150206995)) (lf 876647) (lf 3244363)) (node (node (lf 1225005487863463944) (lf 7600977402648716738632) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 69823350956091) (lf 1071964474192019524) (lf 69823350956091) (lf 69823350956091)) (lf 15638241449) (lf 3506559)) (node (node (lf 10551960982613777399830) (lf 1044951123033391140) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302231115) (lf 134153036005432) (lf 5302231115) (lf 5302231115)) (lf 68727329300565) (lf 954857689203769368)) (node (node (lf 31339370061833) (lf 1044951125986181200) (lf 31339370061833) (lf 31339370061833)) (lf 64327135043605) (lf 3473689) (lf 109959619084316)))) (node (node (node (node (lf 548875) (lf 10604232734) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 936836692550746120) (lf 11611234443) (lf 11611234443)) (lf 2023623) (lf 3326245)) (node (node (lf 2885804043) (lf 13825065024) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412501) (lf 801730896981164052) (lf 64324987412501) (lf 64324987412501)) (lf 7852630117) (lf 3539291)) (node (node (lf 1237015) (lf 1062965519663857672) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 936852087592583204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68727060930667) (lf 13087522846)) (node (node (lf 1400995) (lf 950373881993625642) (lf 1400995) (lf 1400995)) (lf 114912724033677) (lf 2007273) (lf 810734797835190300))) (node (node (node (lf 7158066364012550996100) (lf 11275305000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 936823494652854280) (lf 130304812884109) (lf 130304812884109)) (lf 1810587) (lf 3227955)) (node (node (lf 112711552835717) (lf 13825441870) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638497305) (lf 104466221613076) (lf 31339638497305) (lf 31339638497305)) (lf 9003074085041038983332) (lf 3342701)) (node (node (lf 10330573028832560971784) (lf 1071972719321268238) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 13893181639) (lf 97860293378096) (lf 13893181639) (lf 13893181639)) (lf 69826438324303) (lf 14227767363)) (node (node (lf 8412490009117514285188) (lf 950367285460631602) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 100949364644900102929432590) (lf 1711436585663037532) (lf 11543642140))) (node (node (node (lf 1105927) (lf 1409148) (lf 1105927) (lf 1105927)) (node (lf 16040583311) (lf 8781587002582412951560) (lf 16040583311) (lf 16040583311)) (lf 14832804045) (lf 3473729)) (node (node (lf 13892837519) (lf 927851479636181056) (lf 13892837519) (lf 13892837519)) (node (lf 138001394393267) (lf 114359947362352) (lf 138001394393267) (lf 138001394393267)) (lf 62129454243913) (lf 3375485)) (node (node (lf 10671579275) (lf 14161510560) (lf 10671579275) (lf 10671579275)) (node (lf 110514274869385) (lf 1071971067906097200) (lf 110514274869385) (lf 110514274869385)) (lf 13577312605488510795824) (lf 918817891967795224)) (node (node (lf 31339370061863) (lf 116012436914256) (lf 31339370061863) (lf 31339370061863)) (lf 7583965261) (lf 3178765) (lf 102258876825628))) (node (node (node (lf 2751668233) (lf 927840484519837748) (lf 2751668233) (lf 2751668233)) (node (lf 92487031319405306755432466) (lf 103364831592462) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1892581) (lf 3391821)) (node (node (lf 1225023082331209736) (lf 927853680941187148) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1432213954964701214) (lf 747687701318516772) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 1925227) (lf 10201096216)) (node (node (lf 88521357615247) (lf 950352991003951142) (lf 88521357615247) (lf 88521357615247)) (node (lf 15772262603) (lf 1062977062656868408) (lf 15772262603) (lf 15772262603)) (lf 13724904574675183108148) (lf 102264782405656)) (node (node (lf 92919941079177) (lf 1099005866588143720) (lf 92919941079177) (lf 92919941079177)) (lf 1098999269653364932) (lf 3391773) (lf 113258154016796)))) (node (node (node (node (lf 1138821) (lf 927828389891932190) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 846766899026231304) (lf 12550758539) (lf 12550758539)) (lf 5973385289) (lf 3260711)) (node (node (lf 11476770955) (lf 1032256) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 1098968476816801812) (lf 64324987297813) (lf 64324987297813)) (lf 7852564517) (lf 3228003)) (node (node (lf 10268893331) (lf 116011094343692) (lf 10268893331) (lf 10268893331)) (node (lf 125907840344261) (lf 8560226089090658467876) (lf 125907840344261) (lf 125907840344261)) (lf 68726792429645) (lf 1409091)) (node (node (lf 10773348927599102173218) (lf 1098994318964588586) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 121509793800333) (lf 8389615723) (lf 900806791724777500))) (node (node (node (lf 1409392645) (lf 7822338313941447966760) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674252) (lf 855758700152291336) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 2056395) (lf 3211577)) (node (node (lf 918828891447050372) (lf 14228111444) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1405158271937314840) (lf 1071971067906097172) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 7986864231) (lf 3408241)) (node (node (lf 10268885128) (lf 14160363540) (lf 10268885128) (lf 10268885128)) (node (lf 13893165191) (lf 114354578456624) (lf 13893165191) (lf 13893165191)) (lf 16040911055) (lf 917571)) (node (node (lf 1324114368224616482) (lf 1071972721737187378) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 936862535504150670) (lf 14093884494345342271550) (lf 918833285130780700))) (node (node (node (lf 9597689991) (lf 116559776186452) (lf 9597689991) (lf 9597689991)) (node (lf 130854635782286) (lf 7010402336126691033100) (lf 130854635782286) (lf 130854635782286)) (lf 1810641) (lf 3227973)) (node (node (lf 5435940877) (lf 112158642372672) (lf 5435940877) (lf 5435940877)) (node (lf 9224227824150619963546) (lf 104464342564920) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13282160193960349040680) (lf 3473789)) (node (node (lf 837756402512576650) (lf 950350791846445092) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128106595131529) (lf 1071986461069115440) (lf 128106595131529) (lf 128106595131529)) (lf 16846332147) (lf 83571205439512)) (node (node (lf 57728185999399) (lf 134154580099188) (lf 57728185999399) (lf 57728185999399)) (lf 14027448521) (lf 3440913) (lf 102262903357468))) (node (node (node (lf 110511187370119) (lf 98964503134260) (lf 110511187370119) (lf 110511187370119)) (node (lf 133603213598867) (lf 936826793187737614) (lf 133603213598867) (lf 133603213598867)) (lf 1990887) (lf 3440975)) (node (node (lf 12013756563) (lf 116009215262728) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028280) (lf 90163711967268) (lf 175926223028280) (lf 175926223028280)) (lf 7449960491) (lf 92369915805724)) (node (node (lf 855771900802187414) (lf 950363986120392742) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 59928551710733) (lf 1062963873886077008) (lf 59928551710733) (lf 59928551710733)) (lf 16443547861) (lf 113259898847256)) (node (node (lf 92919873962120) (lf 5239505895649074839560) (lf 92919873962120) (lf 92919873962120)) (lf 974937) (lf 3522845) (lf 92369580261406)))) (node (node (node (node (lf 1138823) (lf 11544100904) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 747672308692598792) (lf 95119232770189) (lf 95119232770189)) (lf 761883) (lf 3244331)) (node (node (lf 13624270987) (lf 13422805064) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 114354578391060) (lf 134702859460773) (lf 134702859460773)) (lf 15638241477) (lf 3178857)) (node (node (lf 10671546503) (lf 950350790370050062) (lf 10671546503) (lf 10671546503)) (node (lf 8412670172896167502018) (lf 1044926379994775590) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 130307833233612) (lf 13087752250)) (node (node (lf 99517413531813) (lf 116011630624816) (lf 99517413531813) (lf 99517413531813)) (lf 8117504253868195217548) (lf 16846250171) (lf 86869740339228))) (node (node (node (lf 4630683653) (lf 918833291573428276) (lf 4630683653) (lf 4630683653)) (node (lf 11476983951) (lf 1044938476770623496) (lf 11476983951) (lf 11476983951)) (lf 6241820749) (lf 3506491)) (node (node (lf 5301723147) (lf 918836583665762362) (lf 5301723147) (lf 5301723147)) (node (lf 32439015923739) (lf 1071946882005975076) (lf 32439015923739) (lf 32439015923739)) (lf 15638257863) (lf 3506545)) (node (node (lf 2080612379) (lf 116011227922452) (lf 2080612379) (lf 2080612379)) (node (lf 57729796874309) (lf 114361826410544) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946225) (lf 1032227)) (node (node (lf 15503532199) (lf 116011630624824) (lf 15503532199) (lf 15503532199)) (lf 1712209) (lf 3195139) (lf 524316))) (node (node (node (lf 10134610055) (lf 112162266251316) (lf 10134610055) (lf 10134610055)) (node (lf 7583703081) (lf 936836692819181580) (lf 7583703081) (lf 7583703081)) (lf 843877) (lf 3408201)) (node (node (lf 3288440841) (lf 116555749425216) (lf 3288440841) (lf 3288440841)) (node (lf 12685099180) (lf 127555966599272) (lf 12685099180) (lf 12685099180)) (lf 13282160193960214593576) (lf 3383707)) (node (node (lf 1279072873654468620) (lf 116011094540324) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1044945627757707400) (lf 855787295239290930) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9224480056519836713138) (lf 7822176175558769311768)) (node (node (lf 57727649128485) (lf 1062965523287736382) (lf 57727649128485) (lf 57727649128485)) (lf 1728707) (lf 3227925) (lf 7516717084))) (node (node (node (lf 756688309476966532) (lf 112162668904506) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8929061900174174208146) (lf 7674728318260832927758) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1925315) (lf 3391829)) (node (node (lf 15944596496389) (lf 116007603929096) (lf 15944596496389) (lf 15944596496389)) (node (lf 565315) (lf 846774597486788644) (lf 565315) (lf 565315)) (lf 16846266603) (lf 1597468)) (node (node (lf 10805829785) (lf 1062965521677123622) (lf 10805829785) (lf 10805829785)) (node (lf 59928551661581) (lf 1071986466303623276) (lf 59928551661581) (lf 59928551661581)) (lf 2023543) (lf 10201579544)) (node (node (lf 127554691563656) (lf 7674476113383164837896) (lf 127554691563656) (lf 127554691563656)) (lf 778263) (lf 3473695) (lf 102265185058846))))) (node (node (node (node (node (lf 90117) (lf 116558836432926) (lf 90117) (lf 90117)) (node (lf 1342130965958639626) (lf 936823494652624904) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1728711) (lf 3227941)) (node (node (lf 1138699) (lf 12483280954) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 12617777172) (lf 64325255864371) (lf 64325255864371)) (lf 7315726437) (lf 3359067)) (node (node (lf 46732801187861) (lf 950367282642059272) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 1044925280483213348) (lf 1613893) (lf 1613893)) (lf 16040943787) (lf 10603487262)) (node (node (lf 417827) (lf 116009885696042) (lf 417827) (lf 417827)) (node (lf 130305886871693) (lf 8781695128555888640080) (lf 130305886871693) (lf 130305886871693)) (lf 2023655) (lf 83571205734424))) (node (node (node (lf 1335435) (lf 112161460944936) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 103363220209672) (lf 103915460010125) (lf 103915460010125)) (lf 1810643) (lf 3211569)) (node (node (lf 5167620109) (lf 13691240524) (lf 5167620109) (lf 5167620109)) (node (lf 134153036538020) (lf 12616925204) (lf 134153036538020) (lf 134153036538020)) (lf 16443547845) (lf 3195245)) (node (node (lf 10330573011789929414664) (lf 950373880114577422) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 936842186350526506) (lf 1630279) (lf 1630279)) (lf 69826572574827) (lf 13826023502)) (node (node (lf 125906229502117) (lf 116010422566962) (lf 125906229502117) (lf 125906229502117)) (lf 100949364644900102929465414) (lf 1711436586065756252) (lf 92367432777756))) (node (node (node (lf 11074117765) (lf 13825835086) (lf 11074117765) (lf 11074117765)) (node (lf 12819161231) (lf 7674728314962298044424) (lf 12819161231) (lf 12819161231)) (lf 8389369885) (lf 3375425)) (node (node (lf 13892706443) (lf 102263037624378) (lf 13892706443) (lf 13892706443)) (node (lf 105016045559987) (lf 1071950180540858410) (lf 105016045559987) (lf 105016045559987)) (lf 15503777959) (lf 3449251)) (node (node (lf 2080595979) (lf 116009886548010) (lf 2080595979) (lf 2080595979)) (node (lf 99135754527527676485877768) (lf 1044942872669356080) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129722695729) (lf 10939777148)) (node (node (lf 31338833174565) (lf 134154579509304) (lf 31338833174565) (lf 31338833174565)) (lf 7583965263) (lf 3318163) (lf 917532))) (node (node (node (lf 1122313) (lf 12080627764) (lf 1122313) (lf 1122313)) (node (lf 11289668610479358230546) (lf 936852085981970444) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 942183) (lf 3293515)) (node (node (lf 1225023080049508360) (lf 918844282663174216) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 69823350956063) (lf 1044949473497514064) (lf 69823350956063) (lf 69823350956063)) (lf 128108474212521) (lf 3539327)) (node (node (lf 10551960982613777399822) (lf 1062965521542905892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7181295691) (lf 936853181466918968) (lf 7181295691) (lf 7181295691)) (lf 68727329300533) (lf 94568201453592)) (node (node (lf 57728186064937) (lf 1062965524495695952) (lf 57728186064937) (lf 57728186064937)) (lf 102762974726248130400632900) (lf 3490073) (lf 112158508154908)))) (node (node (node (node (lf 548883) (lf 837756396404949022) (lf 548883) (lf 548883)) (node (lf 15772000427) (lf 1071944681372106760) (lf 15772000427) (lf 15772000427)) (lf 1630359) (lf 3162407)) (node (node (lf 5033517067) (lf 14227767360) (lf 5033517067) (lf 5033517067)) (node (lf 31339638464533) (lf 90163711868948) (lf 31339638464533) (lf 31339638464533)) (lf 7315693637) (lf 3318163)) (node (node (lf 1677910035) (lf 1071972718918615048) (lf 1677910035) (lf 1677910035)) (node (lf 97926681115941660810297348) (lf 1044938478649671716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727060930661) (lf 918841536971112478)) (node (node (lf 1466531) (lf 1044951123436044330) (lf 1466531) (lf 1466531)) (lf 121510062301325) (lf 16510779624) (lf 10603446300))) (node (node (node (lf 1089541) (lf 11275321384) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 1044909887320358920) (lf 846771849111306380) (lf 846771849111306380)) (lf 1728715) (lf 3277107)) (node (node (lf 94567463469188) (lf 13825458254) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737953443865) (lf 114361826410516) (lf 35737953443865) (lf 35737953443865)) (lf 1892455) (lf 3285391)) (node (node (lf 88520954929289) (lf 116009482878996) (lf 88520954929289) (lf 88520954929289)) (node (lf 15503794375) (lf 103366038798384) (lf 15503794375) (lf 15503794375)) (lf 69826438291535) (lf 14228676692)) (node (node (lf 8412526037914533249156) (lf 950373882530496562) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 100949364644899552838074382) (lf 14093884496544902529118) (lf 11543756828))) (node (node (node (lf 1006706695) (lf 1409150) (lf 1006706695) (lf 1006706695)) (node (lf 104465014505614) (lf 9002947931467330224136) (lf 104465014505614) (lf 104465014505614)) (lf 778319) (lf 3522881)) (node (node (lf 927828394254614662) (lf 109959619084352) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7010609527555859234970) (lf 127554087092272) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 62129454243881) (lf 3391869)) (node (node (lf 12550660251) (lf 116011631378500) (lf 12550660251) (lf 12550660251)) (node (lf 128106595147913) (lf 1098992666072973360) (lf 128106595147913) (lf 128106595147913)) (lf 13577312605488242360368) (lf 927825091356753944)) (node (node (lf 26940786663433) (lf 127557510332520) (lf 26940786663433) (lf 26940786663433)) (lf 7583965257) (lf 3293453) (lf 900822184887795740))) (node (node (node (lf 4899151881) (lf 954862082686713908) (lf 4899151881) (lf 4899151881)) (node (lf 102816485367955) (lf 1071944681774759950) (lf 102816485367955) (lf 102816485367955)) (lf 1925349) (lf 3457357)) (node (node (lf 1543675923) (lf 112158642765900) (lf 1543675923) (lf 1543675923)) (node (lf 12819325087) (lf 747687701855387684) (lf 12819325087) (lf 12819325087)) (lf 7449976939) (lf 13087473688)) (node (node (lf 105014166282395) (lf 950357389050527782) (lf 105014166282395) (lf 105014166282395)) (node (lf 13758980235) (lf 936853188714823742) (lf 13758980235) (lf 13758980235)) (lf 16443662549) (lf 10201071640)) (node (node (lf 128104447402149) (lf 1071986467847127148) (lf 128104447402149) (lf 128104447402149)) (lf 120960574963908) (lf 3440925) (lf 116555749425180)))) (node (node (node (node (lf 1204357) (lf 86868935311390) (lf 1204357) (lf 1204357)) (node (lf 15772115115) (lf 7674584199774221926408) (lf 15772115115) (lf 15772115115)) (lf 5973385241) (lf 3326247)) (node (node (lf 13624254603) (lf 116561655005256) (lf 13624254603) (lf 13624254603)) (node (lf 103915996995749) (lf 97859890708500) (lf 103915996995749) (lf 103915996995749)) (lf 6778560549) (lf 3260771)) (node (node (lf 10671562903) (lf 116008006352910) (lf 10671562903) (lf 10671562903)) (node (lf 112713432342661) (lf 91263223595046) (lf 112713432342661) (lf 112713432342661)) (lf 13429734148749317144652) (lf 12080930868)) (node (node (lf 10773348921001831055364) (lf 116010422517808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 130305886822541) (lf 8389615675) (lf 918821190502694940))) (node (node (node (lf 2483134469) (lf 954855487496159272) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 936823494652919816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1663131) (lf 3277113)) (node (node (lf 112161729912964) (lf 1015920) (lf 112161729912964) (lf 112161729912964)) (node (lf 1405154423310975000) (lf 801730904363253796) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 7449927719) (lf 3441009)) (node (node (lf 87971199107208) (lf 116010422517780) (lf 87971199107208) (lf 87971199107208)) (node (lf 8486430125394151096454) (lf 127550328602672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407344877774) (lf 1597552)) (node (node (lf 10847144904496058220550) (lf 1098994319501459506) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1071971074416656526) (lf 115457101795695841518534718) (lf 98964368424988))) (node (node (node (lf 10134560903) (lf 102266661453876) (lf 10134560903) (lf 10134560903)) (node (lf 130854635749518) (lf 7674485122781442850828) (lf 130854635749518) (lf 130854635749518)) (lf 1810593) (lf 3293509)) (node (node (lf 3288457225) (lf 954876376337989696) (lf 3288457225) (lf 3288457225)) (node (lf 9224218816401005428890) (lf 114359947362360) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 108807456308923179341512744) (lf 3506557)) (node (node (lf 1279038238836817932) (lf 950352990869733412) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107132035209) (lf 103366038847538) (lf 128107132035209) (lf 128107132035209)) (lf 16443662515) (lf 83571339657240)) (node (node (lf 57727112241161) (lf 950367286265937982) (lf 57727112241161) (lf 57727112241161)) (lf 14027432137) (lf 3457297) (lf 102263037575196))) (node (node (node (lf 92919001325701) (lf 98964503232564) (lf 92919001325701) (lf 92919001325701)) (node (lf 837768498751226002) (lf 936852086116188174) (lf 837768498751226002) (lf 837768498751226002)) (lf 1892547) (lf 3457359)) (node (node (lf 945853788618670227) (lf 950349690455752712) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 175926223028272) (lf 103365099257892) (lf 175926223028272) (lf 175926223028272)) (lf 8255266859) (lf 286748)) (node (node (lf 855771900802187406) (lf 950367284655325222) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 59928820162629) (lf 1071971073140834384) (lf 59928820162629) (lf 59928820162629)) (lf 16443547829) (lf 116558433779736)) (node (node (lf 127554691580068) (lf 630578717843881992) (lf 127554691580068) (lf 127554691580068)) (lf 729111) (lf 3359007) (lf 11544018974)))) (node (node (node (node (lf 1204359) (lf 954857690277511208) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 7674593206973476683784) (lf 130303739125925) (lf 130303739125925)) (lf 1007691) (lf 3260715)) (node (node (lf 7453250302387237781643) (lf 113263388508236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103366241173668) (lf 97860293378068) (lf 103366241173668) (lf 103366241173668)) (lf 15638241445) (lf 3211625)) (node (node (lf 711652314142883974) (lf 950352989393338382) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7822338331541218279556) (lf 1044926379994841126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130307833233580) (lf 1335360)) (node (node (lf 125905692598437) (lf 114354779979824) (lf 125905692598437) (lf 125905692598437)) (lf 8707800064226900869260) (lf 138004951548090) (lf 86869874556956))) (node (node (node (lf 4630814725) (lf 98967590142004) (lf 4630814725) (lf 4630814725)) (node (lf 16040419495) (lf 1062952875280138248) (lf 16040419495) (lf 16040419495)) (lf 8389369941) (lf 3162431)) (node (node (lf 5301723143) (lf 927843783054721082) (lf 5301723143) (lf 5301723143)) (node (lf 11585104751532957909018) (lf 91270202916902) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15638257831) (lf 3178869)) (node (node (lf 1946378259) (lf 127557509644308) (lf 1946378259) (lf 1946378259)) (node (lf 44535120437257) (lf 127555966140464) (lf 44535120437257) (lf 44535120437257)) (lf 62129856913489) (lf 1335422)) (node (node (lf 15503515783) (lf 116012436029496) (lf 15503515783) (lf 15503515783)) (lf 62127843434573) (lf 3219847) (lf 13422362652))) (node (node (node (lf 11208351879) (lf 113261777895476) (lf 11208351879) (lf 11208351879)) (node (lf 7583834161) (lf 1062937482385784844) (lf 7583834161) (lf 7583834161)) (lf 876645) (lf 3424585)) (node (node (lf 5435924489) (lf 116556688949312) (lf 5435924489) (lf 5435924489)) (node (lf 12685050028) (lf 129754989854828) (lf 12685050028) (lf 12685050028)) (lf 15638257865) (lf 3408255)) (node (node (lf 1279072873654419468) (lf 950363985986175012) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1044949476249747592) (lf 104466221613112) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2007157) (lf 756688307798474776)) (node (node (lf 31338833158153) (lf 1071972722542493758) (lf 31338833158153) (lf 31338833158153)) (lf 1990867) (lf 3375385) (lf 8322023452))) (node (node (node (lf 900803497552822404) (lf 113262180548666) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1089973376418857106) (lf 90170691190804) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1925283) (lf 3424597)) (node (node (lf 29139004497941) (lf 950357387037261832) (lf 29139004497941) (lf 29139004497941)) (node (lf 614467) (lf 7674647265562168016932) (lf 614467) (lf 614467)) (lf 15906726091) (lf 112155286593564)) (node (node (lf 10805821592) (lf 1071972720931880998) (lf 10805821592) (lf 10805821592)) (node (lf 100344827939109294114947140) (lf 7674728344649111994430) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523800691) (lf 837753097870065688)) (node (node (lf 1400875) (lf 639585917098639368) (lf 1400875) (lf 1400875)) (lf 974919) (lf 3490079) (lf 10603724830))))) (node (node (node (node (node (lf 90119) (lf 10604118046) (lf 90119) (lf 90119)) (node (lf 10994736881380117200906) (lf 87970057486344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 2023635) (lf 3260709)) (node (node (lf 1006739467) (lf 13422362688) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 130852622024724) (lf 29140480991253) (lf 29140480991253)) (lf 7852597349) (lf 3391835)) (node (node (lf 83417800140907063963435012) (lf 950373879711924232) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 46734412161093) (lf 1098968476816965668) (lf 46734412161093) (lf 46734412161093)) (lf 9224444023324234301610) (lf 10940039198)) (node (node (lf 1351843) (lf 116011094589482) (lf 1351843) (lf 1351843)) (node (lf 121510062301381) (lf 8781713142954398154832) (lf 121510062301381) (lf 121510062301381)) (lf 2023669) (lf 83571339952152))) (node (node (node (lf 1597579) (lf 116559507521576) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 855758700152225800) (lf 130304812884133) (lf 130304812884133)) (lf 1810635) (lf 3162419)) (node (node (lf 9887797112474035109892) (lf 116562057658446) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953542185) (lf 114354578456596) (lf 35737953542185) (lf 35737953542185)) (lf 16443547813) (lf 3244397)) (node (node (lf 10330573028832560988180) (lf 1044951121556996110) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 5302198343) (lf 936852087995236394) (lf 5302198343) (lf 5302198343)) (lf 69826572574823) (lf 14227767331)) (node (node (lf 6641602578041397330052) (lf 116011094655026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 100948774286038799349235726) (lf 1711436586065690716) (lf 1409052))) (node (node (node (lf 13221601413) (lf 14228488276) (lf 13221601413) (lf 13221601413)) (node (lf 16040583335) (lf 8560226073697495678984) (lf 16040583335) (lf 16040583335)) (lf 1810645) (lf 3408193)) (node (node (lf 10671480967) (lf 918836587021303866) (lf 10671480967) (lf 10671480967)) (node (lf 103916399648939) (lf 10737877040) (lf 103916399648939) (lf 103916399648939)) (lf 9076870068535266164902) (lf 3187075)) (node (node (lf 3959676955) (lf 116010423418930) (lf 3959676955) (lf 3959676955)) (node (lf 99135754527527676485861384) (lf 1044949469739221040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 62129722499121) (lf 13087260796)) (node (node (lf 22542605918217) (lf 116011228954686) (lf 22542605918217) (lf 22542605918217)) (lf 62127843418185) (lf 3350935) (lf 1015836))) (node (node (node (lf 1677795335) (lf 900818886352961588) (lf 1677795335) (lf 1677795335)) (node (lf 11289920815357093109794) (lf 1062952875548573708) (lf 11289920815357093109794) (lf 11289920815357093109794)) (lf 942187) (lf 3342667)) (node (node (lf 1225023082331226124) (lf 927851481917931592) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 69823216705567) (lf 1071971071261786192) (lf 69823216705567) (lf 69823216705567)) (lf 15638012073) (lf 10200834072)) (node (node (lf 10551960982613777367054) (lf 1071972720797663268) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99740291179273090748661770) (lf 1044949469739221048) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68727329169461) (lf 98966247473176)) (node (node (lf 57727649128457) (lf 1071972723750453328) (lf 57727649128457) (lf 57727649128457)) (lf 102762089264516544363790356) (lf 3522841) (lf 112158642372636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837756399626174494) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431499) (lf 6125057697579801018376) (lf 102815948431499) (lf 102815948431499)) (lf 2023575) (lf 3211559)) (node (node (lf 9597722763) (lf 917568) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 103365099159572) (lf 64325255864357) (lf 64325255864357)) (lf 7315693605) (lf 3514795)) (node (node (lf 2080579607) (lf 1098994316682887176) (lf 2080579607) (lf 2080579607)) (node (lf 97926681115943859833552900) (lf 1062952877159186468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129722662989) (lf 92369916002344)) (node (node (lf 1351717) (lf 1062965521945559082) (lf 1351717) (lf 1351717)) (lf 130306155323533) (lf 2056315) (lf 837756396002066460))) (node (node (node (lf 1409359877) (lf 954855485616947240) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674276) (lf 7674647250169005228040) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 2056403) (lf 3326259)) (node (node (lf 112159649513604) (lf 14227996756) (lf 112159649513604) (lf 112159649513604)) (node (lf 11511056563710483300376) (lf 129754989428756) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 7449944167) (lf 3342703)) (node (node (lf 87971199107208) (lf 116009617113108) (lf 87971199107208) (lf 87971199107208)) (node (lf 13490512007) (lf 12616925232) (lf 13490512007) (lf 13490512007)) (lf 13503521126143666995278) (lf 917539)) (node (node (lf 8412526040113556504708) (lf 1044951123972915250) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 131405532684431) (lf 14093884496544902398014) (lf 12080021532))) (node (node (node (lf 2617319431) (lf 954875282731991116) (lf 2617319431) (lf 2617319431)) (node (lf 130854635782310) (lf 639588116121894924) (lf 130854635782310) (lf 130854635782310)) (lf 1040479) (lf 3547567)) (node (node (lf 1006739465) (lf 954875276826345536) (lf 1006739465) (lf 1006739465)) (node (lf 9224227824150620029098) (lf 97867272749106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 62129454227529) (lf 3416479)) (node (node (lf 12550627475) (lf 129756533358700) (lf 12550627475) (lf 12550627475)) (node (lf 128107132035269) (lf 1062977062656868400) (lf 128107132035269) (lf 128107132035269)) (lf 13577312604388730732592) (lf 954846689523630104)) (node (node (lf 57727649128487) (lf 129756533588076) (lf 57727649128487) (lf 57727649128487)) (lf 114912858317001) (lf 3375377) (lf 918836583665713180))) (node (node (node (lf 4899282953) (lf 98964368523316) (lf 4899282953) (lf 4899282953)) (node (lf 133603213615283) (lf 103363622862862) (lf 133603213615283) (lf 133603213615283)) (lf 1990885) (lf 3490125)) (node (node (lf 3422724115) (lf 8456732784) (lf 3422724115) (lf 3422724115)) (node (lf 12819316894) (lf 8560036937906308562980) (lf 12819316894) (lf 12819316894)) (lf 7315742795) (lf 107212585173016)) (node (node (lf 105014166282383) (lf 116009617260582) (lf 105014166282383) (lf 105014166282383)) (node (lf 15772278987) (lf 1062957276816310340) (lf 15772278987) (lf 15772278987)) (lf 16443662517) (lf 109961363914776)) (node (node (lf 128104447402121) (lf 1099008065611399276) (lf 128104447402121) (lf 128104447402121)) (lf 134155184283858) (lf 3473693) (lf 116556688949276)))) (node (node (node (node (lf 1335429) (lf 86869874835486) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 8560027915313891016712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 5973286937) (lf 3162411)) (node (node (lf 10403045515) (lf 13422690376) (lf 10403045515) (lf 10403045515)) (node (lf 134702859460787) (lf 3758489620) (lf 134702859460787) (lf 134702859460787)) (lf 15906709733) (lf 3309923)) (node (node (lf 10268893319) (lf 116009215311886) (lf 10268893319) (lf 10268893319)) (node (lf 125908377247941) (lf 103365233475622) (lf 125908377247941) (lf 125908377247941)) (lf 130307900154029) (lf 98964502642723)) (node (node (lf 88255274414891845003001860) (lf 14160429104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 130306960629901) (lf 8523833403) (lf 927828389891653660))) (node (node (node (lf 4630618117) (lf 12081004596) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 1044909887320424456) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2056347) (lf 3359035)) (node (node (lf 1171471) (lf 1032304) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 90170691354660) (lf 1531963) (lf 1531963)) (lf 16040927463) (lf 3457393)) (node (node (lf 10738671752) (lf 14160429076) (lf 10738671752) (lf 10738671752)) (node (lf 1646665) (lf 129749620293680) (lf 1646665) (lf 1646665)) (lf 62129856946281) (lf 1335420)) (node (node (lf 10847144904496058220550) (lf 14161510456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1071971074416623758) (lf 3162371) (lf 98964502642716))) (node (node (node (lf 11208302727) (lf 12080119860) (lf 11208302727) (lf 11208302727)) (node (lf 4362477609) (lf 87970325856268) (lf 4362477609) (lf 4362477609)) (lf 1712289) (lf 3342661)) (node (node (lf 5435940873) (lf 113258019799104) (lf 5435940873) (lf 5435940873)) (node (lf 103916399665325) (lf 104466222415934) (lf 103916399665325) (lf 103916399665325)) (lf 13282128667113555558440) (lf 3539325)) (node (node (lf 10478164980977407000588) (lf 950357388916310052) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1044949476249747652) (lf 936846584397103154) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577880243) (lf 86871619387416)) (node (node (lf 31339370061861) (lf 950373883335802942) (lf 31339370061861) (lf 31339370061861)) (lf 696403) (lf 3490065) (lf 112155286831132))) (node (node (node (lf 110511187370117) (lf 12482773050) (lf 110511187370117) (lf 110511187370117)) (node (lf 1089973376486105250) (lf 1062952875682791438) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 1892515) (lf 3539279)) (node (node (lf 29139004465171) (lf 950350789967396872) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926222979120) (lf 1044925280483147812) (lf 175926222979120) (lf 175926222979120)) (lf 7181262891) (lf 1335324)) (node (node (lf 855771900802154638) (lf 950373881725190182) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 44535388872717) (lf 1062977068025610344) (lf 44535388872717) (lf 44535388872717)) (lf 16443416757) (lf 10201464856)) (node (node (lf 1044928033423917192) (lf 846753704886501384) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 974931) (lf 3408159) (lf 98966650126366)))) (node (node (node (node (lf 1335431) (lf 98967321215016) (lf 1335431) (lf 1335431)) (node (lf 103915460059277) (lf 8560036922513145774088) (lf 103915460059277) (lf 103915460059277)) (lf 614427) (lf 3309867)) (node (node (lf 1155085) (lf 116561923440716) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 103366038798356) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 16443613413) (lf 3228009)) (node (node (lf 1253401) (lf 116008006647822) (lf 1253401) (lf 1253401)) (node (lf 8412634141899923931268) (lf 936852087726800934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307833036972) (lf 1597504)) (node (node (lf 99517145063557) (lf 116012436029488) (lf 99517145063557) (lf 99517145063557)) (lf 8707854109071898132620) (lf 68727732084845) (lf 11274616860))) (node (node (node (lf 9463472261) (lf 1409088) (lf 9463472261) (lf 9463472261)) (node (lf 12819193999) (lf 7231979435594699227144) (lf 12819193999) (lf 12819193999)) (lf 6241820701) (lf 3244351)) (node (node (lf 5301854223) (lf 954865381221597242) (lf 5301854223) (lf 5301854223)) (node (lf 11585104751532957843482) (lf 93469226172458) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16040911047) (lf 3342709)) (node (node (lf 1946378251) (lf 129756532932628) (lf 1946378251) (lf 1946378251)) (node (lf 57729259970569) (lf 129754989428784) (lf 57729259970569) (lf 57729259970569)) (lf 62129856913457) (lf 1032259)) (node (node (lf 1035920284480454790) (lf 127557509644344) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5436465229) (lf 3252619) (lf 13690830876))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (node (lf 1369155863667154984) (lf 103363488645132) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 942181) (lf 3457353)) (node (node (lf 5436219405) (lf 8456634432) (lf 5436219405) (lf 5436219405)) (node (lf 1564735) (lf 134153036365940) (lf 1564735) (lf 1564735)) (lf 15638257833) (lf 3441023)) (node (node (lf 1302559) (lf 950367284521107492) (lf 1302559) (lf 1302559)) (node (lf 1044949476249731208) (lf 114361826410552) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 68727329415253) (lf 11543969816)) (node (node (lf 57728185999397) (lf 1044951125180874820) (lf 57728185999397) (lf 57728185999397)) (lf 1728659) (lf 3408153) (lf 8456241180))) (node (node (node (lf 900812293645844612) (lf 116560715481146) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482805) (lf 10737811476) (lf 1482805) (lf 1482805)) (lf 1990851) (lf 3490133)) (node (node (lf 46731190542357) (lf 116007603994632) (lf 46731190542357) (lf 46731190542357)) (node (lf 1614019) (lf 9002812838871671652388) (lf 1614019) (lf 1614019)) (lf 15906726059) (lf 112155286855708)) (node (node (lf 303139) (lf 1098994318696153126) (lf 303139) (lf 303139)) (node (lf 100344237589254090412032012) (lf 8560172060188781084734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523800679) (lf 918817891968090136)) (node (node (lf 58827831861259) (lf 846754804398145544) (lf 58827831861259) (lf 58827831861259)) (lf 581655) (lf 3522847) (lf 109961766567966))))) (node (node (node (node (node (lf 155655) (lf 10604216350) (lf 155655) (lf 155655)) (node (lf 12550774955) (lf 103364831543304) (lf 12550774955) (lf 12550774955)) (lf 1728663) (lf 3309861)) (node (node (lf 2885787659) (lf 13690830912) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 90163174998036) (lf 64324987412517) (lf 64324987412517)) (lf 7047258149) (lf 3490139)) (node (node (lf 83418980840614172431630340) (lf 1044951121154342920) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 55530505183301) (lf 855787294299766820) (lf 55530505183301) (lf 55530505183301)) (lf 1941613) (lf 10603749406)) (node (node (lf 1368227) (lf 950367284923760682) (lf 1368227) (lf 1368227)) (node (lf 130306155323589) (lf 8781713156148537688168) (lf 130306155323589) (lf 130306155323589)) (lf 2023657) (lf 954846691403137048))) (node (node (node (lf 1597587) (lf 11275206696) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 882780298319101960) (lf 130303739076749) (lf 130303739076749)) (lf 2056413) (lf 3195187)) (node (node (lf 112711552835723) (lf 13825343566) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737953542169) (lf 134148203675668) (lf 35737953542169) (lf 35737953542169)) (lf 15369543845) (lf 3309933)) (node (node (lf 10330573028832560988168) (lf 1062965520066510862) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 6912811079) (lf 1062952877561839658) (lf 6912811079) (lf 6912811079)) (lf 69826572574799) (lf 14228414548)) (node (node (lf 8412526040113757855906) (lf 950363986925699122) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 100949364644900102929465358) (lf 14020088513050675347548) (lf 112161729380380))) (node (node (node (lf 13221798021) (lf 1409136) (lf 13221798021) (lf 13221798021)) (node (lf 16040386703) (lf 8707800026287440527368) (lf 16040386703) (lf 16040386703)) (lf 1810637) (lf 3440961)) (node (node (lf 13892706439) (lf 102263038017594) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648923) (lf 12617777200) (lf 103916399648923) (lf 103916399648923)) (lf 1908841) (lf 3219847)) (node (node (lf 10671579283) (lf 14161281080) (lf 10671579283) (lf 10671579283)) (node (lf 128106595147973) (lf 1062963868517138480) (lf 128106595147973) (lf 128106595147973)) (lf 62129454063665) (lf 10200776728)) (node (node (lf 57727112241189) (lf 116011631607876) (lf 57727112241189) (lf 57727112241189)) (lf 5436448841) (lf 3547567) (lf 1032220))) (node (node (node (lf 22541666164743) (lf 918833285130879028) (lf 22541666164743) (lf 22541666164743)) (node (lf 11289920812058490978322) (lf 7674701295563557027852) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 106994141370981130044981282) (lf 3375437)) (node (node (lf 1225023082331226120) (lf 109959619510344) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1432179870104240158) (lf 1071984265401319528) (lf 1432179870104240158) (lf 1432179870104240158)) (lf 1049465172316979368) (lf 10939990040)) (node (node (lf 88521357615255) (lf 1098994318561935396) (lf 88521357615255) (lf 88521357615255)) (node (lf 13893214411) (lf 1062963868517138488) (lf 13893214411) (lf 13893214411)) (lf 13724936101522781798452) (lf 810731504266543128)) (node (node (lf 57728185999369) (lf 1071984268823871592) (lf 57728185999369) (lf 57728185999369)) (lf 102762974726248130400632852) (lf 3375389) (lf 113258019799068)))) (node (node (node (node (lf 1106053) (lf 837756400565698590) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 738665108900970504) (lf 129205167038635) (lf 129205167038635)) (lf 135254024700054) (lf 3227943)) (node (node (lf 10403029131) (lf 1015872) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864341) (lf 936838887815544852) (lf 64325255864341) (lf 64325255864341)) (lf 7852564549) (lf 3162467)) (node (node (lf 1677910023) (lf 950352989259120652) (lf 1677910023) (lf 1677910023)) (node (lf 117111747322053) (lf 1098981674178215972) (lf 117111747322053) (lf 117111747322053)) (lf 68727060930637) (lf 1409059)) (node (node (lf 10773132748219717271556) (lf 1071972721200316458) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 130306960629957) (lf 8523849851) (lf 86865713807388))) (node (node (node (lf 2483101701) (lf 92366493450280) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 103363220275208) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1728667) (lf 3178809)) (node (node (lf 112161729912970) (lf 14228095060) (lf 112161729912970) (lf 112161729912970)) (node (lf 1405158271937314856) (lf 134153036005396) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 7047274535) (lf 3375473)) (node (node (lf 10738671766) (lf 116009885581332) (lf 10738671766) (lf 10738671766)) (node (lf 15503843527) (lf 104457765847088) (lf 15503843527) (lf 15503843527)) (lf 16040943823) (lf 1335408)) (node (node (lf 1324080283297005574) (lf 1062965522482430002) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 1071971074416656582) (lf 14093884496544365527102) (lf 98960341893148))) (node (node (node (lf 2617368583) (lf 112161729675340) (lf 2617368583) (lf 2617368583)) (node (lf 130853293572238) (lf 846754804666581004) (lf 130853293572238) (lf 130853293572238)) (lf 778271) (lf 3178821)) (node (node (lf 3288457229) (lf 112158508154944) (lf 3288457229) (lf 3288457229)) (node (lf 9224227824150620029082) (lf 12617777208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 62129453998121) (lf 3441021)) (node (node (lf 12550627467) (lf 130856044986478) (lf 12550627467) (lf 12550627467)) (node (lf 114912455598217) (lf 1071984262045827120) (lf 114912455598217) (lf 114912455598217)) (lf 7852679219) (lf 83570400133144)) (node (node (lf 31338833174537) (lf 130856045215854) (lf 31338833174537) (lf 31338833174537)) (lf 14027448525) (lf 3408145) (lf 927843783054671900))) (node (node (node (lf 92919001325703) (lf 900818889976905780) (lf 92919001325703) (lf 92919001325703)) (node (lf 133602810945683) (lf 855761998687109134) (lf 133602810945683) (lf 133602810945683)) (lf 1925351) (lf 3359055)) (node (node (lf 10403111059) (lf 116007603699720) (lf 10403111059) (lf 10403111059)) (node (lf 35738356228145) (lf 801730896981262372) (lf 35738356228145) (lf 35738356228145)) (lf 7315742763) (lf 107212585287704)) (node (node (lf 720663361889681550) (lf 116011094556710) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1679437) (lf 1044949475376562256) (lf 1679437) (lf 1679437)) (lf 134706483601589) (lf 112160387203096)) (node (node (lf 128104447385737) (lf 1099009165123027054) (lf 128104447385737) (lf 128104447385737)) (lf 134154714497220) (lf 3490077) (lf 8456732700)))) (node (node (node (node (lf 1597573) (lf 86869875228702) (lf 1597573) (lf 1597573)) (node (lf 103915460059301) (lf 747672308155727880) (lf 103915460059301) (lf 103915460059301)) (lf 1007709) (lf 3195179)) (node (node (lf 11476787339) (lf 13422788680) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 12616859668) (lf 134702322573477) (lf 134702322573477)) (lf 16443580645) (lf 3342691)) (node (node (lf 10671546515) (lf 950349690858405902) (lf 10671546515) (lf 10671546515)) (node (lf 117111747289221) (lf 936839987327270950) (lf 117111747289221) (lf 117111747289221)) (lf 130307497500845) (lf 98964502765620)) (node (node (lf 10773348927598900822020) (lf 14161510448) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8707854109071898132676) (lf 16846315707) (lf 954849988058529820))) (node (node (node (lf 2483200005) (lf 98967589748788) (lf 2483200005) (lf 2483200005)) (node (lf 12819194023) (lf 936852085713534984) (lf 12819194023) (lf 12819194023)) (lf 1126020867216195738) (lf 3391803)) (node (node (lf 2080497675) (lf 1032316) (lf 2080497675) (lf 2080497675)) (node (lf 34638576115755) (lf 936838893184614436) (lf 34638576115755) (lf 34638576115755)) (lf 16577798375) (lf 3482023)) (node (node (lf 1269787) (lf 14161510420) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 104466221613104) (lf 40136939708425) (lf 40136939708425)) (lf 62129856946257) (lf 1597564)) (node (node (lf 11342766215) (lf 116011227922488) (lf 11342766215) (lf 11342766215)) (lf 1071970524325265550) (lf 3187075) (lf 12482723868))) (node (node (node (lf 13355786375) (lf 109963242962996) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446953) (lf 103364831576076) (lf 62126769446953) (lf 62126769446953)) (lf 14765654176) (lf 3375433)) (node (node (lf 5436219407) (lf 113258154016832) (lf 5436219407) (lf 5436219407)) (node (lf 12685099188) (lf 114361827065936) (lf 12685099188) (lf 12685099188)) (lf 13282160193960348811304) (lf 3359103)) (node (node (lf 1279072873654468628) (lf 116009483042852) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 936859236700815496) (lf 1098976173398360114) (lf 936859236700815496) (lf 936859236700815496)) (lf 16846315699) (lf 711652308303462424)) (node (node (lf 26940786647049) (lf 1044951124778221630) (lf 26940786647049) (lf 26940786647049)) (lf 1745107) (lf 3178773) (lf 113254932676636))) (node (node (node (lf 110512261243017) (lf 109963645616186) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089970077883973778) (lf 7674701296663068655630) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1990891) (lf 3375445)) (node (node (lf 46731190509587) (lf 950352988990685192) (lf 46731190509587) (lf 46731190509587)) (node (lf 1597507) (lf 801730897383931940) (lf 1597507) (lf 1597507)) (lf 16040960235) (lf 548892)) (node (node (lf 855771350710796430) (lf 1044951123167608870) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 59928820162573) (lf 1071984267280367720) (lf 59928820162573) (lf 59928820162573)) (lf 1103514964915290292) (lf 10201563160)) (node (node (lf 127554691580040) (lf 7010393326728413020168) (lf 127554691580040) (lf 127554691580040)) (lf 679959) (lf 3440927) (lf 810734798640676894)))) (node (node (node (node (lf 1597575) (lf 102265856147496) (lf 1597575) (lf 1597575)) (node (lf 130304812884139) (lf 7674611221371986198536) (lf 130304812884139) (lf 130304812884139)) (lf 1007643) (lf 3326251)) (node (node (lf 1946263563) (lf 13691125836) (lf 1946263563) (lf 1946263563)) (node (lf 134153036538034) (lf 936846584397053972) (lf 134153036538034) (lf 134153036538034)) (lf 15906676933) (lf 3342697)) (node (node (lf 31337759285257) (lf 116011094360078) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670170696942895236) (lf 1062952877293404198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130307430383788) (lf 13423370312)) (node (node (lf 125906229469349) (lf 127557509644336) (lf 125906229469349) (lf 125906229469349)) (lf 8707854107422429315212) (lf 14020088513050675347548) (lf 837761893560287260))) (node (node (node (lf 11074084997) (lf 13423181896) (lf 11074084997) (lf 11074084997)) (node (lf 16040583339) (lf 7674701293364533772296) (lf 16040583339) (lf 16040583339)) (lf 8389369933) (lf 3309887)) (node (node (lf 10671480971) (lf 102262098100282) (lf 10671480971) (lf 10671480971)) (node (lf 11585104749883086422042) (lf 103365502828586) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 16040911015) (lf 3252619)) (node (node (lf 3959660571) (lf 130856044576788) (lf 3959660571) (lf 3959660571)) (node (lf 57729796874249) (lf 130854501072944) (lf 57729796874249) (lf 57729796874249)) (lf 62129856716849) (lf 1597566)) (node (node (lf 1384489) (lf 129756532932664) (lf 1384489) (lf 1384489)) (lf 62127843434569) (lf 3285391) (lf 13825064988))) (node (node (node (lf 13356032135) (lf 12080513076) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 855760899175481356) (lf 1466419) (lf 1466419)) (lf 827459) (lf 3490121)) (node (node (lf 5436219401) (lf 8456732736) (lf 5436219401) (lf 5436219401)) (node (lf 35738356244511) (lf 936856485370658884) (lf 35738356244511) (lf 35738356244511)) (lf 15638241481) (lf 3473791)) (node (node (lf 10551960965571011592206) (lf 950373881590972452) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663051) (lf 129754989428792) (lf 1663051) (lf 1663051)) (lf 68727329415221) (lf 918828892184739864)) (node (node (lf 57727112224777) (lf 1062965523690389572) (lf 57727112224777) (lf 57727112224777)) (lf 1744981) (lf 3424537) (lf 109959484866588))) (node (node (node (lf 900812294652502150) (lf 12483166266) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31339638579237) (lf 97867272699924) (lf 31339638579237) (lf 31339638579237)) (lf 1990819) (lf 3539285)) (node (node (lf 46732801155093) (lf 116011094310920) (lf 46732801155093) (lf 46732801155093)) (node (lf 1630403) (lf 103365099323428) (lf 1630403) (lf 1630403)) (lf 16846282987) (lf 8321785884)) (node (node (lf 319523) (lf 116009885630506) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947084) (lf 8560226103384309628990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1684415537856004198) (lf 927825091357048856)) (node (node (lf 1342104577679573002) (lf 7010402333927667777544) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 974871) (lf 3178789) (lf 112160789856286))))))
set_option maxRecDepth 524288 in
private def p19219 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d641c8a1f030209d4354c02b074220e450d8a1f037e185c2dd860d11ca1aa22dec839143e06042de43a1874220e450f8bff175f021c5d74bff8056286c2598a4908c220e450f8181037e080c30b85bb0c1a06bc0278a01049228fc41c8a1f030200ac0df8461040618542db862f146602945148bfb85de0aba1d0ca1b09662924230802b146620e450f8181037e029451483a1008627e45d480870492080c51f861505de2f9e2db862f055d0e86231802b03ee126c41c8a1b143e06040df80a5030a06b451b8293145a280c1d080ed000a2f9a2dec20301121aa21d0c8391436287c0c0802b037e029423084630406185c30c85bb0b7a183431483a1035d2fde41c8a1f030209d610184ef04e92f9e1338bbf035d16d62da800c907300ac0df80a5145228cc5fb8bfb05de28dc51f82990526280c5258a2d01da153c0c18be71436099c31385bb0c1a20e40d84be797ce211c01581eb148a28a411d853d14912ff60bf84b303612fee5f3883c97f3033c4fc4ba993f22ea45144bf797ce029441a4bf582fe09925f8c4a10a3520e6259883897d705fc0d881af0966013c524824114012f962568be18a7a13425eac1830a9e0992190c2fd07260c82312c2f9091e0f841864381871e0e0421b402b805628da2f2c6c50c49171e2e385e4907308fc524481b848628022e4c05d081d170e17e832087df091451f402b8b86292c5148185120a280c519802b0086088c0d48bb70936290c52283e103c60fbc40d402b93f217245db8a430b86292c247802b14060f840528293145a153c5ea802b14060a4c51680ed0b86292c2a78183014a20e25edc0ed0a9e060c3278bab8b6e20e631282668b9300ac5018293145a03b42e18a4b0a9e060c0528217044a287c52384ef010e080c30c85bd0c52099a015c5c31496029451486a71486123c015849b0942291452385430b9227e41cd83791072085c0d38a1e8b93061402182230349069e27781810b9100ae2e18a4b0d4e290c24782f9030a069c0d58217044608940158a1f13f2291c5018181010e13bc1bc83e104060c3430a86c50c9d170e0c284a50b8628dc14c8217034d18ae36386228b8712940c2862b146e287c5f28a4709de170c0c0829904461a9c4fc8a43010e0de42458baa8b93021c1bc8baa814b0294519427597ca291a052c0a514960a3c50140a597d628b42e480a5056a09f40c2855304e92eae28986a10b6e185410146a984922802328c5c50d51172e362860a8b93060450f8be7030628b40c08be1143d029613e8bdb030a02942508be5034d029613e8bdb0d4e290c17c8185148e029452584890b9619445f38a1f175606ac015804313f2280c04383790b922f041024bab97b60294525865117ce287c2e58a47091209f43538a431452126c522854317562ebe4fc8223146d2eae0438379175e0812353c185008e129c0d54651948e09f40c28bb7034a290c0218bf113f1172e523827d1452061427584ef1492287c5f381a5008609045d540a5948e09f40c284a5034e06ac0158043008e27e45218a030b8602942778bf68b872fd452340a5948e122c1bc82f90a261a9435385bd0b8619442e5830d020602940438bf797ce287a5edcbdb145a2fae5f58a3297eb28a42a1858914892fce350851297e30e6c1bc88408c1f16f43074bef97be13bc30f869788ce171434b4bed808606b25f5c28114052ec65d88a1e97b72f6c5014be98a3213e427d843697b72f6c50f8be117cf085c51b4be184fa06145f0846b08da28dc1628279004208525f0c27d030a06b40088013176209e423b821497b709f45f08bdb14960a3c5194be197c228ca5f2c225146d2f8e5ee820113f213bc1138a4697c306fc514828f146e292c111822513f2291c04384ef040a18542db86990d422f840f58a450906150c289836f06f2290c5e6833509ad2f862c481f697bf13bc1004bdd810e07fa5edc1850aa612940d6801304ed2f663068bd78d8e185a5e1c2b7178628b25eac5b70d7615a2315c1a7053228da131c0ed04c516fe2df862a97a718945e8c6c50c5d2f3e51b8bad830a0a4c5d64bcd85fa011c253831c97970f7c1f08a4317930bf402384a7063d2f1e2578bc582fe06c25e1c293146d2f063628614977f18345dec6c70c4d2eee02481bc8743001c133439b874210941cd4bb98d7e19425dbc185008e129c0d44bb58d4a2ece35f860297630b1451b45c98b92193c052810306191a462de869108cd2ebe28986150d8a1a825d6c2c304e609d4009846d03592eae4fc8ba9819e2802474c44508ad147e114851d8a3a11ac28f48e58302013c0d948e38b9a238636c85f28133026447088e3077a2392470c3c90786238204cc3cb078e0f044744095812a026421b465d8d6e19725d3c3d7081d28560e681c114292da61e7836707612cd659a85470a8a2da259acb330a822cd25d2cb9f0a652e8e1698ba18b32165c2404b91972205dc0a48028973f140427f843689b31b3433c44d789b2116426b4b9d887a0f940aa8b9b8cf61b0c2f543f987fe0fe42d64b9986520d9c1e683b0876b0f4419483b4972f0ca41e883b0972b285c51081d114552e4e2d686e18bf61a3437042cd827e0aea165c2cd086a0b2a296c4ad09e214b25c8c117028e05da5c7c14b02e12e365248a470a7228a25c5c08f012610da5c4c17d0325) (ReplayFast.packedGroup 6 0x2e3e1478122971b0f6c21b4a4b80d6017a524cb8b0051291e07d8156948b0ff409145e380d6048a130c1390b1e0b940ab82610bc5290e0a380288d3b0f5c34e45fd8c9a17f22efc6c30bbd28de2c18581090128ce36686cb0b490b9e1738160855b0ab436b4a2d85d62e3a50fc2eb04a50fb61eb844907d9286e5ae828b1611284e1eb83ec87d30c3c1f44a0986be0e7a501c3d707d1280609f815693f313042ee490582720434139816081030434318407f80fe003c04045f38be61b64472c64305e520ee2b68573090120e607e85b987aa16e240dc5930b45178e22685f30dae178a2f4c4430bd1180e20983d50c051aa636c86d68cf703340aa45e985c617a233cc5ad0dae1b6432182f08ca70ca41ad463b8d9a1b2a318c44f05be05140b046238d9e18541f346178cfa1a3436985a28c2b1b0c33d460b889a163c13a85ad0d961b3436d460387ce04942fdc6790d9a17722f4c44d0b1e09d436586cd0bea1b6c2f1c16107fe16b22dcc3e70cf61b0c2f581568a3f044c09744d587ae15c45cf848089871a342fd44c18d9a17a21cac06301cd0b9e17885f3055b1b6432142758b1e168a139c1570be6098636c85e684a7044c5c741938076064a10ec449061e0faa0fec4c30982103a015c187098600aa042c68d0bc5017e40d80851452017c51f8009142628cc0ea82ef03fa17fc30086c50d8e18ec31882e7055a057408e817b141106c62f285fe810b28a402f8a3f016628b415b8a1f010a08e45008bf900be28fc0598a2d056e287c51b82b5043a0b62042c05f147e02cc51682b7143e28a40048a1302fa286c0e080851402090452484b30362182c36285ff04e628ca042ca290012284c50d81c1016628b402f8a3f146e0adc50f82b502fa02d40278253035e140c305860d0d8a1b1c2ff85b903fa098413a89f9006602140c9845f001909d60c48091043a0852139c0b3145a0024509827f038607f202fc05f0012284c51481d51465017e0598a2d0012284c0be805f143608dc1228243143e292450086170c321afc301827480bf02cc5168009142609cc1ca8a1f0012284c0fe81b30bfe2804362824900bd0e5611f8a4909662f1430586c50bfe02cc5168009142609d60fe827384fe28ca059c0b31436206c41d85ff0d8a18543058a330012284c51481d502fa2fac0d881af143e118413a40b3816628fc40d883b0bfe1b1430a8009142605f411b824504861aa450f40b3903620ec2ff86c50c2a00245098a2902fa02cc4fc80cf1402091c11c8a49143e13c441c40b3945228cc177881b0012284c0ea817d107617fc30086070d8a1b1c34586150c46194c12e88e5143e09cc500824714922e34278853d040628dc52280030b12292c28f836f072602cc501427389aa206c41d86070d16194c2ff86c50c2a062c0048a1302fa24140448a37040613bc5238229015e0dbc1ca8393148609cc05580211716155c13d42738012284c01d84d50316004c1398a03052a189452548e589aa062c11d8b8d09fa0244110821489ab13545d846278966189a26aca370012284c15a817d120a0b24163881b107617fc362861517ba2f7c4fc8a4709aa147a41dca330012284c51481d503f902ce3128a42815f02bc00880b283fb0024509817d03fa063a41cc087040520de0be81910c021b1c31882b2903728cc0048a130516280a354ca491402185e27886a88367013c0be86170366116423081910b7a1aa230bc17d0c16183436286c70bfe185c0c8845b0d511af602c840e8d530224101469d888a0fb2315c4e50b15189e0be81c30361171617c8379061916f65e085fe8b6f1a2c32944d587060e5421b43ef82fa02240ff86190d7e180c0cb42af8c0218ac12e41fd8012284c01b8a0280bf292425984f10b7900ae02f81bc801328dc015800903fa07ac5228a331072287c0c081bf145208941118a4713f213bc2a18087040618542db862104ba0bbc067881b147d00260fe8839143e061400484ef09e2291c52484a1055e06b4021824717510abe0048461146e0a4c26a8a2c814b171435e4009805607f40f58a45001212b45248a331072287c0c081bf145206140528245048e28fc5008ba905de02240218203035a185425085b7148e18842a1825c814b00ac0fe81eb148a00242568a4907de00ac5198839143e06040df80a514520bbc5e18201055e2f4430a4009946e189c14980091459189e5198a290c4e28fc17780a5106d135641c8a1f0302029414c8a03149603b42a78bab09a9189e0fe8a37175a28b401581eb148a02945148009048a292429e883a801300ac0fe81eb148a20e450f81810532280c525854f090a13542db86150d1e080c004846689ab00ac0fe81eb148a12140df80a50d321aec26a8569066a2f2a2ddc6bf0d390e860a7814d005107f641c8a1b143e060401581bf03ee126c1d081fd145a06c430685bb0c2e189c51b86a91072287c0c080a5030a280c076826708ca153c1018a4b010e0a645f689f88d5320e450f8baf17ed07f601581bf1466286c0fe8a3f014a28a41778839143e06041d081b117ce182a0fec1fd179d16f60c0860b0c2a06cc13ac005040507f61d088391436287c01581bf03fa09d44728a01146e2824161816d05d909d641c8a1f149213c40c0860d0b76185c5d7820283fb20e450f81810d522f8c13a81fd0b79)) (q (ReplayFast.packedGroup 6 0xf246444cad89a632ae3458608995310c41cb4173829605ca60fcc1f05750c260a3811702e105260a48308920b051c4824ca7807a02b25d7cbaf06fd180e07f8602994b081c1654ca3829a09da616c11918591d8e09c87629893143c6244ca1814611040ac4c498b261692342c6850da5180e21d860289730c9425c46178c2e0f9a25cc06b189112de25c84b7081d327e1d88249075d327625082270359326e1828c089827304c13a4c99840e0b4264bc207045532561078480992704fc2218158990b32141aa4c91827e0562647c5df172919ee0648b988bf7043409c841301fa10f42fd83e70cee19fc47085f10cf6057a646c0cf0a9502ae02180aa8cc31a443304c8b8c3e080a644c50f06fd321e2c7862297e313f45f84c858082170a641c301086d32062b2881a98ff12d424b848098fb127463dc4f70901138e271831106a9084e10982d081c702f40714c79817a057a3d3cbb90611195628787a68293195430440c1829203040b74c778a4e163c3548c4f0b5e02d416e817498eb04e40b04c738a0e0c0c1cf43a5874a057a638c331018e2da25eecbdd0a720dfa637c36b073d31b619483ae98d701bc08a812c9853130431d8c2898d3106c1bf4c6780de04540984c658b021562631c0450635318605e816298bf05dc062c0bf018a00a25f9c68917e53176276866498b70ea4069854a98b3102c0984c5789c2120262ac4a70b8504ce0898132874b0ff41d24c53833a00a2628c52707520e9c1fe841d02bd313e354866f0b1e149c2d583fb075131361818a0298971b040fc4c49821a02f409186718bbe19c22fdc5fb07cd29161a2834307c22912623c3fd024d31161bf866b0bd9310e27284e106393106028807a8d6f043405e86b6987f163c2d54c3d822e103a61dc41b0b55084610882d09873052c0bb46718bee19c435b4c378ab6284a61ac041063530ce06483b09863127428d4c2f86d210da616c117005130ae2c785ac98532f9c2d14c258a1e1522362c4e50d8a0d625f7c6cf0b452f6e263858a9777128c18e4b9d86ce0eba523c41d074928562438b88920b045c079429d801a1a1a059c0b300120a7241cc49906391b66221881a8bf717ec09146cd86c20e8a363c4e506b61b16204858a8aff0dec20d85a488cf15fc23346c180820faa35fc057081d0c5618a8a0289ab15ac26a46b788963092356c18117dd098622182608d57113c48246a3887a20e234fc28317b51a560c38bba8d270f545ce468d8886291a0c9c4930325171624585c484c7072c50a41af8306098a0b1c44f02c505fe0bf81ae84cf060c133426583060992134c18304d1080e0c0820283ff06040ff420583020812100c18104010c2617c830886170be4185430d85f20c320c8c17d0321065e0be8196874b112c1d243e787aa0f9a2d6c44d0b59057e227815e82cb113c0b245af889a16ba2d5c44d0b5516ce22685b28757112c1d543a988960ea21d1c44b07450e9e22583a6832b05f40ca418f82fa063a342c68d0d09175634685d48bdf1a342f7465f8d1a197a2ecc6bf0bb1180636386008d071b1c351466b8d6e19aa2e9c6b70ba5198e36686628cd31b3433446658db21a0a31ac6d90c69190632086648d1f1904356468b8c821a7a32ac6410ca90d9634583648aff1aac2bf46338d5618ca344c6c50d1116d636285b48aff1b042bf44678d26119a344c68f08cd1a1e34a846688431a2421046858d0e1082341c6830841198e342842086cb198c1b246618cc20d92332c66506c9309e25781b582fe06d20b0c44f02c10fa622483e88b6311342d84625807218920d6c185035906ae0c281aa86330bf418c431f85fa0c7a2acc3db0ab103ce1ee80f2835306140d441a5830a06920dec18703790fae1eb83ea86370bf418d431d85fa0c72199c2ff066508560c4821484f3062c13c427b831609ea13bc18b04ed30960af841d0749308e1b3839c98430a3c1488afe983f18dc2fa4c1d8696103a60dc09d0606141c1cd46238aca188a60cc44707a6115a60bc443140116e62b285b8982b1b4c336c68d0cd9188e1ea84430c45304e33e86d29823126c2734c0f8b1e110c2d146238b46040c31145b9888616e2606c367088e0f3c1cb425382f2094a365c6cd0d96168a3b1c44f021a0582361c43d01fa280232dc76301fa2142326c6c30cb50f961ea80fd14022e6c1f245f18c9a17c2605c43d01fa04844fc8a008daf1b6422686d70b5918a635f862898130f541f24c0789821912602c6af0a95174632d86c30ba1300e21e8bd098030c941a14bcb88822f2a2e0c10302ad16e608185b8801b003434585c0824b04340924bff86d610da5fcc0a310812ea62208ba88cfb1a3433e4bf78bb619be36c866e97d7211c1e183c910860d9c420412997d6152a090c12907e604825f6c179143d2fae35486ae97cf107c20b815697c704945efc5df0c8d0fa61eb83e897bb028c1de80e4843b0f5c10e46b58d6e1ad25d4c0a302b50e561ca8130972b104c5d441e79632079c5ca4bd181fa055a173c44f05cd2f3e31d86448d0311343404679889a19e25e5c0a302a92f0e1b38436972717bc34686d28d032e4c0b042ad855a0bca31bc6cd0c6d0f8e1ea830507c5100636c86810801192e326864a97631b7c339c6b70ce52ebe20e8158975b01ac0934bab84b60bd25d4c0fd0249) (ReplayFast.packedGroup 6 0x42420583b68bd32a241cf45718bd2322a18ac5710629203e664880e9893104462441bb830e06ea522c41514891a5e1e18c5a8307060c34b44f389de13ca6b8c3fb0b6535be2988b9c8a0b0da42824d6d852e154c2bb4cef828a1aa4470859519dd35ae17185271ac535a61528b2c8ceb02f433a83a69acf2a24020831f0946162a6b2c32b06a91b2e36586448daf1b5c3214d6391c21aa42d785b1083e33b26b0c4a50aed357e24e85769abb165c2cc8c571742160c2c54b8f8b1e1692538cb8f024d294e52980d914e11a261ee83db04ed159e3448566898716c41fd84c28a53149c294872d0539356e62b81f88d0f15742b08686948f19bc47080bd02ca058c1fe8a469ab304340b24c8387b2320a683c18b1a0d355e038813087670d9c1d94d5587ba0f6c13d4d5384b6211a67ac1b719e90e9633788e1083e106c1d24d51862e0faa628c0bd18a10f361b383cd18d92e362408ba11719353e1b080bd07492926203811514913536197840e84230e8410880289a9703f41f34d49893e170a6a3cc6b07d60c5c0144d419a820bc25ddc3eb1776284a6a2c2df05c61f4a6a1c2e30f8d350632284c117cd33261718cc89a7f04e41734d3d8ab61a7269dc1a1045534e61778ac69a6f062c0c482ca8cbb19746004a03893e127450146758cea17f40af4d358332081c16a822c8d7b2e4c2d240ff887603fa02ec05d0d7934ce02880289a630bcc603815899f704343bb414d829a33ea60fc2d510911aee1c48c628d131a2435d40e581ca058a075c0eb01da307a682c25b1a0934be12d82f2995f143c423445d84d211740cb4c61828a3182519ca330c8917ce16a8ca48b3f32bc056437b86f6185c2cf41618be6058220bc50f0886028c1e481590bda17c433586d5082d307e60f86309a5b164c68285a29a57096c05e8cf29a530f3c22b457f887e15fa693c25705e931160518c45194134961ff8164990b0ca41e8835691c70f441948c850ca5039647180e48c2f0c0c2ad8aa681ff03fc30b4d238b1e164c4614b5395fe2d4c1428aa29a2b07f40de4a9188d23452180c47d08f20c045484d21869e0d340fc8c55808e315218dc31b06322f34020849903f10b060c081830581347e0cc82a29a3b06140c4822a9a3706641154839869a20e268cc4a10355345e27e85189a2b11bc28c4d13836e07d2688c05100f1343e25686909a1b01ac44b4d0b80d621da684c72f0e6600a21dbc15f016a0eda683c185053504b6360812c99930b7c441480f99922c3c4074d05979e0bca329c3d10ca52dae56a845516d52cc6568845516c52b165988ac499fb33f45674cff85c60b9c20f8678882f105c2d24c6999fe2b6a20bc41718d1168628785a09a072b1c680c455167133fe22a8b70966311545984cfd88aa2d720d6c21508d606b217fc2ff07b2103a67dc26b19f304440794cf7880e04ba67ac11500c12c3e16f8b0e8a1b12642e143c58df21bd40144307878a1434183837a99e30a8c14d855304f532ce3828709005105ce175817299370b843e34c498872326a59ac475030e062423d853304992c3e1708808832307640c840b1966a02c2301c5650c05285e21f8c488c830a0c50b4639851e2c3a1b2c2fb06c917a617d8640832704e42f440438122010a0bec17d0325171601a85c48987149c65985ae85770aec31c863709861b6c6784cf38be6058a5c1c5b9083e188a5c0cb6b05de2d7230bc5650c2d2a9e2228a029523166c21b4a0d97022d1429c8b8284c7056c553827f1521071650681c504c62bb40eb8a1c99e30514677c2e50b5a33b61ff816098c30b9463041c5941a28ac57a81c5163130961e48c2499d711141f54c5789ba315a351c4130d4516a625a84ff090116862d084170b5133a6168827a99cf12741514321808a127c1904ce5831606241694ce38a0a12020d8c1b104d1338602a8078998b331430c4cdf8b7a2d5a66ec54f04d1336e0ec881899b30a642c54cd78b120a82663c49b03de00fc0d4468583da1a120ddc20b041206ec66381bc99ab092c25f853299a7082401441bb88e606ec0144cd1897606f2667c7fb112233361728874834f122c0d346858976169e02a81bc89eb13bc10144f389e613d434285a6999706e40f94cc985c60b843fc4cc7803e1202662c60f1789330e2a7862904cd2fd60268bf4998317fc5e08cbf89de2bea132c2b704c902260448202997701340da4cad89e2080a0c8c4870a7a12b465681908d2f09a4005869697f317fc2e5817e97eb12cc0da4bb58a2a12025c4c04f184d2d9e02880ca96af00cc0c74b0f85162c3a5aac48d16aa2ed42894b5580662e22580c45908c2144a57dc08704052a962a98276951f2a3c5528b01050a2d52577c03d19752a7e145828115dd2a3e5478a9f05162bea547c27f05022a3a57ec32f075d2a261a8849900820c7a071c3bd01c51386270858a942f153c5fa4a0f808212641a8831c81632d9c598854316c9010e10c80430161283650781d9039a07945064a0f941e077c0e38a16941f2a245074af7802602b2550cbf90f492a6e05180e89513074c574415b82b62a6c57e828f15112a6e146828b1541056e5ab8a9b05222bda0a9c1530832056a65ec045197702340564cb9847207d265bc091015932d602383ea9967106c1d14cb183721312657c04507d532760218c9c9913))) (q (q (ReplayFast.packedGroup 6 0x13040af80d102a9138e07083b901d6109622282bb82f6115a139c7c3027203ac3ba810d01b603540af85f509820554129c69d1159055621e80fd02a903862ad80eb0eea094c1dc80e100c601ac03488950d8e209a070c88d04a60ee469e88ad04e622cc2b0855d0f8603ac3ba80fd01c204842ee82bb11690386075877508261f0c07e88b505761774070812285771f0c0758775082603f421e84c109b218ec0a98c09171e027405183030a0e0e6c44f40e181d61dd4087810b07fe163c05a87c30e62173c36d8c2b0b560bbc07080a1013e0324453852b0a51094e69e88ad04a6217c2b288b284a709cc69e88ad04a6223405a88b3108e109443f82d505751096075877508261f0c07e843d1402302c2f385eb0bda1aa42ef85d30246039c45a83ff05de30aa15dc7c3115a03ac3ba80fd150605b422a8b8084a734f4456855b01d61dd4034882700d6225403184130f8603f421e84e50c56094c204830306b630241e9867f113e17c45d4425381d6094c3ba42738ab61a742ad87c301d61dd445683d5087a03f44468273084a111c459889f0146054c2f385eb0bda18543358c49112a2e5c453844b077a0d841bf859d0cca04fc43f8447113e10943e180eb0eea03f405181530bd618546248895172e229c1de82ba84e722b444680eb0eea104c3e180fd087a156c45a88b30aca217c271887f0d860b842f385eb09821aa42ef86150c8a30ac178857907fe09ca271c8b51166163c3e180eb0eea104c07e843d09c6227c05181530bd617c430a86d5181231242d2889506e632bc16a8511114e0aee15d82ab0a3e209a288c3d11555138e27188a716d2102c52a44e3916a22cc2c787c301d61dd420980fd087a144427182eb187204245ca85dd0982136431d81531812306c2d244e3829603ac3ba872f0e660aac413851f0782225431584050812160c2c084e309023574617451f81d61dd420987c301fa0bac61c840d0c5622540358109081a048c2c585e1098e1972288c45502e50aee07587750f8617ac2ef8b9502122952139c2ab1b2a209a129c06300d601a46c8889481d7094c45980eb10be223445a87c302f209ca129c253057622b2129c8b51166163c44687c3088603ac42f86230aca0fc40c9860b100a0b74170825310fd0aee45980eb10be223445a87c3057609ce139880485771f0c45a888d01d6217c45982bb05c209e45d886350c8a0b3417882810506305c147cb93181d09ce22182e302721b5c6108193106e033c147827302c50aee50f887e81d70aec45980eb0a3e201215dc4550a2103ae44687c314b221fc45a859505c204fc08e86d71842064c13082bb04aa03ac5d74a5994b222346a98255104e34d428388b50f8614441dc820705aa0664115838d113e19b44594a59911a22d43e18bed100a1b5c4594a5585d630e2288c88d116a1f0c2888179100a0b8c09c845314aa227c52c88e11ac6058c29080b5017a364a52cc7c30272223445a82e3089a190c36482f31166110c2c78193106e2e3c2ad809d019e141c509839d02c622b41af85fd07aa108252ac5110f8605e4402888d116a110405188b3106f04e417181590bce23843548c7507fe30aa288c88d0f8609f445a811d08ae23a42128447115a22cc44f80a315be225428883bd114e0eac5cb8329104e35e412a8a548a23028c56b8a5915a619b4057851104462b2455b8255106d2b7e19a8305078e29646318ade9b3b15d45094d9b896e139a6ccc27b05412e065c08b389b2f036417a4d9582460f9c035855b0c5622526c9c3b3114d364636288269b1f0e2465e4d878226361a002c4b309e200125d7c283175d3196088812e984b031411e8308949304445244c2185c604e42c7867907fe0b9a551caa318422d822e0c43d0b812f4e2408ba10ada09b46324baf85662f4c148466d8886028c5c786d30bde19b45d746cd8a4e0f0c2c78c250d5e0fee33786a90d9a0fec2d54d29888e34a2316c5770b1515a62ca814505ca0aea166c593059902962c982df028a064c1308443057633bc07582890522153c364862d171e029424485689b1b066462b81f29b1730bc2404d8981920ece1e783b29b0f05e40974d85854a349a6c1c00d0c3936061718d6311c935fe203813097771b045dd4d39814e02a40144ad595aa34e456741b188b611940d8819699c70f641ed842b085a338a56eca8315ba0a3c567408989de022218cc34d0631117630c8bb30c521172083c0ed020d0a462a78266832b12441488037032935f624381949af7070c0ca46138c26187c002c1b5000a080a6bcccbd15de0d5a6bbc2e30d552eb620a8bac828f051c0b74d4f8cde238409c8d4e820b03b40824bdd8a4e2f7265dc5cb0bca32ec23182669a3333140ff41a59a3208c40d241ab807e126c0d54d7587e60ff41a14c3b83922f1236bc58f05c604e40b082f307fe1b5a5eec66f0d520e9a5d8c4430c7634f440d42798d9234f436c421589fa13e416841ad8526085c162821504f200840d64b0395e22c0c0e68aea95172a2c1448b048b670f5c1ed85768757139403b8652874f0ea41d383fb187505960b2816307fa0ffc20e841f07562ec42d9467586c20ef405e8441014604e40af86750bea17e433485d317b935ce089817902e908560098011058a085c10a847704f1322e17182a705e1316e07e86aa876f) (ReplayFast.packedGroup 6 0x13c026891b11ee2a242fc8987121e0de431245f9807a0f641ee808d1a6517be49b811f11fd16d647a811f125916be498811f11f10f8e20883e2851b2a8c31c8a8d051a2aba2d6c4f117ea2f641014149807605222b3c443171d046e20a811a8a5701bc67a4529882616d225cc21b17e10a2614486ce88fb13dc3ba430d88260c3218ac449062911e62248d4688e70f0c628431b9a420c6a21dc43b1901106e1718ccc87ef11041fb841d08361af465043f78882028c1bf8c450cd6107c36885a4878f0b7c2f743a78ece03f43da4149892605240be41e7878e0f2c28941dd8d421a945e08bb309ea000c0cb41d3889235420e8c1d103a6079c0f181e11439074e0e88a191626079458d41d183a2074c0e581cd1469074e0e88a2103a62cca0e8c1c903a2073c51541c783ba071c58181c903a22bd20eec3a7107207540ee8b18874f2bac57481e315d9071e0e081c711590cce0278bf9031d029614280a485ff0cd4199411b878212e2040c08102361c743918017004e009400f8d0909861cfa0b2c3c302c9058e09c816282b70f0c1d3408181c2020431b872308f211cc299873f0a4e05e41e182ff0dd6056c37c426387ee0bd2040c71d0e7e020438c872308f211cc50f80e10a661cdc12d8017003e1b343908c1900f6149c50582630dd50fe621f888c87ef323c32343eb899e30021d4c2d50a510c0622483ea85ff115455842fd980e2eaa17bc443182e17c436a881a850f165417082838a4e0ab2131c06b0e3d022e05e85950786022a0adc0fd0e5503ae131815b05060a1c54540a585162b32040c0810e39022e2fe86e30bf219cc29382e51ae20ea2040c7370102046c39182b5002e009c012801f02a20f142218593028a0ad422583d906021cfc22380a506c21c82040c08105ee022c07586ec85ef0b8439f408b81021c8c045825b05e6190c1de86ee81171c8c0bc811305fe15e417e8017004e009400f873f0e6e0f146158443111a182c390855b18322a9c38f808b0e55046e00b8027004a007c659408181021c8a052c2e107f20fdc3314081823a0bdc0ae80810bfa1b8c34b80a50e8a1654463811a814b197405286370e810bde34b847d0e160bdc39f859508961b0c2f3843d07aa04fc3328363098219142f586150d5218d420982e10b5e0b042d682f10a5615ec153856688fb11f4385c6370e5511f600b8027004a007c1e2859308760f5423e82b508f2166c225813f0d8603f42f386a90cca0d843858593118e0ad41ec87210e7e111c17085af0602148441348c78af21cfc17085ac904f0bfc0b380e10e7e149c542470b8e16111c41346dd8556349a34bc017004e009400f83c48c6f0bf467540ff882603fa131c15b04c60a041428b04835707bc0d545b9882216e21b2c2df118d0c9e2528d6c81170f2c36d863b08761b7c35a86730dba193431b8595089a10441ea813f059a1b641608663142e169415e854f0ac20bec276808b0406186430e869106ca0c9c29584c90d2e3002472c52707f522d6171884a916703ec27148ad83862cca2b3c30d0b6a123c2b348a7854e34fa2edc5db0bc5227e2ca82ac912b10cc1cb44c3878622521dec6a90cde149c1e184c281c70ef4071489585c60592446c3bb0a1e163c5c7852707f61b220b2c527074e02f40b2466d8a1e0f24336487f98ee1b22156c2ad0b5d19d608686748bc710542f14671817a0f04192810d0ce22eb242fc187030a07ca423c9f90245046e00f802702360bfa41ccb1b03b22c4a413c025004e05446414805827216e23e1c43d18b51dd624a851a8e670a0c1484731871220e2397c2b504f51cb60768cba8d9f03b466e45c587c21a7c2e246c7866a01ea355c5bb0c311a4e323864d0bbe35d45d64681977604c2318c2e31ac50fde1fb83f50d010e9e2fe86e30bf219cc05e8527074d16c61d985210b610fe636d85f50b2a0fe4318465d887a03f416f86aa8c470b8c67788e48bdf05140b045e18a72150c4f345cf8272058417983ff0c86191435484c117ce16b22dac0fd1811167660a85a48a53066464b430d887a352a070c0e10f8603ac3ba830d115a10f42098d4b0d46185420f86cf0b4622ca186c30d04e6217a28fc615083e2fba186c30d0f8603ac3ba888d0a2303ec153851102a617ac26085df0c8a048406f82f48a23037406d84e385ea0ff65ef8120861b223407087c301d61dd445988b50886303c36986d50bde021432f867d0c96138c42f830d02a6055c50080a10146027c09d887f108e227c16a84470a22048415588270332147c44a84151a96048c45683fd0aea31341a0451f866a0f4c2728b0916de35f465584d68a23211c42f80eb0eea1cc4396806b00d2019444a88270b6a0f4c0cc85ff031e2c22271c0fb054e054c6cb8120861b03ac3ba87c301fa22b4139c4451b39038e0518d4f0b9a038a129c09f0b6a193c186415f8aea0fb20aac03d00f6006600c80ac81c303ac3ba825300d62254031815f01c220142ad8155113e05ec60c41558f8604e4075877501461a7445680fd08261a4c0aa83030bce32146a788a684a70384402855b04a61f0c09c80eb0eea043421e80fd0826048c2ed85dd11c2130426c8c7902aa2f2c60488a7013a227c1818367088e0f3c1cc415f8f860384402813901d61dd4086855b04e6138c45680fd0826048c2ed85dd11c2)) (q (ReplayFast.packedGroup 6 0x99c07689370532250217cc9cf053227ba0d3c1850ab60a7c11281a7005e331c49f8d7f08b2242a0d3c55b009d06560c2840512f606d42ad8195040a25e20cac1fb07ae12240ca85450a8625d44bb803512e60d345e44195810e13d430f865109de0f5c0d3400b8362021c13e8cad0c3218a4307800b05f224b40ca81b4834f069c28981ed12e50be60e48bfc8017021c656861d0a42060c15b800b0346068417c84bb08fa252406e845513910be60c2808703f6060404e842f08560f6c1ec83d707ba12046718515044a352449b89c5138e00c407682f9001a01242fe80288017002c0438cad0c3a186427881fb10322edc0f181e108ba331c47f89030532019c486445d810e060449d89cb13ba00c4076829908ba27a2005c1eb03d2002c14c82568017021c656861909e2060400580d91219002e314854f0e66002c076893b090a343a22ec54f05f2123c006869109561a52144c9c5048a273a134c183056e26dc12289c08363060c15b82b5036226da102c02f0b1506c64a382ed02da033c48e4183810e060c0d88957126a26d414c8289138506c60c1808704fa00cc0d880ed126906c60d8845d040909960c3842f08560f641ee84bf048e06f404d8c528307021c13e81830b5e06ba0c1c27d010e060c13485ff09ce24dc49582990b5e25042a7827d0c8209944968245127109a65e081fe8307060c043827d127e273c07685b512ca139c2ff8bc10bca081423282688b6b021c14c89ef05130a242d7c5bf0c3607fa273c03303aa063a0dac96f12fa0a644a84183810e32b430c86291766187c278827d036a24dc273893b03c612b45ab892b05322504242854f0305139e314827d0b122f544a041b5810e32b430c862904fa06ba033c1b5006a26541eb8407026224c42d783e10ee5013604e8423060610ac1cf83d707c21d84426811f06f226fa01ac1b50606027421583d7084600d41cf80d912120de4033890906f20274000808704620a4c477804d11f50dd604e8423060610ac1cf83d712120de4033c84d07c223ba01ac001036a021c0c283d7080e00bc01a81bf03d60664033837507c204c43b0811f0b6a242c2598cc519590dd60f581bf0002021c49f88ef0b5a24b2033c8fd138216b44b64035836a06140178001006a019c12bc0d911fd019e112893511de078440c4035806a0be404383d7080e0f840988257052608943b0881900ce0aac41e4067830223f44d189c100ce03b46c18cac84af101c09883d7136a23fc2f781e10eb106d6000818503de095c273802f0b8a181c1b7837513920d4c54881b48c0f021c312864f178232b44e745fd8486026a2e2c257126d16de067891489cf095c663809d0461124e5e084f484af07bc6638303013a10ac1eb8423052608941cf868504ae268c4d7893312d6264c1bc83e1039220c212bc685013a108c181842b073e07bc12b83e1126a24c449e8379125a07244114257813a108c181842b073e07bc000808707ae124c41888cd009a24c449e8257034d124e0f783d706ea0de44d089e3137e0d4c249897903922092249c1ef093612ec273404d8c4a193c34f8bc109ea26fa000c3d70002254c4c2804d0926331c0d58a890446089414c8293130e243c4c68991130624bc2e28980892700044a98985009e0f6c1eb84a5053215da026c04d130511f62028cd8809b23dc026800112a623dc4c28407044624bc0988459823e1d72185c24519c507b61b78c5480ff0cd403f41b5892a139a017c4b5005d00060008982832b153c0768266800300044c2402f87b60f6424a8c7a8003250c4bf847d005e24bc01b800112d2061c2fc803d00aa07540ca83d7031e182434581b50616262c0f68a89103201f44c3822906a605244c6837313110c2e48d81d50616035c4c4430b8bfa26342a184d6836b24bc01b819503aa063c304868b0ca200044b48055007a0cd403e81ed1316121c31c865d130d00be23e897f07ae23dc017898b036a0cd419e833f130e1aec4c441b5832a00044b48191092500be47b802f03aa06540008969031e181c2db845901a6246c0da8187125e12ec2fe898d091a363c123898719c60c2c24b83e11321116622c892e8927263c12380d31235116647b802f032a07540c786090ca200044b483d7080e047c0988459130e124c19d898901a6246c123898f0bfa263429c84eb0a260c143c345fd84520e34057447d92fe07540008969121e11f42fe84bb121e06341eb81ed151220644c3822f092a139c19a835302920dd44c4447d921e25fc0ea898b0c1611f44c3866b0292197619c865c8cd70dd432ec455131111f6000896900aa121c4878033032a07540c786090d1619440c3842f08560f641ee80410052026c23e863980820f5c61a831f06de127c4c6854316021342305c97f121e17f606c88f688fb0cd40c88247131d11660228731036b037c4c4404f880a162a026c90f01b225fa000c0010922121c4c8858913150006000860d0c0206546bd8037125d00060ca81c307ae013c2f285ff0002309c0da898b08b235ec01d802f130e2a2447b400183860f5c000804d1af635f447b849313162a244c3419584fa09fc3448980809f070c5e289850386118c027898104ce001c0bf404f895e262c313898f03860f6c1ee818b04f609dc14a82d5125e264423e8195131a181c2db817f07ae) (q (ReplayFast.packedGroup 6 0xcc121802f04fa01244ab891d03820cca024c02f000e000411d896c806b335c1324033800e00040c48503006600bc13e83db126a26f44da81ad0532090411d89a3138624744b680ed039a2e245df829080670f6c1ec84b509361202017c02f000e00040198217047608fc01a817f12e100d600380010a0600bc019821707b60a64202818907b2072440c819f090212d42c54033800e000412080cf123d00be003800103120274019802f054608d40d384ab097e09f401a84e712b100d62ff85cb187625ba017c03307b60f7416a8d99000e00040198241043e140c0c4827d005e00d40e3800b00020624281802f0482139c304868b019e24644938925091a150c25784d0806b001c11d80008067001c0008503031200d40248033054101261628d54806b001c000850303120a8c019c23b04ca00be1ed83d918fd001e003818b006a021c25f8033005e012415181a704fa25640c089cc809300d404384bf005e019c003818b03f602741ed83d9052e01240cb4087813a00bc0338007031600d40fd8405010e0a5c0cb82050461065e49b84050b160f5c2038cc70f5204c432d4087813a00bc0fd82a304561624132402f80ce00cc003818b006a09f41ed83dd0526065c101822f04ca00bc0d9808684cb07cc0e38818845f0f6c1ee826484070f6c1ee8266833b0b5441e4197832e0bbc067819d09ce0754157419d848e245a0cbc0cf0405019e003803500ce06740cb4203848e080c490419d852a10140c58204832f09f4003803300ce0a4c0fd809d045e080c043817f85de20f2043c08712b627640bf84e6830333042734067813a00cc01a81fb04fa019c151822b12b2139c2ff8bc1197e273427b8c3080cf001c14b819d03f610144e8818100ce271a0c0c3d718aa2f241c3834d139a150c4e54033800e00cc4da829312ad00ce0c0803304b620f20c0c18d000e062c01a81fb013a1014115822f052a0812019c19d000e062c01a83db07ba00cc0c08295126a26fc01789bd04ca0f5c4288cdb03620e1c18d4181800e00d40fd827d085e10b40c0861917662d5c0e08d5505a209144b74181800e021c1ed83dd030100ce019808704fa12340bf8196833b001c0fd809d04fa10ac211809b052606741ce822f056e09a40c189bb051226fa15bc423013a10ac1ce896312be0ddc144c545109d09a627385ff178232fc06e89e2848700cc018892a833b001c04d8295031600d42028204830726fc1bb89ba813703744e44007800e026a0bfc4930bfd026e4a280dd08aa26aa033c0670b1500d600380870136067401a8293136225ac0bf89a2806b001c4d2819d01360a5c04381fb07ae25bc4e789d1136a07240c185ad139623fc01a8a89138d06c64e183e11371067604d827d000e067404389b112d6255465681c119bd0676043827d033a25944ab895102ff32b4259817e833b00cc0ce85ff09ce090c0c7419d810e0f6c1ee8bc103031cbc0ff409b800e021c13e809b126e24cc49f8935052632b40d8892a8137001c0c0808704fa026c0ce8289052a27bc4e1826912cd0a2604389cf136a2564134ccad036316f4273419d852e0a4c4e8409b800e06040c381fb07b60f641eb819d01360a4c4e584bb03d6126c01a8ce30902271c62a8515176d026e003819d0ab600c40c0808704fa0a8c0d88cad0c322ecc134809b12ad09a6101827d07b60f74273895b04cf0bbc41e826585aa09ea101c3db07ba06ce161827a8363061c04383db07b227044b289e709ce12ec2ff8bc1040613a42778481092a27aa0cec55b080a2f6a0c1c485139e26d465686ab0305060604381fb04fa26c44d28cad0c322ecc2dd89a309ce255414c89b3033a26b425684850301067614c89b3030e12ec0f5849b006a338c4d48225176d060e256818183c62f8204dc491032d01260d18c7b0461001e0248007031a097c043827d126a0a8427385ff0b962f04656893f033a24b40c384bf034e13d449e4049800e00cc043818104fa03b404d8183195a186430e8bb3031e065c0df81d90382117c006804912da33444de41838136001c0c181b113820adc0d989b7049224720d9c1b3048707044b641b384fa06cc4b641b184d2026e003818d03060adc12f808704fa0f6c1ec81d509ce0a842ff86090b962f043458cad0136061c27a820309d2116c23081b1048a253c4f5849d090212ec4f384d10a8e11544f241b1830e276c4ec84bf034f0f6c1ec8c7c8137021c656820308c230ec4bd8971019e092448c400784fa06c4003892b01da026c4a882b90b7e099c232846315f605fe5ec8c3a8137001c0c182b712b6090c005c0cf122d001e0c182b70016001c144800b000e060c15b827d0532026c0bf81fb013a099402a8245019a24020bfc2b5010e24fc4f780ed02fe080c0caccc30c3105fe27789eb044a0b6204dc00b000e060c15b809b048e090c4ed409b856e24a41228920800f06c4005827d032a07240d3809b057216fc148800701da05fc49e860d17ae32fa15cc6110c36067661d846115f5026e0d381c9030a060c15b82b903f6027413e842f08560f641eb83dd08060be422e8299138a08c43d28819108a1a8c0ce82490eba026c295802888bb25044f680ed197e1864314860f04ce118c61d41a7830a097c13e83db07b212840d382f909ee12042558c3b0c1a2ef45eb8afb08ca) (ReplayFast.packedGroup 6 0x4340ab855b0aba158439e87390bce17ac2f685f10bbe185435a86d5024a048c294817f05de0aac031830310561b1444c833706760cf4200854b0962119a083c565020d08f628b8bb483cf096c07041dd84fa097c15f8a7d150e08f40ee81e70291099e15287f082b310f41ef8159013a17a409842659392272c2a089cc84af0f2c073425398ae36342c581b91075090e1818528847f29f411ec455153106be1e58086803306bc649400f801e0062117c04901c1087e69a819919ce146210dc50f07920fda045c08b18c105d629d8b3a818b0c240628174842f109c2188398840b02a469d41fb8a2a082c1184121881630e2085c389046903e6285829c810f2eac32485d30c8e177c12d806b03f62eb409080e9010e1334085810f01f2094a017c6e1005d080e08682e30b1e322c2af8563054e190c32286470cf20b9c47086310c76177c1f8857d0282050c6ac8b8f14e20494275804b005a0a720fdc06b0d260bd20f6ccb5189507ae293858f087e143c1b083fb0cce1b241bd413382f204ca0e5c4471785070607d885c836b10e41f141b3965a2a5c1408b2a82a3032404040f181e205420d8c1b103662a541428b2883670a2c13f8a9283632bc454f8a86835f33bc2f341ad81be034c52941a9888e115a0d3c02115ed065e357854883232d6c583828b155106365ad8b0704fe2d620c1c1151aad06061368558805f0b8c615857b0afa0fd42c7844d088604e40c9802f106e17d431d86630ace13b4244837117e500be09c802e809b0f24287804c82ff164462e85a482e3110c1e480a30a1e0134650411f880a2e7c51b4107888630a2076cbc90545025e5cd8c48810f105432685df188e0d02033c4491845013620e841f0b3a0dfa024c13f082d00d6089817902e100ce3658baa8063110c2c684270c7630dc2d1402f85c633b4615400b8f4a002c424884b01c21fcc12d86d6801705e450f82d91aa62b1a003c03508aa00bc019827d0062090c005818f000e00043048651010e06241ec83dd01b216dc478894d129e025c028848d00520124020894a806b001c0008035047a03740678922806b021c13e80330062090c005818f0c121a2c328802f07ae00d44ec89db01da1234275853916aa0dbc1bb89d5009a2f944eb4035806a00bc043827d006600c4121800b031e182432886050c662fec0838067137e2704275853916aa028c3cf82e10f45041e410806787ae26fc4e0848d09d6012429c8b5513720dbc18d8182806b019c13e80330062090c005818f0bfe17940038001058a0b5441e82b504fa10bc2038035047205dc08388b50fe5041e49c81af134d03b64ec89db13a61234024408780ce00cc0038001080a13f410f88191862138428d4067810e00cc018800700020f7403381b919e2081c40c4087810e00bc2018405098a019e0188067000e000427e818907b20f6c6738480810f00c42c482a280cf00cc005802f00ce2734043810701da0de44e3410787ae03b41b78377009a2722076cb5509d6273a043c539139d019e4e680330062027411a827d0486002c0c786090ca200bc0038001019e09f42f0848d10320f5c4e789cb123e13ac024819116aa271c19a836f186a32e2026c4990631002e018802f009a258401980070002002c4ac89650a7a12b41eb821f12c6120c2758be10d361a0c024851312ba0dbc1bb80d912be23cc1a78c34801700cc018804d000e000440c800b047207ca026c031009a00bc4b289630a7225642c4896700ce00cc0038001054203b4162808705b103b649583d7080e20cc07e83e10eb625745448130810f001c000818907b60f641058c5680cf00c4026802f12ca258c29c892b07ae1fac2c4896707c22574544895711e635fc08f874e809b00c4003800112b2125427e821f0a3500c6076804d006200cc01780070002100c2028067010d03b60268031006600bc00380011032086c043c3d7139a273c4e585e109d612b424184d10d361a0c024851303da271a033ccb100cd013623e80318066001c000809d04fa10ac1ed8407084603b4043839f009a085c0d68299198e04c4018810701b223ba083c107120611644dc410787ae0de4426875f07c206c408f890c8063101c098809d010e0f5c49e890913be26bc4f689bf00620f8408f81070eb2175c0f5872d12f1013604e842301da10ac043839f00660f5c12b81ef139a24dc4e3837910620f842c489d0806700cc0e081c912ae00cc0e681cb0392001c00088fd136a085c66389bc80670134019809d08560f5c211817f030231545e48087073a25dc1a781e511e90606019817f12f201340c6892d005e25ec4b9848b06f201243528bb90c4a06d20bfc04d01db001c25c8000809b00cc4a881d512d9012629c84eb06f2144a019c007000200cc024804d03aa075c34288fc809b08e40054049806601240ea81d9137901264b081e312ad00ce0df80490b4e001c000804900ce06fc076803311fe243410b8bb706ea240a019c0ed000e00040248067006606fc20381e1136a085c5db89c3026201344dc40ed853223fc0f089b4810f10ac1eb842318aa2f241a6839c80cf06241ed83d909fa12842404049897601240f081e51379012625d8049120e078c47e404988d206fc003800103120f641ee803f00aa334c0d44033800e000411c80cf122500be00380010482))))) (q (q (q (ReplayFast.packedGroup 6 0x191403584c111ce054c0ca80a311d5040e08180e1088601344514103843a0dbc08181970206038412d84e300d622620cbc0fb0e2e1c5443881af10dd06561e9830f07d215ac2c48d6502f9021616a814b05d60a2410385f30b1a10c413585a50276141c042418382be21e20acc2a701f605620bec3d7062a11245d08d8a82e3160c51b8ba1185d047e08f8ba5097a103a0b1cbc30b322e8451b8d4c809b028c026841682b3350409bc67905e20ffc1f88be2824b0f5c5018be8821f002c4584107830e06241254103854e218a05bc303016d00be17188370dae033c12d802f02c5030e3548c2a816f0d7c1cb40978146025c0a9409f854e0bd2024c4bd174900360d082a280170384005800d087a0f5412d8881027e22dc22682e10b2a227c69882f30a46149c051809f0c8618d43328571057900360058049016e096c36b800d1b0e1fe205bc66d04b6163c226843d07aa04fc170889f1a5a34c417985230a4a149c2ae8561013e190c31a866505820bec330400d84b619b43b4887901fa05fc092881f001a02dc53e400d8db600342048579187e148429380ed10f500362ee86590ab618ac2c588771a16003205bc0fd087a130426c863b02a614a42b3809d0606141c22a839a8093002c024825b087a203c17986430c8a18d4260863b020e220c09f85931a5a0b3415e8a011922169407b809f032a13d2024cd8700920b5c142810e80930124415877901fa05fa024c25b087a06fc4418779027e164c02480fd0826049436183e50ab615842f385f1109618d436a81990b4a14240ee82a0801b0f2c2638a4480170384005800d116e02dc5f6825b100e218417181030b9d02de006800b116e2fb40a6825b087a02dc40387350e6e20a409c82e30986212445482d5040e030c45080a30792039405a8137112e2e5c1da83d106be0db429085310c6220ec2f3866716962f2c1f0837c826f0f24208806d099e0c1454d85d10689030e26188a90e6e1cd463880c3098622a412d8b990766225c29083cb099e18c460240b784fa096c08e82b5037e201c09c82e3098622a41d588970796212416a8207033208ac562809d0566039431780b7178207fc55e8455164504a61e18527077a065a076c3cf1739002e070800d02e2002c5f6825b0dae163c21e87f50aca321c083803307e2104436d82a50b561ff43f88527043d002e5f6814d04b61b5c33682b50ffe1c1c0be87f100160b5410380ed0c8a1ac436d82f305ba17cc136813710020f0c29381290a92152c61f8abf0a16132c2bd86ac826f111c3848705079e0d9c6388137184608f42988afc826f02a40538cb282530f0c29385490a9630fc28584cb0af60562076c58f04b61b5c33687ff0fe21c1c1ef84c10c76303c2b3855b0aba158428380ed100204dc1e18527157e1ab42be84cb025216aa076c447079e0d9c61183970152029c659818301d904de28387f10e0e20041e1852719fa090c09b85790b561b7c35a854b099605663568455164904de223858b08aa27245b984b7174a14cc280813702b1090e20681150256162c151845519a200240e78b1c82fb096c119817d001508ce1e583c30ffa087e1d5880082e300340b88bed101204e44318805020e16e41f985f50c8a226463c8d8511560eac4154171801a053412d873b0e7e002c16a8207043e340c1e583c91132228c5cc81830187030c0b8421f84b622ac1e18d0282e308140144125887a0492006c0e1001a1ddc00688b701fa096c21e8d770e6a1cdc40382eb029621240bf8829043e0b5469a80a102e1087e43082158a2208fa050c5f31a6a02841368583047905fe155806907fa2eaa050c5f304da094a006c0e10142096c36b866d001a1d543b780650eba05f43b28103047d05f616a8d028277029c0548c2d18bd01961e583c30eda19ec3b8400d84b61b5c2c7843d01fa104c07f817f0ab60194006813b0fea1fc416a8d1e8277003412d80fd00ca163c07f866d02960bac09d885910460b5469a8171842a05c2006c25b0dae00343f9417185aa087a09dc58f01fe03f412d813b047e04f61e583c310ae19ec42d413b85aa03f4087c25b152d02162238233073e0e741e98bc8801b19b4420825b021e00341558818801b05c421e80fd082605fc2ad858f02fa00345c786c90da61aa4042813c801b1c3c38880fd087a141c284813b001a090a0bec5e70bd61aa42ef813d827a16aa0b8c5210a4e3624421413d8af20ffc31585e3107d04ee223815702a6107404e839f07360d9c5f583d308aa210c41f8a2d0a4e0c9408483a317ee178a006c41301fa10f433b867f0d520034343857d0a4a30fa087c2eb04c6043c084852718720324421410f85ea098c32183ff0d5230fa050c43d04b6043c05082f30c8a130426c863b02e2041c43187791096228c16a80fd0a52111c5f381530606169404e8507073e10c414441258d46147c18640a18142043e3bc8125101102860ae825b056a10f43bc873d0e720ba407e84130c7a18fc5d9800d02fa0196155806909c500362e385f102ae054c09e813b014200340878065024505f62098b8310c6096c21e867f0a5220ac425817d05aa066457941078206041a129c2d51a6a0854129428982960bac64c428582060e9a134c6451a5d07c60c3818503e105fe60983e6824b04e4227843d07aa03f420985fb0f86) (ReplayFast.packedGroup 6 0x24da002cbc1000907960698a0683b3076450881e5161507660ec81d7147107b619a831c83d712bc269868b0c25077625a81ef1821074e1018275179e322a0e5c03d1a2107063dc8c9b0f6d06be31187e8832735143e482e50fb9060621f8b8e82ff06040bf836511b905ce0b988de82c7058c46882df11890606409881705c220320bfc2e305ca22fa0b9c2e505c623020b1c2e305ca22e20adc7a90caa212205bc3d5020202dc210415987aa110c2f385eb0be2199430a86d506be040463985a4823f002c40588bf118222ec09c813c81db002c41040c390ce0c14432408b917a022c469408387ae020a03dc07b023e002c4478159001603b420d887501860546677827881db04e4005871b0e3a223c0708443009a221c09e888901da222c2b2828f0b8103b663883cf088e0f5c0e9831501da0e840b18ba1081635ba09ec15b0a4e31e423983ff0ce61b7c61f412d974204f2060c25901c1025e07e809680f703040bf807b023f002c42a407b80f6002c44781590b1e03fc08cc00b111501ee03d816e81f70eec0f5407b8886002c03d80e101930134443407b82b2038403d8d3d01f6002c17b887480f70c5410e81210016221407d800b11120f2c035814b023a149c03d845502e628b405a8109189e176a03dc637088a0f5c5588ba500be11d4360811f023201ea062c00b10e903060c0800b02fa05fc089817902b205bc06080c505ba35cc01a80c90852115c07083b910aa002c096888b111221fc21d412d801622f445d856518ee1b2460740c580162154061c00b10ea030c44540c1830605e40898445018204b416e8d7302a203120c1c00b0e3505be005888e818303840bc88e90772044c222812d07ae002c43a82790e3a1c6c3548c77185622242bc80c90182103c0b78331148506060be8bed02ff002c3fd40c3990e10ec1f880c30d9105f6005876a82b3002c448415394460334536413d992a0b42087c0b502e5040e2cb8180820310f429440f99a6e084207ac1f11ab503960c48c24814302f407240839716167a032c14f06d62e32019c2071a360e4c69a403184d62412017c6170b41002e01780650016028407080310272111445b82e304b636040b082f319e61484293810907fe190c05a88a90d520ed42d886808063110c09c84451b3a0f5c12d804d0dae1cfc431873b114600cc69582f31a6222ac322809d079e0d9c5d880310732220c18b80ec8067110c026825b0dae228c18a873b0e7e04e422283d7199200cc455836718e2074c07683a1174200c40b185310bea0eda019c2df1992110c026825b0dae228c39d873f0272113c22283c31096081c34e855b0ad61624019882b01f207b422a83d301ea04bc5658abd11322aec08884c91a32020c23c4033817a0f0c22182a51b0a00cc1d2864281f3081c22281bf1646266c0f68b4509e6080430c860f01ea2f1c58b40f5837206dc1d0817c81db31c41d081ca8143038440384451b3a1fd440484430b1e096c02687ff0d3a156c13a80330d921b4c36886d504ce1aa42ea86b50c9608cc1798b0f101e03b405080f481db096c290852710020ecc07680b508160e5207ac58f0e0e16ac2a4857d0af61fcc28586ad040e2c8a050c58f0e0e11541e788010a4e16ac2a4857d0af61fcc28586ad040e2af2005c02f001603e407080f519f622dc43080a10eed03d609c869d0ab6064c43180f50ef1021e12d86228017038403280f9005e002c21283b9100e1c1c38187550fea110c153804d010e1ffc10e87fc81f309cc017c0650016200c45787250e5222c4221802e81eb0a9c17e868c8177043415382e681730b2c65182d081430b8c45340659b0e002c03280a1017222dc440877705c209cc0ac886081730284005806501721de43b482e1176219140f382f28173019405c80e104b619b405d818305ae214c2888d0281770b845d88268817309cc4418bb10c8a0384431809f84b6027a050c00b115e0284064800b00ca043c2c7808510fa038444e82e104b60ecc29082ac8143002c032810f0b1e21f407088a505c2096c141408588860134070406597da021403282730c6e1ddc05088a101c2218405180fb054e0bf40a940a182961cd40708861032a096c1538d0d116501960818085014209cc37380e10cda1dbc0a58637032a096c3b286e90dca1db4032869d0ab615ac607817d0d921b4425586b5047e03d408080b90ee203241978b6881731aa43378527064a313c1d18c3f0a9202ec05c83630af603e2050c103010a038412d866d04e6028407d8ceb0d3a216409e8303061e156c42b8c0f00d61054369865f0baa0d040738323064a02d45b4885a8143040c04280e10cda09cc2c78443014221641538d3d006502860bf82eb088618dc222814b0d3a156c2b58033054e1c4c40e8835032a05f410381b909ba02840f68c4103ed065e1e58a4a814318dc222824b04a2284c0dc84d4810b2fb40818085113a22bc33680e0810b22bc0cb80e10cf602143b9825b10ba03ec10a40858102110c0a587730e4e0bac422808501421b54412864b0db9065e0cb8121879e0d9c17580c902420ec20cbc0e1032e224c3b9806b0382096c27182a710b9065e040836f02961dcc39287270e52224c1e5808705d60aac41280a11089040e5f68779116209cc31b814b02061d0c476887304b603ec15382f51166)) (q (ReplayFast.packedGroup 6 0x2d612d800b05c604dc1794067843a002c093817900ce074c3cc4067843a002c026806300ce1fbc12d80bd05c6360417987e70a4219241e683b30ba61f7c05a825680cf0134093817908aa111c00c82db043a002c031825b01ce0d9c07b806700ee2e5c1e683510d4e091c29081c71b021e8a033c447024e115400c82db009a018c10e82d702f2039c1b380f704b608a403381b1058e0b2421b840507ae359a033c223044a019a114c00b02421ed2073c0bd0016039a05ec3c30179049e223801905ae0874005804d00c634a422b83b917da049c3cc80bd0fcd049e09381d384b6002c07f879a824f018c0ae844708ae0ee4694800b017a039e09087e8817b096c05e80e70b9a074c093421d803206d603d87b882ff002c3cd878d050e1e5200cc0190496223c00cc01902e503a6192825b05e6190c32286470c9219bc31d864d0ba616941a08c0101d2141c1818535013a28241d1417384d6224200cc27300320b540abc2691079006613e801902ad058e31182f3179e06d207bc39704520e6200cc179052a1ee40bc8295199e058c176811d01ee2cc43fd801901ba2cba0abcd8702b2055c14a829082af058c694815682c70a5443a415984da1fea0abc145027a0a54444409f8ef61e143c1875719de1df43648140809b058c03d809f033a013416c809f053a038403d8273013e056422a845310ea055c448888b0b2a113405b888e82b305641dc83c908ae111c0ab88b882b321d40848157911e08bc4434109983234a4445813f087a03f40ab85e70bd6177c448888f110a22242f1810918ed013604f87b9009a01ea0a8c7dd0f92064c67781650d921f5c0a08d290fa901360b1804d02dd047e09c88df02e623040b28cef11aa179c69482a0809b027c3fd809f033a013408e817b013e022c45f817f05322372045c21b02a23064694808b023e230a045c139043a04340ac82730116236a0acc41301fa211c60b404d852601342298159013e20f444882d51b3a09f407bc7fb056221d4445862f04c215a467785e501ee1b243998c0e809b0a4c04f80e1088604d43c28757009a04e43be813d1a521dfa152c59b070105660b1815900f50a8665088ce82b30564149c09f111d05660b18293013e05641508d29053a06741768891023e2b4417287fa8543027c22a829d033a0bb444887fb10ea106c00c8b6301b628c214ec1330ed5087603588cb027a23220acc29302b2027c60c888500d628120acc09f107a058c0708293013e224404f82d51a4611540ac81971109056616a8447043a222c2268875016f04fc22180fd182e02dc114815882c7027c3dc40b7816e2f420a8c8d102c622e43e1815111390a660a887c311b10a4e070809f05231ee422180c883ff002c3dd41df80161eb20dac793142e1e3205dc00b0f5a1e2c37b86f301750656005879b0ea605ec1538c191a521f8433887e8813f09ac12581b501c2027c090c25b01ff03fc2c7800b05260ab4179878b0a42190c1d988e10d5202d46928c2a81ff002c0ef409f81c2092c14882d7036a02060a5800b024207fc040858f0016027c3d686f50f7e190c32382a701fe149c35485df0f8216ac0ca83ff175a1eea148c26b051e092c0da829101c20a5612d800b0f16188c3db42938b1e002c15685270f7d0a46147858f01c2002c142c1c10016096c15685210a4e36243df402f8c7600bc14241b580161f1c07081b504960a0c147c2d504d10a0e00581c1001634bc09bc645026e1ef20dac24b05ae03840da8219049603840a1c27502860a1436a864b013d050e12580e104ea050c322809f8016027c3d641b580160a0c13a850f050a1b4c36886d50cfa1ad432582790f361e243cb83f904b60f242b287950a9a06d426386530f210a1600581410b421ed42b287ec8507002c13a878b0286191413ccd2f03a7002c6a14143879200be287863b005e050a0c0c00b0ea605041718d0482c3002c08e817b03a6143c141810d04f20a9c0b081810c061fb20c0c8e907720602141c00b0f361e240a082a7179e2eaa0c0c50f04f20a9c12d818084f3002c0b087b483030bd4322818119d5074e00587e50dfa1bec3c980bb0f6105862c7825b05c604340b08d2f083228ca0c0c303028719a431d857e81770b8c05d41418a1e060209bc50f0c76060205dc1d3083202ea093c3c3148d012e1e18bdc805b0b8c086800b0e021bfc67f82e705e20fc42bd857d0832107420f81410286190c3228647026e23846b586310cd2177c6ac87e70a42148c09380b5009600b41da83b3053a1f7c18387e284eb002c3de426f821a0f1a05bc5eb0be2185405b426d80161e2a135c00b0f8d09a600587a484cf002c3a3426381ae03744f8425381b62932125c00b0f89086600581ff97da1d1a0efc2e30f1503ce13780f283b3341c41d414783be07640ff4117822e051a0efc1df149d07fe53680d11671077e52e80d714c5076606e80cf14e5001e003899682a707645798a2303be2cea055c1ff02a502460488219015507960f28ac68487014c35f423f88522252119c82f00161e8210fc5ef1369085610a8af905022a3210ac27f05162a720a9c15314b90846095840e80cf2f340338bc883cb07945344203807e3382100c0cb00b21722003c007122107fe0ff89f5019e27f20ffc0d301b2293a02cc059019507c64e889c707c2) (q (ReplayFast.packedGroup 6 0x30642c48d7f003210bc1ee840702f603dc030805b09760c2c0bb4061885e10b41ed83dd0806101c030816d19d1013e000804307ae31541c4801904ca0382021c00107ae3154215842307a60e7201cc00107ae129c1ed8405033215dc31540078032265c04d89108003087c02781f1052e006413e8335030a09540038001035617e4113804306a624dc4e3891f139a272401c848b01120dcc3d386188087089c0c285f9126e271c4e589b5134a247c4e680390a86120c0f1808909de073430c8bc112de176431080ff04ba04740058104800f013c021800684ab07c4201858906b107c60f8821f8032265a0f8c01903e2013c1eb8199043d010e1488042843f087c12a825911b1087e416825b106506ae02780078032001a027c04f094a16ca027c21f0356013a147c2090051087e20183590b12101c098801907ae07c410f828e85230f4c2158423072e089c1cc428f8f02002c3a6428d83d2093a141c1df0f5d098e0ef885483d711fc141419583a606520bfc1d302fd056e1df815a834b0694115405b830e016a0c5c18b0aa608120e6c1cd03d504b669b812c83b300640ec41ad80320a320cec19d001206b41314283843a040a131c28313f5094e0ce805f0506098c4fd419d833a094a144c56f0d39016e046805b00510a1e11182d2835b098c0d68008850b267c21b4263835a098a141c0d701a227ca0cec0d50339094e52980df04a50a0600587be84c3002c3a9419388d2064a0cec1ad14a60334530408181021ee20cac3db04c1050e0a181950a8606720e7c257174d055e0e78b148047008c0ab4017802e055a0b8c17102ad09fe652815684bf097c0ab410b8216055a006c00d02ad04b60968156824304840ab42798752055a019c03302ad047e08f8156847b08f40ab413b8276055a137c28902ad07ee0fd8156821304240ab4235846a055a136cd3502ad06ee0dd815684d714540ab4227844e055a0d0c1a102ad08861108156815302a40ab420b8416055a107c20f02ad08261048156814f029c0ab41998332055a134c51702ad066e0cd81568347068c0ab422b8456055a106c20d02ad043667785690d920432130c22502ff095c2c540058b96001200bc01702fd097e00b8d3883b3005c0ec412d802e04b2032c01700c908f600b823c8277005c09d40e7802e039a12bc017146d039600b80e48497005c5244235802e363207cc01701f108c600b8bd2845f005c5c6422d802e11e207ac01701e908a600b85a8844b005c62b4223802e0e8210ec0171075086600b8ba08427005c5c84207802e2e8a102c017090100a600b8028840708d40ab4163840e055a052c203014a058a101ca7f150209fc53d40ed81da1e720e9c71b00161bd20dacd1d02ad06c61168156804f109c65440258672290200fc23102ad005e00b8027004a007c38e800b0789067e0cf815c832b06540ce41af8e1a002c378414382862d145a68537169d050e0a185410a762d420a1c143168d0676506853f0a8a2e1a0cac53d0a8e2e12045c08b0ec5008e0118015015a34720c9c47109ba160c31641818a822cea0bfcba1074200a41678271025905062c480e8821b050436c408b821a17dc2ef808a828b05146cd4171886610a41cc8227072d042e1c3810a82c72acc1408ab482a313dc29940c7818e05420b0c03f01d105762b980e882b701b41f54151866214aa0a2c5871839050e29a8b488283156c12f80f6810f110c043413787762392093c01919e1048e00c8c6881670064059408180160202090c0191a3d047e00c8d1a8213006410240ff83d2080a07bc019053d03a600c82a281cf10140b8406580460192064c019053502f600c8b6a80670b5401940bb8032340a05bc0191a01003600c800c816b166410940af8f36002c40a409f837207d2043c593027e1992040c747054e1eb202bc80f199d0136170889e805f3354128402d80a6015c5d3401981c2006416b802f005a013400587c50016021c3e380810285021e005879b0242058200cc02f051e00bc1258019005a00bc043826b0b1e002c1428282810f002c3cc879b02f61e3412d82e102fe34a40b1404d8032099c017c88f0f7201ec0ce802e8097149c60086570cb2193402584c10d663234649402f805e110c0648891005a0b643fd8d23009a115404388748117104c07e8122810f113422380b700cf09cc445404d888e115c1dc887504e60422017c0190ed500b6017806702ba00640bd808b009a002c3d987ef054e00b2026c01900ce002c0ae8161009a06543da404d82ba02ea017c0670016057400c817b011600bc02687ef010e307c3e8404d8032019c005815d02f6013416a851d02b602bc5508a5a809b002c0c98d2f04b61914137863b0fa605043e6402f82ba00640bd8067001634a401787ef09861f9a017c067009a018c00c800b02ba05ec0458447183234a422b83b9005e0b5412d80ff0f5500be0058193005e027c3f780870fa1027e0058d2b013e05143e5402f84b600ba04fc4151a56106420f80e88117002c3a887530302130c3a48d290e95019e0da819d00320b5c0ae817b00ce05443ed406782ba05ec033815d11be022c3c240678272057408f813d01161dfc694809e805f002c0d787ce8033006416b821d00ce00bc08e821904d900be00587c504f21914005802f016a1f92017c3c9005d) (ReplayFast.packedGroup 6 0x7fc217842d1332267419c828480b710ac0008396809f0d740ff804f00b60924514405b86720cfc513404f86ba013c0ff403b82ce00ea027cb4514560cec5a1403b82d205ac109403784e601ea00bc16f0f8900461e881fe8007082c001400f85022222006c2a1002d000e12a84f908ee052414a81a70006045c13d803704aa03246af80eb04c5000e0a48295001e069c12a803900060934128808d052632f4065805b190a07fc07083cb03f2095400684f908ee02e402b80bc8007052414a81a708ee000c13b804f0105000e14a803900220524237800f04aa0a4c12781bd0d0a329c27c800302f601dc0ff80e1079611542298b8b13c2267429e89e4800709f414a803900220524237800f04aa0a4c12781bd0d0a018c16e81a708ee13e42358507013a09ec15a80e1006e0c84001815511c60264005803b05a2234c045877e807702942938ac315ce2b845358ab9090e00ec1f740a5801602bc3c2867511a102663df87c70252059412d878e8007052412a84f901c206fc653803900ee07fc1e58cf7171611445648ae515c62b040018ab6802300440a48295013203a42c481f8813b052414a80c90133069c23b8277014a020e14180e103be21b410d8866802307e4176814904aa13e414a80370642004202cc3c90786226a01bc4450105004623d814908ee095414a800f034e13e401b8011050e050413b403785ba11540bd82550072052414a813118b202b46758477034e13ec04e8357075e016404c805f006e09dc006c589001900de54780c903be00dc06180d314f10a561358254852709ac57741f983f2054c076426583e60afa012c025058d072e0e5800484932d0419e8b4484670324131422b879608fa10ac3b908aa02ec0fbc0d90429072e13282990a860a5a06fc1f701d9037606e80df047e036c0e540df81be036411940dd8392017c06e822a83c3289452f80cd14dd030e061886a83bb100c1eb832106a9076e11f800903c207720ebc1d70a8a14dc14c41d7847e14e414d41d583ae07540e481db049107560f081d50529075e0c6829303ae063a14ec29d0a86087a132c5390a6a09920abc8e902ad0b5e0c08d1702910b5619481fe85a709040a442d19022002c3ca41c396ca070c59042cf8fd2002c46b42cd82f2115a000c3d700022f22165c209003d0b262a8855701ed0b1e1ae81fe858b01dc0ff42c3983207fa160c36718da07fa15fc1c701d90af626781888573115402f42b784b608fa159c50f000907fe0ff8884856306640fc403d807a00fc0c042af8fae0f0c3ec419185da015c0c84003890e2f9434c869b178218046568003142905d60888130803300640ba416d803205b2044c0190111010e00c80428073006401c428780320a1a137c01904dd008e00c8022836b00640da40178032005a13fc01904fd042e00c810a816b006405a41478032051a0a9c01902a502ae00c80aa83cb00640f2412d803204b205cc019017107ee00c81fa836700640d94191803206420d2c01903490ab600c8d68854f006456e40f9803203e2151c01915a90a8600c8d36853f0064672404f8032013a103c019040d0a7600c89ca853700645b9429980322cfa14bc01916ed0a5600c8a108527006457f429180322cda145c0191555099600c8b3a84bb00645b0424980322bca11fc019167108ce00c8a62845700644fa42158032295a101c019158d07c600c8a0683bb00645ae41cb803229720e4c019144506c600c82ca831f0064596418d803228ba0a1c14301c1052600c822a824700645b741178032052c17582d081ff006456b40d7803208ac1c681b0818b03143db40a180320632048c019159d014600c8948806f038414181df0fee21a407f8139014100d600c8a1a800f2a240af8a0e800b048c00c800516f22cf45b880dd14ca035c53a80df14762b6c124803d15de0dbc0708259022e0f2c5ba800702d200d462081cb06a207bc5b681491619001e00c808d16ce090460681b106a20772002c01902462dc40028a6501ba2cf2002c01902462dc459e800501ae29d2002c019006e2cf40488b2709e2048c5b8853f00a2063c51d800716ea12b411981e9163e001430986990d1e14b41e084d6800f00dc09181ef000d063e00c8b3d0246080a028c019167a014451d8b5f03c607245ba8685163d014600c8b3d03c22d7a003c019006e00fc6888185000e0444028807d0a42273424d834b06a212dc2078d79047e009c67c85050aaa081201bc019161a2d7c01b81d5167900de00c8b5f161a2ab401b8255031e00640f88239042a2c7a12ac0190361063e00c8b5f161a063c1458aac842b2c342ff85cb0c4d080e06f8b7083e3006459e8a750246035c5b841238772048a0e6c497031506be0c3885f038e06ba0d5c0191391062600c8ad883030064101401f8032007a003c03d011a001a0bbc3cf06ce111c3538c0d193a0e620bacb3902ea2cfa012c025147e2dec19e8b7e804b009451e833f16f9009619d802482db05b42a2818082db2dbc2a18b3882af315460c8bc8822f15042a38b3c820b044c17640ff878621a204dc0e5022d02260c28189036101860368008809f08545a940439446055c59640398a0613dc0d8400780a200a2000c00100720f5c62a83870642001a01cc00107ae013c54480390086024462a818507ba097c3538047094e)))) (q (q (ReplayFast.packedGroup 6 0x129c023805b00c201742538007000206140b482c302aa036416682110b06018c164823d040a13fc0a14063830a161407b8555047a08141b48437073a029c078406180ba001c0308047094e016c0238001030a02bc099813100660bb40ba81150496026404a802880c3066407680e100ba000403182270712018403384a701c206141648229010d019e21a816f02860b54024406187960182031c4a7008e016c05780dc80bb0e141c8838f0892007c06e8a89028609040a3400780ce0614023814d0002018c03a80290332129c003805d041e01ec036809680f706140238029094e0004038400781da038412c814d030a011c0148389000e0004036809d01aa161c0b7405d833203b40338185008e0534000806300ea00a4253801f04d60e1c03d819d04ae017203dc0e104b2001e00980070796133c5a24075829e029c1068381003d01c612b824280db0384076825900da0722033c0630332019c076826f02f607c403480ce80cf066403f806304de05ec161406380ce129c0c2821900c6034c21a84270332011c00082c301ce045c0c4840f006e05f2033c0af00c7129c023805b82be069a005c00b055d016600580808067002c0e0402b80161f02013c00b0f71008e00c81230a7a0a6a005c00b00f5004e03a82808017004c013800b088e09d40bd80e1015e008c05c85890b0e045c06d80ed03a609640518163020608c410c8109047a0da40fd8003072e092c02d8141081d008e00980270016111c13a817b015e06bc01180ed0066058c08480370056100c0b6800103c500de205812b02dd00ae0a680230056071c0e881a300e2088c12f802901ce0dac105839880573454015807102dd00ce00580e1004e004c223827502f6008c07682590145008e16282b08017019c07680e10182002c1dc80ed04b202da005c0e100c6009c005802300ea016416a803702ba05b401983c9110d016603380ed01c2096402c823e8067038403380ed04b2267406080630046009c07580848047038403380ed014a019c0198023004e0b540b7816b093202d41028003006e315205ac02705aa05bc070806701da096425d80428067018c0138175004611b42388477051202d401981a10462049a05ac0e101da029602c81c280cf018c01382c5033202e40fc4063804e019c009800b02f61d5c3be80bd01821dfc07680e30332018c00180e90192154c07a40a380ae0bb4148409784ae0272042c5870421017e01686c6804f09cc013404b8332000c090856d03b208946654027804e005c025800b00ce060c44880cf0332000c09c80e1027a043400780c5018e0534136827904be067c28c404b82e6021406880ed00da04e422380e1079604f400783cf18e2017c03e80a90095019e00580b50146025c03340a3816a028c220836f002604740bd800b017a22241b0801701c20294644858f026e199a05ec01101c20f2407f40b5802604740bd800b016a02f469480e11112009c00b800b0272046c09e80fd04e6236a05ac013023a05ec16180d0810f075c002404b86ce308c13483990082069a019c2d503b500c615980d0804f0564009c01301a2038410d80168027361c070804b004e0f2c01980271b0e074c0cc81210ada00c4093800301ea004c11282608063052c01882eb027609e2019c0ed00fe0782013c165043a02bc6c38119004e0c0c094808702960bac13780b50542165c10c8257022e00ca043c00b010e17ac30a81010ed5021e062813f0016300c3b54027802e059410e811907aa002c01380c51a4604fc0438c03021d021e22380af0886002c2f385f10daa16942838c0d072e22241af844b010d009e0a580af04f6111c013826b04d206f4175812c804f009c1cb829f06d208c406d81de843b059c553416582ca002c2ba888a82cb156c05780171b0e15cc2b685850b12043c07e82f7018a00ce0a582eb04de04b4216827b01a606240b2803302fb01e40b7410f9b0e05f2025c1a9079e003c2238275002e03846c3817d0096131c26780ed03a606640018ccb03f208740b08260809705cc1e58325082a01ac1a186570096313c08780c4850301c401441e180da0ae204ec11503c1026604e809884fb05ec62c816e840712f417f41ab879606aa07cc04501f107de10181f703e1078e12a83930291062606a824302dd030606082028123080c0c481e3012109ee08b81dc84eb02bc22b41d586ce0752133c36705aa30cc0bd426180fe1b1c0cc805504c9092603683cb0571082e121840f00fa05520aecc5502ba170a0ffc521058107ae25181a683c3035420741df834604a425441dd81a605b20edc16f0a1a05aa0eac2d50761070e0ed81d4837b16040f5405b8846016a0d7c185035d026e009809a80fb0cd403e41a7866a0c7a0b7c35b03fd05b61aa81fe82d70d5c0ff4169869e07fa0b3c30f03fd059618981fe82ab0d240ff4141868e07fa094c31103fd045e26d81fe81d70d2c0ff40db89be07fa06cc35103fd01c603881fe80eb01d40ff40d5865a07fa069c32b03fd034613a8886819f099c3b540cd8efe002c3a540c384c21e12025c3c3009502f60058886817313940ff40af87a607fa04ec09d13ee03444ff409d81aa036c528409994ee299c0668a3e811b078404680d301b22942046c9f7019e27fa045c16d000900d601a828a8107070c588407783ba) (ReplayFast.packedGroup 6 0x5404f80251a2600cc006402b81c2001c0028403035605b200ac269002a005c01c801b014e02a400e802b0a620034016840b075a041c109803d008d00b600b8015000e2da4123826480570884134801b002a029c59a8533005e095c12f84bd187a0152014c015002e00e4223800501c202a400381bf04b2013c0108269070601dc00e807d02da09ec16a81508043038400380050115006e00a8245000e099400bc0e1000e00140304015800e00140164011888e001415d400b800e00140b64007804e0384002825b047e111c0058005059a03841e583c3000e096c00a801101da005c0ea82c1048e010a00bc2cf0c460b42008c0e1079602e2005c01501c2001400880ed002e1dac034818d0552098c2c480b30796002c13382c2802f038400880ed04b200540038005047e03b400b8259000a0f0c1e580c3019a07fc0264017855601a40c64011802a038400280b90796004415b876a802b038402e80e1002a02e407080ed04b2005c03f844704ea03ac0bd85890b0e009c156821f04c6103c0b08020802f03840768259002e03ac10f85870422030200bc0e101da096400ac005045500460028196800f038400a84b5002214bc002800707960b541b38c9f00a2073401580db0172014c0bb8030802b001c1e58005058200460088006801f001400084b90735001e02e823f000b001400780ec800b0014003838d0112012a002c007071a001401480e1015e005c0df838b0152098c00a829d0396016c363803b003616042c28a1304ee016412e81b304b61594445402988aa001c1c680a9014e319463580890051014e11880c4801b0034062405184fe031201ec2b500ad00ce15a803280570a840624015801e03b422a8589003e06641538262801f11540604007800e09a40c08455000e066c076849b0121001e22a81f7007a09ac028801d002a003c0da8073079e11540158c650052098c223800700a6035c0f48301032604bc0a88065020a0932029c2090972058c014809b032100ae0da8c65051e047a007c26b003a141c07083cf015e111c1dc80ed099e09642a686b90cbe003c0ad841100fa1b04015401d803a01c2028c45500a1005613580af00fe005403183db047a06e411a805280c709ac057801504ae018c03f8455007600fc06b81f3046e0a8c0134063815e01fc0f78062807b02bc2238007073e10ac01e806700da1154035406d828a162408a801f007e01f2035c0e1057a03b2033c03d00e601bc223800718de11540da8c65005100f60578015088e001c1cf83690856095c01e803a802b007400a86c680ab032c100801d04ad014e2d98194808b108c21583988077090c3634023899e020a010c053022601e2008c3c3001d000e00380010046019c0018041008a0712001c02300ce00040e3800700ce050c035801100460004001806d08e200ec0df802100aa3454000800302c608840dd80ef054a0b5a036c023037e169c035c067004600040a9402180020f741eb81bb0041019e00080628047000401180638b12007a018c1ad04c5008e011800104c900b600c80e0804700b401880ed000e00040228237000606e40db8007002200040108149030e008c0478093088a08bc17640238022061c102802905da09c40114045808a010402fc1490472094a016c02d000e00440768001000606e4023c01f031602841194031805a001c0088001000603b4018823704aa00ee0f185188063001c00880010006061c0dc8205007600c42a9805f008a0104023405f836e061c4828028808f052411c808c807702fc10482508063000400f402d830e001c008802d01da06e4019821904dd00b601681b901d900b616e8187000e00440008003040a03b40db805702c606c410c827101f20522008c49f0932050a003c011000e02bc000849f05ae011419080ad011e1114092402184aa0c840a4401f835a03a413140118002042c0084007800e0382008c18104aa011465b40098aea07aa003c017000e00c4000849f03da011416b4007821600061818185094e011c01080010772001c0f681a7070e0e241e780e10012096c0fd821504ae017c0e44009830a1dac444841500d60c941a0865711c219bc35b87fb03f6007c00486c704ae00b2004c0ab05720392003c001077202bc0088c5501c2005c003825b0175001e448888701f62222000c0670d3a019c0ab8021008e16242c280e100020f2c003806b00be0022003c76b04b602da000c0e100ce055c010817b08a6129c0238007000206140b3818900762fa4031406782ae00840bd8453094e011c00386a70002061462a81a70172019c2c283271ac20624482855100762ffc0144067808e001c3538021094e069c05c8c5501c205fc135806380b202c2011c223040d006601180190a8e14fc14b4061844e022a02dc45501be091c0f2402180b6001c3538021058a0b0c05780b9026609f2010c05b094e011c0d383ed00b6129c0238061034e038400386a7000216240458c67088e15ac16680e1030a12e4135823d0042098c552805d036500860108111039e07f425e832f0196093a030c05b094e011c0d380070d4e0e1c1c48455030a3194165822c80bb096c013405b800e1a9c0238c43000e1a9c253804703da0b1409a813108aa00da003c00704e63152003c00701c2009c0cc80ed04b2033c155818e800f)) (q (ReplayFast.packedGroup 3 0x2200ac00b002200140d4801f01c20f2c01a82630192154c0e9812b001a0e6c022823d009607f400b80ec801700140d48447001600340c28001001e05c41cd8217008a0e640fd8bc304d20dac12b8055033a00fc00e8015051a01f2008c00b0021005e07083cb000e0014011400b801a002c001800105a600140a3400b81c2002c0068005028e0034003800505a60062005c005001a0e6c1358269036a095c0d48179008a002c06e803f0075002e006800501c2111c1cc836708660114003800b0092006200ac203042200ea006c007000a0384006839301150036010802901da005c00d80a70152001c00282690056) (q (ReplayFast.packedGroup 2 0xc0c28001001e05c41cd8399058e07741b5803f058a08f400980f30349000e003800501c20034001814904760062001c0110012000c16280ed000e071a001c009001a001c00282c700060b4c1294009800a06a4070800d000e002c004824901da017c0fa4009801603841e58005003e00d413180150082) (ReplayFast.packedGroup 0 0x2703ce02ec07083c901a20014003800d088e00440d48009006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19219 : (runProg 6 (evenMask 217) (s19219,get4 s19219 0) p19219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h74 h78 h87 h88 h91 h92 h108 h112 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have u96 := (R u128 (R u124 (R u112 Z3309 112) 124) 128)
  have good : Claims4 f s19219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5251 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1064 u22 22) u23 23),Z6742,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u43 Z2225 43),Z3489⟩,⟨⟨(R Z193 u72 72),(R (R (R Z5661 u27 27) u91 91) u126 126),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1310,(R (R (R Z7178 u16 16) u74 74) u92 92),Z1310,Z1310⟩,(R u113 Z2521 113),Z3716⟩,⟨⟨Z476,Z5998,Z476,Z476⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7447 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2719 113),(R (R Z4183 u78 78) u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6406,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1975,Z7833,Z1975,Z1975⟩,(R u124 (R u107 Z3028 107) 124),(R Z5015 u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5353 u27 27) u91 91) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,(R (R Z6819 u88 88) u92 92),Z1131,Z1131⟩,(R u45 Z2312 45),Z3545⟩,⟨⟨(R u8 Z258 8),(R (R (R Z5685 u27 27) u91 91) u126 126),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z7246 u74 74),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,(R u113 Z2555 113),Z3810⟩,⟨⟨(R Z586 u16 16),Z6138,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1782,Z7552,Z1782,Z1782⟩,Z2787,(R (R Z4484 u27 27) u91 91)⟩,⟨⟨Z926,(R Z6478 u88 88),Z926,Z926⟩,Z1995,(R (R Z3180 u30 30) u64 64),(R (R Z5084 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1190 87),Z6858,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2338 45),Z3613⟩,⟨⟨Z341,(R (R Z5715 u96 96) u126 126),Z341,Z341⟩,⟨Z1492,(R Z7326 u16 16),Z1492,Z1492⟩,(R u113 Z2616 113),Z3855⟩,⟨⟨(R u45 Z631 45),(R Z6226 u74 74),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1859,(R Z7667 u88 88),Z1859,Z1859⟩,Z2852,(R Z4692 u127 127)⟩,⟨⟨Z990,(R Z6558 u92 92),Z990,Z990⟩,(R u8 Z2056 8),Z3325,(R (R (R Z5132 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5596 u27 27) u91 91) u126 126),Z139,Z139⟩,⟨Z1260,(R Z6976 u88 88),Z1260,Z1260⟩,(R u49 Z2495 49),Z3665⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5789,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1576,(R Z7380 u16 16),Z1576,Z1576⟩,(R u124 Z2669 124),Z3885⟩,⟨⟨(R Z747 u16 16),Z6330,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 Z1892 45),(R (R Z7739 u30 30) u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2963,(R Z4960 u22 22)⟩,⟨⟨Z1006,Z6654,Z1006,Z1006⟩,Z2175,Z3436,(R (R Z5164 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5257 u27 27) u91 91) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1071 87),(R Z6773 u16 16),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u107 Z2238 107),Z3496⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5665 u27 27) u91 91) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1317,(R Z7191 u74 74),Z1317,Z1317⟩,(R u49 Z2527 49),Z3741⟩,⟨⟨Z512,Z6014,Z512,Z512⟩,⟨Z1754,(R Z7455 u30 30),Z1754,Z1754⟩,Z2736,(R (R Z4208 u27 27) u91 91)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6426,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1982,(R u128 (R u124 Z3089 124) 128),(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5361 u27 27) u91 91) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,(R Z6823 u88 88),Z1141,Z1141⟩,(R u109 Z2317 109),Z3557⟩,⟨⟨Z292,(R (R (R Z5691 u27 27) u91 91) u126 126),Z292,Z292⟩,⟨Z1427,(R (R Z7257 u30 30) u74 74),Z1427,Z1427⟩,Z2574,Z3817⟩,⟨⟨(R Z591 u16 16),Z6158,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z7633 u88 88) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2801,(R (R Z4491 u27 27) u91 91)⟩,⟨⟨Z932,Z6506,Z932,Z932⟩,Z2021,(R (R Z3184 u30 30) u64 64),(R (R (R Z5098 u22 22) u78 78) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5452 u22 22) u27 27) u91 91) u126 126),Z88,Z88⟩,⟨(R u87 Z1194 87),Z6871,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u109 Z2360 109),Z3617⟩,⟨⟨(R u87 Z346 87),(R Z5754 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1499,(R (R Z7337 u16 16) u88 88),Z1499,Z1499⟩,Z2634,Z3873⟩,⟨⟨(R u109 Z659 109),(R (R Z6258 u16 16) u30 30),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1867,(R Z7675 u88 88),Z1867,Z1867⟩,(R Z2864 u64 64),(R Z4913 u78 78)⟩,⟨⟨Z994,(R Z6578 u30 30),Z994,Z994⟩,(R u8 Z2065 8),Z3372,(R (R Z5138 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5610 u96 96),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1279,(R (R Z7059 u16 16) u30 30),Z1279,Z1279⟩,(R u113 Z2506 113),Z3672⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5819 u120 120),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z7399 u88 88),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,Z2681,(R (R Z4075 u27 27) u91 91)⟩,⟨⟨Z752,Z6350,Z752,Z752⟩,⟨(R u109 Z1924 109),(R Z7759 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2970 u60 60),(R (R Z4991 u27 27) u91 91)⟩,⟨⟨Z1018,Z6682,Z1018,Z1018⟩,(R Z2202 u108 108),Z3452,(R (R Z5177 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5270 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1082 87),(R Z6784 u30 30),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u43 Z2244 43),Z3503⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5671 u27 27) u91 91) u96 96) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R Z7200 u74 74),Z1327,Z1327⟩,(R u49 Z2531 49),Z3769⟩,⟨⟨(R u107 Z542 107),(R Z6066 u30 30),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1769,Z7474,Z1769,Z1769⟩,Z2751,(R (R (R Z4323 u22 22) u27 27) u91 91)⟩,⟨⟨(R Z905 u22 22),Z6442,(R Z905 u22 22),(R Z905 u22 22)⟩,Z1987,(R u45 Z3113 45),(R Z5064 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5391,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u88 88),(R Z6840 u92 92),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2325 109),Z3582⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5697 u27 27) u91 91) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1436 u27 27) u60 60),(R Z7280 u74 74),(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,(R u49 Z2586 49),Z3827⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R (R Z6186 u74 74) u88 88),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R u107 Z1828 107),(R (R Z7646 u88 88) u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u87 Z2832 87),(R (R (R Z4499 u27 27) u91 91) u120 120)⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z6522,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,(R Z2044 u111 111),(R Z3236 u64 64),(R Z5119 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5495 u22 22) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z6893,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u128 (R u112 Z2475 112) 128),Z3635⟩,⟨⟨(R u8 Z357 8),(R (R Z5767 u96 96) u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1516,(R (R Z7354 u16 16) u92 92),Z1516,Z1516⟩,(R Z2650 u60 60),Z3877⟩,⟨⟨(R Z665 u78 78),Z6294,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1879,(R Z7682 u88 88),Z1879,Z1879⟩,(R u113 Z2924 113),(R (R Z4919 u78 78) u126 126)⟩,⟨⟨Z998,(R Z6594 u30 30),Z998,Z998⟩,(R u112 Z2080 112),Z3394,(R (R Z5146 u78 78) u126 126)⟩⟩,⟨⟨⟨Z176,(R (R Z5649 u120 120) u127 127),Z176,Z176⟩,⟨Z1299,(R Z7112 u88 88),Z1299,Z1299⟩,(R u113 Z2512 113),Z3683⟩,⟨⟨(R u65 Z449 65),(R Z5966 u16 16),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7424 u88 88) u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2694 49),(R Z4126 u78 78)⟩,⟨⟨(R Z773 u111 111),Z6370,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1953,(R Z7783 u30 30),Z1953,Z1953⟩,(R u124 Z2986 124),(R (R Z4995 u27 27) u91 91)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z6713,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u43 Z2213 43),Z3458,(R (R Z5196 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5315 u22 22) u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,(R Z6796 u92 92),Z1127,Z1127⟩,(R u45 Z2301 45),Z3521⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5679 u27 27) u91 91) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,(R (R Z7232 u74 74) u88 88),Z1351,Z1351⟩,(R u113 Z2551 113),Z3793⟩,⟨⟨(R u107 Z556 107),Z6114,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1778,(R Z7507 u88 88),Z1778,Z1778⟩,(R (R Z2781 u120 120) u126 126),(R (R Z4472 u27 27) u91 91)⟩,⟨⟨Z920,(R Z6466 u88 88),Z920,Z920⟩,Z1991,(R u109 Z3151 109),(R (R Z5071 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5435 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1186 87),(R Z6851 u30 30),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2334 45),Z3595⟩,⟨⟨(R u8 Z304 8),(R Z5709 u96 96),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1483,(R Z7304 u16 16),Z1483,Z1483⟩,(R u113 Z2604 113),Z3831⟩,⟨⟨(R u45 Z622 45),(R Z6202 u74 74),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1849,(R (R Z7654 u30 30) u88 88),Z1849,Z1849⟩,Z2844,(R (R (R Z4509 u27 27) u91 91) u127 127)⟩,⟨⟨(R u87 Z969 87),(R Z6542 u92 92),(R u87 Z969 87),(R u87 Z969 87)⟩,Z2049,Z3319,(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5590 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1220 8),(R Z6926 u16 16),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u49 Z2490 49),Z3653⟩,⟨⟨(R u8 Z365 8),(R (R Z5775 u96 96) u120 120),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z7365 u16 16) u30 30),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,(R Z2654 u60 60),Z3881⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z6314 u30 30),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1887 u108 108),(R Z7697 u30 30),(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z2942,Z4946⟩,⟨⟨Z1002,Z6614,Z1002,Z1002⟩,(R u109 (R u107 Z2139 107) 109),Z3415,(R (R (R Z5153 u78 78) u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5655 u27 27) u91 91),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1305,Z7152,Z1305,Z1305⟩,(R u113 Z2516 113),Z3708⟩,⟨⟨Z470,(R Z5982 u88 88),Z470,Z470⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7435 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2712 113),(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨(R u112 Z810 112),Z6386,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1962,(R Z7791 u30 30),Z1962,Z1962⟩,Z2999,(R (R (R Z5001 u27 27) u91 91) u127 127)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z6725,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u43 Z2221 43),Z3464,(R (R Z5247 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5252 u27 27) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z6758 u74 74),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u107 Z2232 107),Z3491⟩,⟨⟨Z194,(R (R (R Z5662 u27 27) u91 91) u127 127),Z194,Z194⟩,⟨Z1311,(R (R (R Z7179 u16 16) u30 30) u74 74),Z1311,Z1311⟩,(R u49 Z2523 49),Z3733⟩,⟨⟨Z478,Z6002,Z478,Z478⟩,⟨Z1731,(R Z7448 u92 92),Z1731,Z1731⟩,(R u113 Z2720 113),(R (R Z4205 u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6410 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1979,Z7834,Z1979,Z1979⟩,(R u124 (R u107 Z3033 107) 124),(R (R Z5019 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5355 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1138,(R (R Z6820 u30 30) u88 88),Z1138,Z1138⟩,(R u109 Z2314 109),Z3546⟩,⟨⟨(R u8 Z262 8),(R (R (R Z5686 u27 27) u91 91) u127 127),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R (R Z7248 u30 30) u74 74) u92 92),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,(R u113 Z2556 113),Z3811⟩,⟨⟨(R Z587 u16 16),Z6146,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1784,(R Z7572 u88 88),Z1784,Z1784⟩,Z2789,(R (R Z4488 u27 27) u91 91)⟩,⟨⟨Z927,(R Z6494 u92 92),Z927,Z927⟩,Z2017,(R (R Z3181 u30 30) u64 64),(R (R Z5087 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1191 87),Z6863,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u45 Z2339 45),Z3614⟩,⟨⟨(R u87 Z342 87),(R (R Z5716 u96 96) u127 127),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1493,(R Z7329 u16 16),Z1493,Z1493⟩,(R u113 Z2617 113),Z3861⟩,⟨⟨(R u45 Z633 45),(R Z6242 u16 16),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1862,(R Z7668 u88 88),Z1862,Z1862⟩,Z2853,(R (R Z4730 u126 126) u127 127)⟩,⟨⟨Z991,(R Z6562 u92 92),Z991,Z991⟩,(R u8 Z2059 8),Z3326,(R (R (R (R Z5134 u27 27) u78 78) u91 91) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5597 u27 27) u91 91) u127 127),Z141,Z141⟩,⟨(R Z1275 u27 27),(R Z7003 u30 30),(R Z1275 u27 27),(R Z1275 u27 27)⟩,(R u49 Z2496 49),Z3668⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5792 u120 120),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1582,(R Z7383 u16 16),Z1582,Z1582⟩,Z2670,Z3886⟩,⟨⟨(R Z748 u16 16),Z6334,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1904 45),(R Z7742 u92 92),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2964,(R (R Z4962 u22 22) u120 120)⟩,⟨⟨Z1007,Z6658,Z1007,Z1007⟩,Z2176,Z3437,(R (R Z5170 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5258 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z1072 87),(R Z6776 u16 16),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u107 Z2239 107),Z3498⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5666 u27 27) u91 91) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1321,(R (R Z7192 u74 74) u92 92),Z1321,Z1321⟩,(R u49 Z2528 49),Z3756⟩,⟨⟨(R u43 Z516 43),Z6018,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1755,(R Z7456 u30 30),Z1755,Z1755⟩,Z2745,Z4224⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6430,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1984,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R (R Z5061 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5362 u27 27) u91 91) u127 127),Z35,Z35⟩,⟨(R Z1142 u88 88),(R Z6824 u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2322 109),Z3559⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z5692 u27 27) u91 91) u127 127),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1430,(R (R Z7259 u30 30) u74 74),Z1430,Z1430⟩,Z2575,Z3823⟩,⟨⟨Z596,(R Z6174 u74 74),Z596,Z596⟩,⟨(R u107 Z1818 107),(R (R Z7634 u30 30) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2804,(R (R Z4492 u27 27) u91 91)⟩,⟨⟨Z933,Z6510,Z933,Z933⟩,Z2022,(R Z3232 u64 64),(R (R (R Z5101 u22 22) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z5453 u22 22) u27 27) u91 91) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u87 Z1195 87) u88 88),Z6872,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u45 (R u43 Z2393 43) 45),Z3619⟩,⟨⟨(R Z348 u72 72),(R (R Z5760 u96 96) u127 127),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1513,(R (R Z7338 u16 16) u88 88),Z1513,Z1513⟩,Z2635,Z3874⟩,⟨⟨(R u109 Z660 109),(R Z6266 u16 16),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1873,(R Z7676 u88 88),Z1873,Z1873⟩,(R Z2865 u64 64),(R Z4914 u78 78)⟩,⟨⟨Z995,(R Z6582 u30 30),Z995,Z995⟩,(R u8 Z2068 8),Z3378,(R Z5139 u78 78)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5611 u96 96),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1286,(R Z7065 u16 16),Z1286,Z1286⟩,(R u113 Z2507 113),Z3675⟩,⟨⟨(R u1 Z408 1),(R (R Z5837 u126 126) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u87 Z1612 87),(R Z7401 u92 92),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2682 49),(R (R Z4076 u27 27) u91 91)⟩,⟨⟨Z753,Z6358,Z753,Z753⟩,⟨(R u109 Z1925 109),(R Z7770 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u124 Z2975 124),(R (R (R Z4992 u27 27) u91 91) u96 96)⟩,⟨⟨Z1019,Z6690,Z1019,Z1019⟩,(R (R Z2203 u74 74) u108 108),Z3454,(R (R Z5179 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5273 u96 96) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1083 87),Z6787,(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u43 Z2246 43),Z3506⟩,⟨⟨(R u65 Z227 65),(R (R Z5674 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1338,(R (R Z7227 u74 74) u88 88),Z1338,Z1338⟩,(R u49 Z2532 49),Z3771⟩,⟨⟨(R u107 Z545 107),(R Z6102 u74 74),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1770,(R (R Z7502 u88 88) u92 92),Z1770,Z1770⟩,(R Z2757 u22 22),(R (R Z4422 u27 27) u91 91)⟩,⟨⟨(R Z906 u22 22),(R Z6450 u88 88),(R Z906 u22 22),(R Z906 u22 22)⟩,Z1988,(R u45 Z3115 45),(R Z5065 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5404 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,(R Z6842 u92 92),Z1146,Z1146⟩,(R u109 Z2326 109),Z3585⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R (R Z5703 u27 27) u91 91) u120 120) u126 126),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z7296 u16 16),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,(R u49 Z2588 49),Z3828⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z6190 u74 74),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1833,(R (R Z7647 u88 88) u92 92),Z1833,Z1833⟩,(R (R Z2834 u120 120) u127 127),(R (R (R Z4500 u27 27) u91 91) u120 120)⟩,⟨⟨(R Z959 u23 23),Z6526,(R Z959 u23 23),(R Z959 u23 23)⟩,(R Z2046 u111 111),Z3237,(R (R Z5125 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5587 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z6895,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u128 (R u112 Z2477 112) 128),Z3639⟩,⟨⟨(R u8 Z359 8),(R Z5768 u96 96),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1517,(R (R Z7356 u16 16) u92 92),Z1517,Z1517⟩,Z2651,Z3878⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z6298,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1882,(R (R Z7688 u30 30) u92 92),Z1882,Z1882⟩,(R u113 Z2928 113),(R (R Z4920 u78 78) u127 127)⟩,⟨⟨Z999,Z6602,Z999,Z999⟩,(R u112 Z2086 112),Z3395,(R (R Z5147 u78 78) u127 127)⟩⟩,⟨⟨⟨Z181,(R (R Z5652 u126 126) u127 127),Z181,Z181⟩,⟨(R Z1301 u91 91),(R Z7139 u30 30),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u113 Z2513 113),Z3684⟩,⟨⟨(R Z455 u74 74),Z5970,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7425 u30 30) u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2699 49),(R (R (R Z4141 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z774 u111 111),Z6374,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1955,(R Z7784 u30 30),Z1955,Z1955⟩,(R u124 Z2987 124),(R (R Z4996 u27 27) u91 91)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z6719 u88 88),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u43 Z2214 43),Z3460,(R (R (R Z5210 u22 22) u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5321 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,Z6800,Z1128,Z1128⟩,(R u45 Z2309 45),Z3522⟩,⟨⟨Z244,(R (R Z5680 u27 27) u91 91),Z244,Z244⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z7238 u74 74) u92 92),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,(R u113 Z2552 113),Z3794⟩,⟨⟨(R Z559 u91 91),Z6118,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1779,(R Z7526 u92 92),Z1779,Z1779⟩,(R (R Z2782 u120 120) u126 126),(R (R (R Z4474 u27 27) u91 91) u96 96)⟩,⟨⟨Z922,(R Z6469 u88 88),Z922,Z922⟩,Z1992,(R (R Z3153 u126 126) u127 127),(R (R Z5072 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5439 u22 22) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1187 87),(R Z6852 u30 30),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2335 45),Z3606⟩,⟨⟨(R u8 Z307 8),(R Z5710 u96 96),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1489 u30 30),(R (R Z7308 u16 16) u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2605 113),Z3842⟩,⟨⟨(R u45 Z625 45),(R Z6214 u74 74),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1850,(R (R Z7655 u30 30) u88 88),Z1850,Z1850⟩,Z2846,(R (R (R Z4510 u27 27) u91 91) u127 127)⟩,⟨⟨(R u87 Z981 87),(R Z6546 u92 92),(R u87 Z981 87),(R u87 Z981 87)⟩,Z2052,Z3320,(R (R (R Z5129 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5591 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1221 8),(R Z6928 u16 16),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u49 Z2491 49),Z3654⟩,⟨⟨(R u8 Z366 8),(R (R Z5778 u96 96) u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z7366 u16 16) u30 30),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,(R u124 Z2662 124),Z3882⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z6318,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1888 u108 108),(R (R Z7733 u30 30) u92 92),(R Z1888 u108 108),(R Z1888 u108 108)⟩,Z2946,(R Z4948 u120 120)⟩,⟨⟨Z1003,Z6618,Z1003,Z1003⟩,(R u109 (R u107 Z2140 107) 109),Z3432,(R (R (R Z5155 u78 78) u96 96) u126 126)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5656 u27 27) u91 91),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1306 u91 91),(R (R Z7173 u16 16) u74 74),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u113 Z2517 113),Z3710⟩,⟨⟨Z471,Z5986,Z471,Z471⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7438,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2713 113),(R Z4157 u78 78)⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z6390,(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1964,Z7797,Z1964,Z1964⟩,(R u43 Z3011 43),(R Z5002 u96 96)⟩,⟨⟨Z1042,(R Z6736 u88 88),Z1042,Z1042⟩,(R u43 Z2222 43),Z3465,(R (R (R Z5248 u27 27) u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5254 u27 27) u91 91) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1067 u22 22),(R (R Z6769 u16 16) u92 92),(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u107 Z2233 107),Z3493⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5663 u27 27) u91 91) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,(R (R Z7185 u16 16) u74 74),Z1315,Z1315⟩,(R u49 Z2524 49),Z3735⟩,⟨⟨Z480,Z6006,Z480,Z480⟩,⟨Z1742,(R Z7451 u92 92),Z1742,Z1742⟩,Z2731,(R (R Z4206 u27 27) u91 91)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6414 u30 30),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1980,Z7837,Z1980,Z1980⟩,(R u128 (R u124 Z3079 124) 128),(R (R Z5020 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5357 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,(R Z6821 u88 88),Z1139,Z1139⟩,(R u109 Z2315 109),Z3553⟩,⟨⟨(R Z272 u22 22),(R (R Z5687 u27 27) u91 91),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1424,(R (R Z7251 u74 74) u92 92),Z1424,Z1424⟩,(R u113 Z2557 113),Z3813⟩,⟨⟨(R Z588 u16 16),Z6150,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u43 Z1789 43),(R Z7599 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2792,(R (R Z4489 u27 27) u91 91)⟩,⟨⟨Z930,(R Z6498 u30 30),Z930,Z930⟩,Z2018,(R (R Z3182 u30 30) u64 64),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1192 87),Z6869,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u112 (R u109 Z2356 109) 112),Z3615⟩,⟨⟨(R u87 Z343 87),(R Z5731 u127 127),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1497,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1497,Z1497⟩,Z2626,Z3866⟩,⟨⟨(R u45 Z634 45),(R Z6250 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1863,(R Z7673 u88 88),Z1863,Z1863⟩,Z2856,(R (R Z4732 u126 126) u127 127)⟩,⟨⟨Z992,(R Z6570 u30 30),Z992,Z992⟩,Z2061,Z3328,(R (R (R (R Z5136 u27 27) u78 78) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z5608 u96 96),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1276 u27 27),(R Z7005 u30 30),(R Z1276 u27 27),(R Z1276 u27 27)⟩,(R u49 Z2499 49),Z3670⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5798 u120 120),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1588,(R Z7385 u16 16),Z1588,Z1588⟩,(R u124 Z2674 124),(R (R Z4073 u27 27) u91 91)⟩,⟨⟨(R Z749 u16 16),Z6338,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1913,(R Z7754 u92 92),Z1913,Z1913⟩,Z2965,(R (R Z4979 u27 27) u91 91)⟩,⟨⟨Z1008,Z6662,Z1008,Z1008⟩,Z2177,Z3439,(R (R Z5171 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5264 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z6779,Z1076,Z1076⟩,(R u107 Z2240 107),Z3500⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5668 u27 27) u91 91) u96 96) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,(R (R Z7193 u30 30) u74 74),Z1322,Z1322⟩,(R u49 Z2529 49),Z3763⟩,⟨⟨(R u43 Z519 43),Z6022,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1756,(R Z7457 u30 30),Z1756,Z1756⟩,Z2746,(R Z4274 u96 96)⟩,⟨⟨Z883,Z6434,Z883,Z883⟩,Z1985,Z3105,(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5376 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1143 u88 88),Z6833,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2323 109),Z3561⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z5694 u27 27) u91 91) u120 120),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1434 u27 27),(R (R Z7261 u30 30) u74 74),(R Z1434 u27 27),(R Z1434 u27 27)⟩,(R u49 Z2576 49),Z3825⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z6178 u74 74),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u107 Z1819 107),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2810 u23 23),(R (R (R Z4497 u27 27) u91 91) u120 120)⟩,⟨⟨Z934,Z6514,Z934,Z934⟩,Z2041,(R Z3234 u64 64),(R (R (R Z5115 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5482 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6889 u88 88),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u45 (R u43 Z2394 43) 45),Z3620⟩,⟨⟨(R u8 Z354 8),(R Z5762 u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1514,(R (R Z7343 u16 16) u92 92),Z1514,Z1514⟩,Z2640,Z3875⟩,⟨⟨(R u109 Z663 109),(R Z6278 u16 16),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1875,(R Z7678 u88 88),Z1875,Z1875⟩,(R Z2866 u64 64),(R Z4915 u78 78)⟩,⟨⟨Z996,(R Z6586 u30 30),Z996,Z996⟩,Z2076,Z3392,(R Z5140 u78 78)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5615 u96 96) u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1287,(R (R Z7109 u30 30) u88 88),Z1287,Z1287⟩,(R u113 Z2508 113),Z3677⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1621 u91 91) u96 96) u127 127),Z7406,(R (R (R Z1621 u91 91) u96 96) u127 127),(R (R (R Z1621 u91 91) u96 96) u127 127)⟩,(R u49 Z2687 49),(R Z4108 u120 120)⟩,⟨⟨Z758,(R Z6362 u92 92),Z758,Z758⟩,⟨(R u109 Z1930 109),(R Z7778 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u124 Z2976 124),(R (R Z4993 u27 27) u91 91)⟩,⟨⟨Z1025,Z6694,Z1025,Z1025⟩,(R (R Z2204 u74 74) u108 108),Z3455,(R (R Z5182 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5276 u96 96) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,Z6788,Z1093,Z1093⟩,(R u43 Z2251 43),Z3517⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5676 u27 27) u91 91) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1340,(R (R (R Z7228 u74 74) u88 88) u92 92),Z1340,Z1340⟩,(R u113 Z2549 113),Z3773⟩,⟨⟨(R u107 Z547 107),(R Z6106 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1774,(R (R Z7503 u30 30) u88 88),Z1774,Z1774⟩,Z2770,(R Z4465 u127 127)⟩,⟨⟨Z907,(R (R Z6454 u88 88) u92 92),Z907,Z907⟩,Z1989,(R u45 Z3121 45),(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5431 u22 22) u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),(R Z6843 u92 92),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2327 109),Z3589⟩,⟨⟨Z300,(R (R (R (R Z5704 u27 27) u91 91) u120 120) u127 127),Z300,Z300⟩,⟨Z1466,(R (R Z7297 u16 16) u92 92),Z1466,Z1466⟩,(R u113 Z2602 113),Z3829⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R (R Z6194 u74 74) u92 92),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,⟨Z1837,(R (R Z7648 u88 88) u92 92),Z1837,Z1837⟩,Z2841,(R (R (R Z4506 u27 27) u91 91) u126 126)⟩,⟨⟨(R Z960 u27 27),(R (R Z6534 u30 30) u92 92),(R Z960 u27 27),(R Z960 u27 27)⟩,(R Z2047 u111 111),Z3317,(R (R Z5126 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5588 u27 27) u91 91) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1218 8),(R (R Z6920 u16 16) u88 88),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u128 (R u112 Z2481 112) 128),Z3641⟩,⟨⟨(R u8 Z360 8),(R (R Z5772 u96 96) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1550,(R (R Z7362 u16 16) u30 30),Z1550,Z1550⟩,(R Z2652 u60 60),Z3879⟩,⟨⟨(R Z693 u16 16),Z6306,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1884 u108 108),(R Z7691 u92 92),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R u113 Z2934 113),(R (R Z4925 u27 27) u91 91)⟩,⟨⟨Z1000,Z6606,Z1000,Z1000⟩,(R u45 (R u43 Z2103 43) 45),Z3397,(R (R Z5149 u78 78) u96 96)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5653 u27 27) u91 91) u96 96),Z182,Z182⟩,⟨(R Z1302 u91 91),(R Z7141 u30 30),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u113 Z2514 113),Z3688⟩,⟨⟨Z465,Z5974,Z465,Z465⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7429 u88 88),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2700 49),(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z775 u111 111),Z6378,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1956,(R Z7787 u30 30),Z1956,Z1956⟩,(R u124 Z2988 124),(R (R (R Z4998 u27 27) u91 91) u120 120)⟩,⟨⟨(R Z1038 u88 88),(R Z6722 u30 30),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u43 Z2217 43),Z3462,(R (R Z5235 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5340 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,Z6801,Z1129,Z1129⟩,(R u45 Z2310 45),Z3524⟩,⟨⟨Z247,(R (R Z5681 u27 27) u91 91),Z247,Z247⟩,⟨(R Z1355 u92 92),(R (R Z7239 u30 30) u74 74),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2553 113),Z3795⟩,⟨⟨Z565,(R Z6130 u92 92),Z565,Z565⟩,⟨Z1780,(R Z7533 u30 30),Z1780,Z1780⟩,(R (R Z2784 u120 120) u126 126),(R (R (R Z4476 u27 27) u91 91) u96 96)⟩,⟨⟨Z923,(R Z6470 u88 88),Z923,Z923⟩,Z1993,Z3163,(R (R (R Z5076 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5444 u22 22) u27 27) u91 91) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1188 87),Z6856,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u45 Z2336 45),Z3609⟩,⟨⟨(R u8 Z309 8),(R Z5711 u96 96),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1490 u30 30),(R (R Z7320 u16 16) u88 88),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2613 113),Z3849⟩,⟨⟨(R u45 Z627 45),(R Z6218 u74 74),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1853,(R (R Z7656 u30 30) u88 88),Z1853,Z1853⟩,Z2847,(R (R (R Z4511 u27 27) u91 91) u127 127)⟩,⟨⟨(R Z986 u91 91),(R Z6550 u92 92),(R Z986 u91 91),(R Z986 u91 91)⟩,(R u8 Z2053 8),Z3322,(R (R (R Z5130 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5592 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z6973 u30 30) u88 88),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,(R u49 Z2492 49),Z3656⟩,⟨⟨(R u8 Z369 8),(R (R (R Z5785 u96 96) u120 120) u127 127),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1572,(R (R Z7368 u16 16) u30 30),Z1572,Z1572⟩,(R u124 Z2663 124),Z3883⟩,⟨⟨Z724,Z6322,Z724,Z724⟩,⟨(R Z1889 u108 108),(R (R Z7735 u30 30) u92 92),(R Z1889 u108 108),(R Z1889 u108 108)⟩,Z2952,(R (R (R Z4954 u22 22) u27 27) u91 91)⟩,⟨⟨Z1004,Z6634,Z1004,Z1004⟩,(R u109 (R u107 Z2141 107) 109),Z3433,(R (R (R Z5156 u78 78) u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5657 u27 27) u91 91),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1307,(R (R (R Z7176 u16 16) u74 74) u88 88),Z1307,Z1307⟩,(R u113 Z2518 113),Z3713⟩,⟨⟨Z472,(R Z5990 u92 92),Z472,Z472⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7442,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2714 113),(R Z4159 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6394,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1965,Z7798,Z1965,Z1965⟩,(R u43 Z3016 43),(R Z5013 u96 96)⟩,⟨⟨Z1062,(R Z6739 u30 30),Z1062,Z1062⟩,(R u43 Z2223 43),Z3467,(R (R Z5249 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5256 u27 27) u91 91) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1070 87),(R (R Z6770 u16 16) u30 30),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u107 Z2234 107),Z3495⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5664 u27 27) u91 91) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1316,(R (R Z7190 u74 74) u88 88),Z1316,Z1316⟩,(R u49 Z2526 49),Z3739⟩,⟨⟨Z483,Z6010,Z483,Z483⟩,⟨Z1743,(R Z7453 u30 30),Z1743,Z1743⟩,Z2734,(R (R Z4207 u27 27) u91 91)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6422,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1981,Z7843,Z1981,Z1981⟩,(R u128 (R u124 Z3083 124) 128),(R Z5043 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5359 u27 27) u91 91) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,(R Z6822 u88 88),Z1140,Z1140⟩,(R u109 Z2316 109),Z3555⟩,⟨⟨Z283,(R (R (R Z5689 u27 27) u91 91) u120 120),Z283,Z283⟩,⟨Z1425,(R (R Z7255 u74 74) u92 92),Z1425,Z1425⟩,(R u113 Z2558 113),Z3816⟩,⟨⟨(R Z590 u16 16),Z6154,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u43 Z1792 43),(R Z7601 u30 30),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2795,(R (R Z4490 u27 27) u91 91)⟩,⟨⟨Z931,Z6502,Z931,Z931⟩,Z2020,(R Z3183 u30 30),(R (R Z5094 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5450 u22 22) u27 27) u91 91) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1193 87),Z6870,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u112 (R u109 Z2357 109) 112),Z3616⟩,⟨⟨(R u87 Z345 87),(R (R Z5749 u120 120) u127 127),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1498,(R (R (R Z7334 u16 16) u30 30) u88 88),Z1498,Z1498⟩,Z2628,Z3868⟩,⟨⟨(R u109 Z657 109),(R (R Z6254 u16 16) u92 92),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1866,(R Z7674 u88 88),Z1866,Z1866⟩,Z2859,(R (R (R Z4909 u27 27) u78 78) u91 91)⟩,⟨⟨Z993,(R Z6574 u30 30),Z993,Z993⟩,(R u8 Z2062 8),Z3339,(R (R (R (R Z5137 u27 27) u78 78) u91 91) u127 127)⟩⟩,⟨⟨⟨Z149,(R Z5609 u96 96),Z149,Z149⟩,⟨(R Z1278 u27 27),Z7010,(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u49 Z2505 49),Z3671⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5816 u126 126) u127 127),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z7389 u16 16),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,(R Z2677 u120 120),(R (R Z4074 u27 27) u91 91)⟩,⟨⟨Z751,Z6342,Z751,Z751⟩,⟨(R u109 Z1918 109),(R Z7755 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2968 u60 60),(R Z4990 u127 127)⟩,⟨⟨Z1009,Z6678,Z1009,Z1009⟩,Z2178,Z3451,(R (R Z5176 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5267 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R Z6781 u88 88),Z1077,Z1077⟩,(R (R (R u107 Z2241 107) u108 108) u111 111),Z3501⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z5670 u27 27) u91 91) u96 96) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1323,(R Z7196 u74 74),Z1323,Z1323⟩,(R u49 Z2530 49),Z3765⟩,⟨⟨(R u43 Z521 43),Z6050,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1768,(R Z7459 u30 30),Z1768,Z1768⟩,Z2748,(R (R (R Z4321 u22 22) u27 27) u91 91)⟩,⟨⟨(R Z904 u22 22),Z6438,(R Z904 u22 22),(R Z904 u22 22)⟩,Z1986,(R u45 Z3108 45),(R (R Z5063 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5378 u96 96) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1144 u88 88),(R (R Z6839 u30 30) u92 92),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2324 109),Z3581⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z5696 u27 27) u91 91) u126 126),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1435 u27 27) u60 60),(R (R Z7263 u30 30) u74 74),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,(R u49 Z2579 49),Z3826⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R Z6182 u74 74),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨(R u107 Z1827 107),(R (R Z7644 u88 88) u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u87 Z2829 87),(R (R (R Z4498 u27 27) u91 91) u120 120)⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z6518,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,(R Z2043 u111 111),(R Z3235 u64 64),(R (R Z5117 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5484 u22 22) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z6892 u30 30),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u45 (R u43 Z2395 43) 45),Z3632⟩,⟨⟨(R u8 Z356 8),(R (R Z5766 u96 96) u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1515,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1515,Z1515⟩,Z2647,Z3876⟩,⟨⟨(R u109 Z664 109),(R Z6282 u16 16),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1876,(R Z7679 u88 88),Z1876,Z1876⟩,(R u49 Z2902 49),(R (R Z4917 u78 78) u120 120)⟩,⟨⟨Z997,(R Z6590 u30 30),Z997,Z997⟩,(R u112 Z2077 112),Z3393,(R Z5141 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z5624 u127 127),Z175,Z175⟩,⟨Z1290,(R Z7110 u88 88),Z1290,Z1290⟩,(R u113 Z2511 113),Z3680⟩,⟨⟨(R u65 Z443 65),(R Z5962 u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1630,(R Z7423 u88 88),Z1630,Z1630⟩,(R u49 Z2688 49),(R Z4120 u127 127)⟩,⟨⟨(R Z772 u111 111),(R Z6366 u30 30),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1943,(R Z7782 u30 30),Z1943,Z1943⟩,Z2982,(R (R Z4994 u27 27) u91 91)⟩,⟨⟨Z1031,Z6702,Z1031,Z1031⟩,(R (R Z2205 u74 74) u108 108),Z3456,(R (R (R Z5192 u78 78) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5309 u120 120) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,(R Z6794 u88 88),Z1126,Z1126⟩,(R u45 Z2300 45),Z3519⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5678 u27 27) u91 91) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R (R (R Z7229 u30 30) u74 74) u88 88),Z1342,Z1342⟩,(R u113 Z2550 113),Z3774⟩,⟨⟨(R u107 Z551 107),Z6110,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1775,(R Z7506 u88 88),Z1775,Z1775⟩,Z2779,(R Z4467 u127 127)⟩,⟨⟨(R Z908 u22 22),(R (R Z6458 u30 30) u88 88),(R Z908 u22 22),(R Z908 u22 22)⟩,Z1990,(R u109 Z3150 109),(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5433 u22 22) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1185 87),(R Z6850 u30 30),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R (R u109 Z2328 109) u111 111),Z3591⟩,⟨⟨(R u8 Z302 8),(R (R (R (R Z5707 u27 27) u91 91) u126 126) u127 127),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1477,(R Z7301 u16 16),Z1477,Z1477⟩,(R u113 Z2603 113),Z3830⟩,⟨⟨Z618,(R (R Z6198 u30 30) u74 74),Z618,Z618⟩,⟨Z1841,(R (R Z7652 u30 30) u88 88),Z1841,Z1841⟩,Z2843,(R (R (R Z4508 u27 27) u91 91) u126 126)⟩,⟨⟨(R u87 Z968 87),(R Z6538 u92 92),(R u87 Z968 87),(R u87 Z968 87)⟩,(R Z2048 u111 111),Z3318,(R (R (R Z5127 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5589 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1219,(R (R Z6923 u16 16) u30 30),Z1219,Z1219⟩,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3652⟩,⟨⟨(R u8 Z363 8),(R (R Z5773 u96 96) u127 127),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z7364 u16 16) u30 30),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,(R Z2653 u60 60),Z3880⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z6310 u92 92),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1885 u108 108),(R Z7695 u92 92),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R u113 Z2937 113),(R Z4927 u96 96)⟩,⟨⟨Z1001,Z6610,Z1001,Z1001⟩,(R u109 (R u107 Z2129 107) 109),Z3412,(R (R Z5150 u78 78) u96 96)⟩⟩,⟨⟨⟨Z187,(R (R Z5654 u27 27) u91 91),Z187,Z187⟩,⟨(R Z1304 u91 91),Z7146,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u113 Z2515 113),Z3707⟩,⟨⟨Z466,Z5978,Z466,Z466⟩,⟨Z1678,(R Z7434 u92 92),Z1678,Z1678⟩,(R u113 Z2708 113),(R (R (R Z4143 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z776 u111 111),Z6382,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1959,(R Z7788 u30 30),Z1959,Z1959⟩,(R Z2997 u126 126),(R (R (R Z5000 u27 27) u91 91) u126 126)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z6723,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u43 Z2218 43),Z3463,(R Z5237 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5352 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1130,Z6812,Z1130,Z1130⟩,(R u45 Z2311 45),Z3525⟩,⟨⟨(R u8 Z249 8),(R (R (R Z5683 u27 27) u91 91) u120 120),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z7242 u74 74),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,(R u113 Z2554 113),Z3800⟩,⟨⟨Z579,(R Z6134 u30 30),Z579,Z579⟩,⟨Z1781,(R Z7535 u30 30),Z1781,Z1781⟩,(R (R Z2786 u120 120) u126 126),(R (R Z4480 u27 27) u91 91)⟩,⟨⟨Z924,(R Z6474 u88 88),Z924,Z924⟩,Z1994,(R Z3179 u64 64),(R Z5077 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1189 87),Z6857,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 Z2337 45),Z3611⟩,⟨⟨(R u87 Z340 87),(R (R Z5713 u96 96) u120 120),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1491 u30 30),(R (R Z7323 u16 16) u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2614 113),Z3854⟩,⟨⟨(R u45 Z628 45),(R Z6222 u74 74),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1856,(R (R Z7657 u30 30) u88 88),Z1856,Z1856⟩,Z2850,(R (R (R Z4512 u27 27) u91 91) u127 127)⟩,⟨⟨Z989,(R Z6554 u92 92),Z989,Z989⟩,Z2055,Z3324,(R (R (R Z5131 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5594 u27 27) u91 91) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z6974 u88 88),Z1254,Z1254⟩,(R u49 Z2493 49),Z3658⟩,⟨⟨(R u8 Z372 8),(R (R (R Z5788 u96 96) u126 126) u127 127),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1575,(R Z7377 u16 16),Z1575,Z1575⟩,(R u124 Z2668 124),Z3884⟩,⟨⟨(R Z746 u16 16),Z6326,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1890,(R (R Z7737 u30 30) u92 92),Z1890,Z1890⟩,Z2953,(R Z4958 u22 22)⟩,⟨⟨Z1005,Z6638,Z1005,Z1005⟩,Z2155,Z3434,(R (R Z5163 u78 78) u126 126)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z5659 u27 27) u91 91) u120 120),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1309,(R (R Z7177 u16 16) u74 74),Z1309,Z1309⟩,(R u113 Z2519 113),Z3715⟩,⟨⟨Z475,(R Z5994 u30 30),Z475,Z475⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7444 u30 30) u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2718 113),(R (R Z4181 u78 78) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6402 u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1967,Z7803,Z1967,Z1967⟩,(R (R Z3021 u27 27) u60 60),(R Z5014 u96 96)⟩,⟨⟨(R (R Z1063 u22 22) u23 23),Z6740,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R u43 Z2224 43),Z3488,(R (R Z5250 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19219 ok19219)
