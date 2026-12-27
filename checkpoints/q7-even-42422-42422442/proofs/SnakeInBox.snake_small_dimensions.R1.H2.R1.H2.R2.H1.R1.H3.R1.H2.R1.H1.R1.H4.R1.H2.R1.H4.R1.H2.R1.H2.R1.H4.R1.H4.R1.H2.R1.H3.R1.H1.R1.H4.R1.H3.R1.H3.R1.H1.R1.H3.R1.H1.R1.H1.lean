import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s38733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 1153014972625010702) (lf 57349)) (node (lf 11879669903) (lf 900806791724777496) (lf 1153055660595642472) (lf 11879669903)) (node (lf 62127843434573) (lf 112161729740876) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 1062965520469164052) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9195012228) (lf 89620801110040) (lf 1044931881311469616) (lf 9195012228)) (node (lf 1499191) (lf 112158642372632) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 1135007170112225334) (lf 1728711) (lf 1728711)) (node (lf 68727597867123) (lf 1071979318270083114) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 945853788350218387) (lf 10939777064) (lf 8707800041680603316260) (lf 945853788350218387)) (node (lf 869299194036617376) (lf 7600959365160463040542) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1153045214564909264) (lf 1135017065716875336) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304157569248) (lf 6493884492663606050824) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1368227) (lf 105564056043584) (lf 1153052358302613552) (lf 1368227)) (node (lf 119311039013001) (lf 105561572507688) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 1004396184519131144) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211569) (lf 9002893888271801679880) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3178861) (lf 9003056021156922195982) (lf 1204363)) (node (lf 16040386703) (lf 123151745089560) (lf 16040386703) (lf 16040386703)) (node (lf 7584096337) (lf 123156846067808) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 1004393987374891044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 113262784528408) (lf 129753110380604) (lf 13624270987)) (node (lf 100617327796375) (lf 131949449314328) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967257) (lf 7822347334334842257472) (lf 8120967257) (lf 8120967257)) (node (lf 8523817079) (lf 1062972119417978928) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691192343) (lf 131954482970736) (lf 936839987327369254) (lf 3691192343)) (node (lf 97926681079912863791333380) (lf 8855364983772758523934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1080976068808933452) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 792721504474628104) (lf 3482023) (lf 3482023))) (node (node (lf 10847144912192706764834) (lf 1135017070347386952) (lf 1098992670636671056) (lf 10847144912192706764834)) (node (lf 13758980235) (lf 1135020364117164072) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582820) (lf 1099000913752653832) (lf 131957033582820) (lf 131957033582820)) (node (lf 3326269) (lf 6493893502061884063756) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 747687708834709540) (lf 13221568645)) (node (lf 16174817457) (lf 864791188308672536) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898653896) (lf 7600959378354602573878) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107217) (lf 950352991003951142) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5301723143) (lf 900827138461597726) (lf 1071984265401319528) (lf 5301723143)) (node (lf 173731159212093) (lf 1134993975837786142) (lf 173731159212093) (lf 173731159212093)) (node (lf 614427) (lf 9298239982621621616704) (lf 614427) (lf 614427)) (node (lf 8523833459) (lf 17181696184) (lf 8523833459) (lf 8523833459))) (node (node (lf 2080595987) (lf 1080971125167358006) (lf 1153029268155433002) (lf 2080595987)) (node (lf 5302181895) (lf 1134993975838441502) (lf 5302181895) (lf 5302181895)) (node (lf 7047258149) (lf 1080977168723214414) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 1153011673687425032) (lf 3293461) (lf 3293461))) (node (node (lf 57727649128457) (lf 954876383787122766) (lf 1062977062656868412) (lf 57727649128457)) (node (lf 114912724082829) (lf 138546921832488) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 1044957718492545036) (lf 16040943787) (lf 16040943787)) (node (lf 3375433) (lf 828759097855049740) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 1044926383753330726) (lf 11208302727)) (node (lf 16308920467) (lf 105561169854488) (lf 16308920467) (lf 16308920467)) (node (lf 1098997070630109332) (lf 9298086854736732602422) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132506789224625) (lf 950356289807319082) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219407) (lf 100060054863912) (lf 828759099465662500) (lf 5436219407)) (node (lf 12819292319) (lf 7600878300367170224158) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 9298086864632337252424) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 140751650029648) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 105014166282383) (lf 918841539252813888) (lf 1062946276330930224) (lf 105014166282383)) (node (lf 99135754527527676485877828) (lf 918834384642424872) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 1135030259722158176) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 7674647250169005228040) (lf 3260709) (lf 3260709))) (node (node (lf 130304007577771) (lf 123158389522528) (lf 1153035866970128452) (lf 130304007577771)) (node (lf 100949364644900102929465414) (lf 1080969475228827712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 1004417075643023374) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539279) (lf 1153049057351761932) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 90119) (lf 3539297) (lf 936849887092932622) (lf 90119)) (node (lf 16040468647) (lf 1008893184392282136) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192783) (lf 1008919577772163150) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 116009618112550) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13422895238) (lf 11544059928) (lf 140749300826160) (lf 13422895238)) (node (lf 11437512784544503578646) (lf 113257751363608) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023647) (lf 8265042170506912530496) (lf 2023647) (lf 2023647)) (node (lf 68727597867093) (lf 140752455024682) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243006692703223812) (lf 107215270019136) (lf 8781695104366632828964) (lf 1243006692703223812)) (node (lf 1153027619828400288) (lf 900806794946347038) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9445746397715736690848) (lf 927853681478058060) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 141303352131776) (lf 1152998479547695112) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 55528088969221) (lf 927851485340483656) (lf 1153051258925187122) (lf 55528088969221)) (node (lf 7969930299079227113608) (lf 1080973869248479272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642341) (lf 116010825875464) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195187) (lf 8781587002582412951560) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1089541) (lf 3309933) (lf 792721505279934484) (lf 1089541)) (node (lf 1071953479747289230) (lf 8456044568) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573321) (lf 138550008840312) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913457) (lf 1004399484933111844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5167489035) (lf 131952334995480) (lf 140750240350270) (lf 5167489035)) (node (lf 9076653869361651925142) (lf 8456699928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901657) (lf 9298086860234290741312) (lf 8120901657) (lf 8120901657)) (node (lf 16577880247) (lf 1099000916437008432) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546515) (lf 138551552737404) (lf 8560226090190170095654) (lf 10671546515)) (node (lf 125908377215173) (lf 8265096195010743402526) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 112158642733132) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 936836692550746120) (lf 3244301) (lf 3244301))) (node (node (lf 15503646887) (lf 954875284275494988) (lf 1071986466035187820) (lf 15503646887)) (node (lf 1679437) (lf 116556286296104) (lf 1679437) (lf 1679437)) (node (lf 131957033566408) (lf 1004384090159480844) (lf 131957033566408) (lf 131957033566408)) (node (lf 3440961) (lf 8781289767206029213708) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3178869) (lf 936838893184614436) (lf 11074183301)) (node (lf 1378131176212152338) (lf 954863182198259736) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1728707) (lf 900819989085880374) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 116009617293350) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113810124955787) (lf 1008895937332641822) (lf 1099008062188847212) (lf 113810124955787)) (node (lf 1564735) (lf 900814494077878302) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1135012667670364224) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 127557509644348) (lf 2072827) (lf 2072827))) (node (node (lf 1310868) (lf 1135007172595253302) (lf 1153049059365027882) (lf 1310868)) (node (lf 13490512007) (lf 105564659515432) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 8855446078252865290324) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 8560036922513145774088) (lf 3473689) (lf 3473689))) (node (node (lf 1342130965958639626) (lf 1135020368882270286) (lf 1099008059235991612) (lf 1342130965958639626)) (node (lf 130306155323589) (lf 927841590339813430) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722712141) (lf 140752454778892) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490121) (lf 936849886958714892) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 140748629737510) (lf 13355835527)) (node (lf 12013838485) (lf 927851479636181016) (lf 12013838485) (lf 12013838485)) (node (lf 729111) (lf 954863184614424630) (lf 729111) (lf 729111)) (node (lf 9445818464107209818288) (lf 116009885728810) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5436219401) (lf 109964249595944) (lf 936849888569327652) (lf 5436219401)) (node (lf 35738356260913) (lf 819742001653530654) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827023) (lf 954873080219074632) (lf 1827023) (lf 1827023)) (node (lf 139105000128748) (lf 1071984269629177960) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 8191210140627843072142) (lf 954870336271843392) (lf 8560172052492199690288) (lf 8191210140627843072142)) (node (lf 99135754527527676485861384) (lf 1080963973643681832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 131949852033136) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 936849886690279432) (lf 3211559) (lf 3211559))) (node (node (lf 97318390243469) (lf 123158389571680) (lf 1153055658179723332) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 918844286689706056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 140751649488910) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490133) (lf 738678309348737038) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 1062927584633257998) (lf 1106053)) (node (lf 12819194023) (lf 86869874556952) (lf 12819194023) (lf 12819194023)) (node (lf 62127843418185) (lf 1008922876307046484) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 122607358967856) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 100066497314840) (lf 104465953980478) (lf 2885787659)) (node (lf 105015777091763) (lf 1080980466318344216) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023575) (lf 900825487046672448) (lf 2023575) (lf 2023575)) (node (lf 13724936103172250566740) (lf 122607358148656) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1220755) (lf 113261241720910) (lf 1153014974235623462) (lf 1220755)) (node (lf 614467) (lf 7822338308443889827870) (lf 614467) (lf 614467)) (node (lf 876647) (lf 8855392030659290234956) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 7010402333927667777544) (lf 3195139) (lf 3195139))) (node (node (lf 10773348921001831055364) (lf 1080973874818842696) (lf 140750240546878) (lf 10773348921001831055364)) (node (lf 8560262142083443753096) (lf 927853678659469352) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 1004407179635572744) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326259) (lf 8781695088973470040072) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 7674638249566820237332) (lf 2483134469)) (node (lf 1450033) (lf 112161729380376) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 7527136373262611120182) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722499121) (lf 950373881590972452) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13758472331) (lf 138551552344088) (lf 1071964474192019524) (lf 13758472331)) (node (lf 12819259563) (lf 864777994169024542) (lf 12819259563) (lf 12819259563)) (node (lf 761931) (lf 954868682172563520) (lf 761931) (lf 761931)) (node (lf 13872496543863466164312) (lf 1071979318806954034) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159239) (lf 878307492667850806) (lf 8781695105466144456742) (lf 12282159239)) (node (lf 8412670172896167502018) (lf 954849990877544478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 9298113889528636407886) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 1098966279136378888) (lf 3408145) (lf 3408145))) (node (node (lf 22542605918217) (lf 112158239719459) (lf 936853181466918972) (lf 22542605918217)) (node (lf 59928820162573) (lf 123153356161064) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960523) (lf 950352989259120652) (lf 7449960523) (lf 7449960523)) (node (lf 3547567) (lf 101165808320524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3342709) (lf 140748495519780) (lf 1006706695)) (node (lf 12282388627) (lf 1135007169977434136) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 7822338321638029361206) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 950373881725190182) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706439) (lf 107212987891742) (lf 6494001601647080685604) (lf 13892706439)) (node (lf 69823216672799) (lf 1008900885134966814) (lf 69823216672799) (lf 69823216672799)) (node (lf 137453853360330) (lf 8855355999663247949896) (lf 137453853360330) (lf 137453853360330)) (node (lf 68727732019261) (lf 134154579509308) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1302559) (lf 100066497904694) (lf 1153019372953288752) (lf 1302559)) (node (lf 57729259987013) (lf 116559775957032) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 9298239993616737894484) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 7674611221371986198536) (lf 3408159) (lf 3408159))) (node (node (lf 11611234443) (lf 116559172272212) (lf 7674728344649111994430) (lf 11611234443)) (node (lf 1062963875027697860) (lf 100067101835318) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429734148749317144652) (lf 1004393985898496014) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3440973) (lf 1062926485121630220) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1062942981286101034) (lf 1122313)) (node (lf 16443187365) (lf 109959216431128) (lf 16443187365) (lf 16443187365)) (node (lf 581655) (lf 1008906380142968886) (lf 581655) (lf 581655)) (node (lf 111830139851395719213236274) (lf 1004410480452206634) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1225023082331226124) (lf 116561319460904) (lf 140749837729828) (lf 1225023082331226124)) (node (lf 106115691389089) (lf 7527136360068471586846) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 1008916275747618888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 1071986468652433516) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123708011454623) (lf 1080969474624847936) (lf 8781587024572645507120) (lf 123708011454623)) (node (lf 114912455614601) (lf 900825483422728232) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 1004380791356112904) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 1098979473275912200) (lf 3326247) (lf 3326247))) (node (node (lf 792728653582860428) (lf 138551552344184) (lf 8781713142954398154832) (lf 792728653582860428)) (node (lf 8781650092566125297862) (lf 1080973873275338824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127393965) (lf 950356288330924052) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490135) (lf 882793497424855054) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 8707800029585975410702) (lf 1138823)) (node (lf 16040583339) (lf 109955994943512) (lf 16040583339) (lf 16040583339)) (node (lf 7583965261) (lf 116559776301140) (lf 7583965261) (lf 7583965261)) (node (lf 16040943823) (lf 17181179987) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 105557613084696) (lf 134152767930484) (lf 9597722763)) (node (lf 135802505339063) (lf 1080987063388209176) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385289) (lf 8855355995265201438784) (lf 5973385289) (lf 5973385289)) (node (lf 16443547861) (lf 950373882396278832) (lf 16443547861) (lf 16443547861))) (node (node (lf 1745045) (lf 123156845821987) (lf 1153018272770555942) (lf 1745045)) (node (lf 1613893) (lf 9298077834343338311710) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 8855446073854818779212) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 7674512142180183867400) (lf 3285391) (lf 3285391))) (node (node (lf 15369281669) (lf 109964249989192) (lf 140750643200068) (lf 15369281669)) (node (lf 5167996939) (lf 1135019264605519912) (lf 5167996939) (lf 5167996939)) (node (lf 108807456308923179341512744) (lf 1044951121154342920) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178813) (lf 720654015100207116) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 7674728321559367811092) (lf 4630814725)) (node (lf 7583834161) (lf 131952938975256) (lf 7583834161) (lf 7583834161)) (node (lf 1008921229322191048) (lf 8855301946572114755638) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488242360368) (lf 1062972118612672548) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 918828891447050372) (lf 107213927727134) (lf 1071971071261786192) (lf 918828891447050372)) (node (lf 16778772650) (lf 954849988058611742) (lf 16778772650) (lf 16778772650)) (node (lf 680011) (lf 1008911877701107776) (lf 680011) (lf 680011)) (node (lf 1693419988130267224) (lf 129756533555308) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1261056275853262868) (lf 954870335600754742) (lf 1153018273038991402) (lf 1261056275853262868)) (node (lf 8412670172895966150788) (lf 1008893186406088734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 9298167932724164952142) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 828752500516749320) (lf 3522833) (lf 3522833))) (node (node (lf 57727112241161) (lf 1135019267223158860) (lf 1044949469739221052) (lf 57727112241161)) (node (lf 100344827885064449117683724) (lf 1135039055815114792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 122604942229516) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 7674584201973245181964) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 101166211137574) (lf 4764852231)) (node (lf 16308920467) (lf 927847081589604376) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771141) (lf 9298077847537477845046) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347121) (lf 1062972118746890278) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3288457229) (lf 11544059944) (lf 8781397866791225835556) (lf 3288457229)) (node (lf 12953575607) (lf 94568604221470) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 7822347338732888768584) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675216444) (lf 1062965523690389572) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399830) (lf 900825489529700416) (lf 1062950678941237296) (lf 10551960982613777399830)) (node (lf 57729796874309) (lf 138550008840232) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1135023662786642004) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 7674638242969750470664) (lf 3522847) (lf 3522847))) (node (node (lf 1400971) (lf 116561319805012) (lf 1153051259730493502) (lf 1400971)) (node (lf 1062963875027648652) (lf 918839888643194944) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104396091627) (lf 116008006680590) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359055) (lf 1153029266142167052) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2751668233) (lf 3473791) (lf 96767761154096) (lf 2751668233)) (node (lf 134152768077988) (lf 954875276826345496) (lf 134152768077988) (lf 134152768077988)) (node (lf 1827033) (lf 9298239977124063477814) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 1044957720505810986) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 10939727912) (lf 1153025969217847332) (lf 3422724115)) (node (lf 106115288670369) (lf 8855301933377975222302) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345441489) (lf 9298239987019668127816) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304224686305) (lf 140753327874156) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 319523) (lf 107215269593152) (lf 8781695110963702595632) (lf 319523)) (node (lf 114912455598217) (lf 1008911876090232872) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 950349690455752712) (lf 16577847527) (lf 16577847527)) (node (lf 3260715) (lf 140746615652360) (lf 3260715) (lf 3260715))) (node (node (lf 1062944631225090188) (lf 86864103194648) (lf 1153055658985029712) (lf 1062944631225090188)) (node (lf 8781650092016033906830) (lf 927853684967718988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368015970476) (lf 950373880517230612) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3473755) (lf 7674584203072756809742) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 828759097989267470) (lf 90117)) (node (lf 16040468651) (lf 918821190502694936) (lf 1153052362329145452) (lf 16040468651)) (node (lf 5436465229) (lf 1135019267827138636) (lf 5436465229) (lf 5436465229)) (node (lf 62129856897103) (lf 1062972117538930708) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 109960357789828) (lf 107212987154456) (lf 1062946279820984368) (lf 109960357789828)) (node (lf 34638307680295) (lf 954876376337989656) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 7527172407557188288576) (lf 2023635) (lf 2023635)) (node (lf 66528306159701) (lf 1098994318964588586) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 13087260712) (lf 8781587017975575740452) (lf 1220629)) (node (lf 1153027620231119024) (lf 7822320294045380313118) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1013431976446263456) (lf 7822347340931912024140) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 141304157569216) (lf 828739306377019400) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1400995) (lf 105561572532288) (lf 1153055656837546032) (lf 1400995)) (node (lf 128107132035209) (lf 918844280247222312) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 950356287525617672) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 1153029265873731592) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3195245) (lf 1153051256509267982) (lf 1597579)) (node (lf 16040583311) (lf 131948911853592) (lf 16040583311) (lf 16040583311)) (node (lf 114912858317001) (lf 131952939040880) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946257) (lf 950352990869733412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624500363) (lf 116559171977240) (lf 17181179964) (lf 13624500363)) (node (lf 135802505322663) (lf 1135039055815114776) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288921) (lf 8265069192104676802624) (lf 6510288921) (lf 6510288921)) (node (lf 8121147495) (lf 1071972721602969648) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080563219) (lf 11544060024) (lf 1062940778772791334) (lf 2080563219)) (node (lf 97926681115941660810297348) (lf 927828392710619166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 9298239989218691383372) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 101165808287752) (lf 3514795) (lf 3514795))) (node (node (lf 10847144904496058220550) (lf 109962102554696) (lf 140751448506448) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 113258154016808) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461640) (lf 140751649439752) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3350935) (lf 828740406157099020) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 792723705108496420) (lf 10000375941)) (node (lf 132504104607917) (lf 900819985864507416) (lf 132504104607917) (lf 132504104607917)) (node (lf 696403) (lf 7822320307239519846454) (lf 696403) (lf 696403)) (node (lf 132507192107185) (lf 1004396186532397094) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5301854223) (lf 918841536971112478) (lf 1099005863165591656) (lf 5301854223)) (node (lf 173731159212093) (lf 86869874638878) (lf 173731159212093) (lf 173731159212093)) (node (lf 1007643) (lf 1080969472141819968) (lf 1007643) (lf 1007643)) (node (lf 8523833451) (lf 116011630624828) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080595979) (lf 100066497855542) (lf 8560226092389193351210) (lf 2080595979)) (node (lf 98531217785703672605851654) (lf 86869875294238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 1135020364117508174) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 6494001586253917896712) (lf 3375385) (lf 3375385))) (node (node (lf 1400875) (lf 1008919579315667022) (lf 1071984262045827132) (lf 1400875)) (node (lf 130305886871749) (lf 864791195556511798) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 1071979316256817164) (lf 15772246187) (lf 15772246187)) (node (lf 3408201) (lf 7674638245168773726220) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 1062940782262845478) (lf 13355786375)) (node (lf 12416606373) (lf 1135012667535654936) (lf 12416606373) (lf 12416606373)) (node (lf 1098995421161226388) (lf 927841587252805686) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419117745) (lf 1004399485335765034) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288440841) (lf 107214597963816) (lf 7674638258362913259556) (lf 3288440841)) (node (lf 1564831) (lf 7822239229252087496734) (lf 1564831) (lf 1564831)) (node (lf 1040479) (lf 927851482857455688) (lf 1040479) (lf 1040479)) (node (lf 141304224719085) (lf 140752455336016) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999887088878010510) (lf 927847087293972544) (lf 140749300006960) (lf 999887088878010510)) (node (lf 99135164195684672269221896) (lf 927841584031383592) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 123153759010912) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 101164197052424) (lf 3309861) (lf 3309861))) (node (node (lf 95119232770189) (lf 1135030262339436640) (lf 1153049061109858372) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 105564659974208) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 1044957718626762766) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375445) (lf 1153051256375050252) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155655) (lf 3162467) (lf 1098979473678565390) (lf 155655)) (node (lf 12819243151) (lf 1080950779503951896) (lf 12819243151) (lf 12819243151)) (node (lf 6510223439) (lf 113261241368654) (lf 6510223439) (lf 6510223439)) (node (lf 13503584177088541573222) (lf 122606687879206) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13422895236) (lf 11543273496) (lf 1044932980823097394) (lf 13422895236)) (node (lf 11437512780695877238806) (lf 1135020364117164056) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826967) (lf 8855337980866691924032) (lf 1826967) (lf 1826967)) (node (lf 66528306045013) (lf 116010826203184) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1243039678253408274) (lf 109962706837576) (lf 1153049058962374692) (lf 1243039678253408274)) (node (lf 1597507) (lf 9298059819944828796958) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 9298086866831360507980) (lf 843877) (lf 843877)) (node (lf 1157563658807279808) (lf 720654014831771656) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1315073083908046852) (lf 954873083104755784) (lf 1153055656971763762) (lf 1315073083908046852)) (node (lf 8560226109437932765320) (lf 109959216431144) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129454227529) (lf 101164197339144) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227955) (lf 9002947931467330224136) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409359877) (lf 3342701) (lf 936836693356052500) (lf 1409359877)) (node (lf 1071961176731369614) (lf 100067101294616) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132505178595529) (lf 11543756920) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 122607895871524) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5167489029) (lf 131954482479128) (lf 936856485370658884) (lf 5167489029)) (node (lf 9076653868811560468630) (lf 138546921832472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 927847084810944576) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 140751649767472) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 11543756835) (lf 8707800042780114944038) (lf 12282159251)) (node (lf 117111478853765) (lf 8855392005370522796062) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1135019264740130892) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 1044923083607834632) (lf 3293453) (lf 3293453))) (node (node (lf 15503515783) (lf 1008918477656555596) (lf 1099008063799459948) (lf 15503515783)) (node (lf 59928551710789) (lf 1135023662652096552) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 122606285062156) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 1152999579327774732) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3228021) (lf 1044925284241702948) (lf 13221666949)) (node (lf 1378164161762451490) (lf 1008906378532012056) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 1990867) (lf 9298059833138968330294) (lf 1990867) (lf 1990867)) (node (lf 141303419363537) (lf 122606687060006) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13892706443) (lf 1008913529518686238) (lf 140753327358060) (lf 13892706443)) (node (lf 35738356211743) (lf 918828892587393054) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 7600977402648716738632) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 129756532932668) (lf 2056435) (lf 2056435))) (node (node (lf 1310860) (lf 1135007169977540662) (lf 1153051258388316202) (lf 1310860)) (node (lf 15503843527) (lf 109962706092072) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 1008922872817385556) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 8781397851398063046664) (lf 3490073) (lf 3490073))) (node (node (lf 1342130965958639626) (lf 113262784921678) (lf 140753326932028) (lf 1342130965958639626)) (node (lf 114912724033677) (lf 954863188104085558) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930661) (lf 950340894765252622) (lf 68727060930661) (lf 68727060930661)) (node (lf 3539273) (lf 1062950676525318156) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 792727003643379754) (lf 11208417415)) (node (lf 16443138213) (lf 954873077803057176) (lf 16443138213) (lf 16443138213)) (node (lf 679959) (lf 9298113876334496874550) (lf 679959) (lf 679959)) (node (lf 9445818464106941382832) (lf 950363986388828202) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1225005487863463944) (lf 112161125400616) (lf 1044936279626416164) (lf 1225005487863463944)) (node (lf 175926223028284) (lf 9297978755151535980574) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826975) (lf 9298113886230101524552) (lf 1826975) (lf 1826975)) (node (lf 140754468897004) (lf 1099005866588143720) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 999903581552427150) (lf 1008911880586788928) (lf 1153029268558086192) (lf 999903581552427150)) (node (lf 114912455614661) (lf 100063611633704) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 1135039055949430896) (lf 7986864231) (lf 7986864231)) (node (lf 3227943) (lf 1044936277747367944) (lf 3227943) (lf 3227943))) (node (node (lf 130304007577765) (lf 131954482544752) (lf 8707908152260916215888) (lf 130304007577765)) (node (lf 131405666967755) (lf 927851485944463432) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057627309) (lf 950350790772703252) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539285) (lf 792721504877281294) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 7674701296663068655630) (lf 1138821)) (node (lf 11476983951) (lf 11543052312) (lf 11476983951) (lf 11476983951)) (node (lf 5436448841) (lf 1080980470345105492) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058063) (lf 14161477792) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2885804043) (lf 100060054863896) (lf 114361558630480) (lf 2885804043)) (node (lf 101717107957927) (lf 116556286296088) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002143725928598) (lf 7600977398250670227520) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662549) (lf 1004407182319927344) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408787) (lf 113262785298510) (lf 828759099599880230) (lf 14295408787)) (node (lf 1614019) (lf 8265060166213724373022) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 954875279242330188) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 7674485120582419595272) (lf 3219847) (lf 3219847))) (node (node (lf 1315106069256880132) (lf 109959216431139) (lf 936856486981271620) (lf 1315106069256880132)) (node (lf 1663051) (lf 954875276826345512) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 950367282642059272) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 1153049057083326472) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 1153018271562596372) (lf 4630618117)) (node (lf 4362477609) (lf 113261241024536) (lf 4362477609) (lf 4362477609)) (node (lf 132506252353741) (lf 7600923349557583544374) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 1004417077119418404) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11610988677) (lf 10939777048) (lf 140750643003460) (lf 11610988677)) (node (lf 16845791403) (lf 900806791724859422) (lf 16845791403) (lf 16845791403)) (node (lf 1007709) (lf 9298113881832055013440) (lf 1007709) (lf 1007709)) (node (lf 1693419988264583272) (lf 14161477692) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 819742003734659206) (lf 918834390481076278) (lf 1153049059096592422) (lf 819742003734659206)) (node (lf 7822338331541218279556) (lf 8855446048566051340318) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 954876379156611150) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 140748226887688) (lf 3440913) (lf 3440913))) (node (node (lf 57727112241189) (lf 112161125761100) (lf 1062953972912341052) (lf 57727112241189)) (node (lf 59928551661581) (lf 1135030259721961512) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 1004396184787566604) (lf 7449960491) (lf 7449960491)) (node (lf 3178821) (lf 936836692819181580) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 765703206855852070) (lf 2617319431)) (node (lf 16308953267) (lf 100064014286872) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 8265060179407863906358) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 1004417077253636134) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892837519) (lf 1134996726899245086) (lf 828753601907441700) (lf 13892837519)) (node (lf 12953575607) (lf 1080958479173025822) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 918844283200045128) (lf 6510321749) (lf 6510321749)) (node (lf 68727329366077) (lf 1004417078864248894) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 34636696870935) (lf 100064014393398) (lf 855785096081817648) (lf 34636696870935)) (node (lf 40136939708425) (lf 123156845821992) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1080980467258097748) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 1153014972222357512) (lf 3440927) (lf 3440927))) (node (node (lf 15772000427) (lf 116561319755860) (lf 8781587032269226901566) (lf 15772000427)) (node (lf 936861435992506508) (lf 1135007173199233078) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13429788193594314408012) (lf 950352989393338382) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3457357) (lf 140746884087820) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1677795335) (lf 3383707) (lf 140748898172970) (lf 1677795335)) (node (lf 16443187349) (lf 1135017065582231576) (lf 16443187349) (lf 16443187349)) (node (lf 974871) (lf 9298167919530025418806) (lf 974871) (lf 974871)) (node (lf 16577896691) (lf 950373881993625642) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225023082331226120) (lf 123151745089571) (lf 936838887815741476) (lf 1225023082331226120)) (node (lf 141300197744825) (lf 7600923336363444011038) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 9298167929425630068808) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 1099008065611399276) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15101075617) (lf 1080969471201927232) (lf 9002947953457562779696) (lf 15101075617)) (node (lf 128106595147913) (lf 918839882200645672) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 950340894362599432) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 140749837500424) (lf 3162411) (lf 3162411))) (node (node (lf 1062946280693907620) (lf 10939777144) (lf 9003074071839315427408) (lf 1062946280693907620)) (node (lf 8191291231262545068174) (lf 109962706485320) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167116) (lf 1004399483859370004) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3539287) (lf 936836692953399310) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 8781587005880947834894) (lf 1204359)) (node (lf 16040419471) (lf 112155286634520) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192777) (lf 1080987067414872160) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 17181597856) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 107215269134360) (lf 17181376672) (lf 11476770955)) (node (lf 101717107859607) (lf 123153356161048) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 918839885153534016) (lf 8120901717) (lf 8120901717)) (node (lf 1135041812513980628) (lf 1044951123838697520) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14295408773) (lf 123156846370912) (lf 936849888703545382) (lf 14295408773)) (node (lf 46734412161093) (lf 918821193858514974) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1008918474770874444) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 738678308946083848) (lf 3293443) (lf 3293443))) (node (node (lf 1026915284114751620) (lf 1135017065582231587) (lf 1044949475108126800) (lf 1026915284114751620)) (node (lf 5302214667) (lf 112158642372648) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404873) (lf 1044957718224109576) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195197) (lf 6051171644292049518604) (lf 3195197) (lf 3195197)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 1153035863748902932) (lf 9463472261)) (node (lf 1369155863667154984) (lf 11543707672) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1080978823360118984) (lf 864791192066850870) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13577312604388730732592) (lf 1071979317867429924) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1171471) (lf 819744752982736926) (lf 1098992669026058320) (lf 1171471)) (node (lf 16778674346) (lf 1008893184392364062) (lf 16778674346) (lf 16778674346)) (node (lf 1007699) (lf 9298167925027583557696) (lf 1007699) (lf 1007699)) (node (lf 2056315) (lf 130856850489454) (lf 2056315) (lf 2056315))) (node (node (lf 10330573011789929414664) (lf 1008906378532012067) (lf 140749837778986) (lf 10330573011789929414664)) (node (lf 1630279) (lf 1080950780041494558) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1008919574685155406) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 7674584199774221926408) (lf 3178773) (lf 3178773))) (node (node (lf 26940786647049) (lf 1135019269370642508) (lf 1062963868517138492) (lf 26940786647049)) (node (lf 100344827939109294114947084) (lf 131949851967528) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 950363984375562252) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 1153011673955860492) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 91270203015206) (lf 4765048839)) (node (lf 12282388627) (lf 954868679756480536) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 918834387998048310) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 1071979318001647654) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435940877) (lf 13087637544) (lf 1153012775078117412) (lf 5435940877)) (node (lf 106115691372703) (lf 7084369466302363254814) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369941) (lf 8265069196502723313736) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050138345532) (lf 1062972120760156228) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960982613777399822) (lf 900825483422752832) (lf 1071957878195994672) (lf 10551960982613777399822)) (node (lf 44535120437257) (lf 11543756840) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1080987063925211232) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 8560081958509419560968) (lf 3178789) (lf 3178789))) (node (node (lf 1925291) (lf 1080987063388209187) (lf 1153052359242137662) (lf 1925291)) (node (lf 1695823) (lf 927847087897952320) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 1004407180038225934) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408207) (lf 8707800028486463782924) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4899151881) (lf 3506559) (lf 855780696961564720) (lf 4899151881)) (node (lf 134152768077972) (lf 1008918473160097816) (lf 134152768077972) (lf 134152768077972)) (node (lf 1777863) (lf 1080963974583681078) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 1062965521945559082) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 13087211560) (lf 7674728330355460833316) (lf 10134659219)) (node (lf 141300197695665) (lf 864777997927317534) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709622460577) (lf 1080973870188331080) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304224686273) (lf 140753462091886) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 352291) (lf 1135012670153392192) (lf 1153049059767681072) (lf 352291)) (node (lf 128107668906181) (lf 1080969471201902632) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1004392885984198664) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 7674701293364533772296) (lf 3309867) (lf 3309867))) (node (node (lf 1062946280693858444) (lf 94568603435032) (lf 8781713156148537688168) (lf 1062946280693858444)) (node (lf 1712209) (lf 954875282731991116) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 1004417076045676564) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3318163) (lf 1153011674090078222) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 7674638246268285353998) (lf 155653)) (node (lf 12819243175) (lf 927828389891653656) (lf 1153055660864077932) (lf 12819243175)) (node (lf 53331750412361) (lf 112161729790028) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 116009483894820) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 109960357789828) (lf 13086556184) (lf 1071953479075741744) (lf 109960357789828)) (node (lf 11437260579116744491030) (lf 1008919572671741976) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728663) (lf 7600959383852160712768) (lf 1728663) (lf 1728663)) (node (lf 68727329415253) (lf 1099000916034355242) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46730922074131) (lf 107214598930486) (lf 1153035864822644772) (lf 46730922074131)) (node (lf 1153027620231119008) (lf 8265042151815214858270) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564909216) (lf 8265069198701746569292) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304157438144) (lf 7010393326728413020168) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1466531) (lf 107215269642304) (lf 1062947375842558002) (lf 1466531)) (node (lf 128107668906121) (lf 927851479636181032) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 1004399483054063624) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260721) (lf 8560226073697495678984) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 3244397) (lf 1153055654555844622) (lf 1597587)) (node (lf 855780697633505422) (lf 8053391384) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085573325) (lf 1135039059036438640) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946225) (lf 1004396186398179364) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 909820592747806859) (lf 116561319460888) (lf 936853186835775550) (lf 909820592747806859)) (node (lf 7010591510958326464662) (lf 131949851967512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 8855365002464456196160) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 1071979318672736304) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080563207) (lf 13087637624) (lf 7674701309857208188966) (lf 2080563207)) (node (lf 97926681115943859833552900) (lf 9298086841542593069086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1080976069211586636) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 87970057519112) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912192639614982) (lf 109964250038344) (lf 1062977067757174888) (lf 10847144912192639614982)) (node (lf 13893197963) (lf 1008922871206674472) (lf 13893197963) (lf 13893197963)) (node (lf 128108541542600) (lf 140752454746120) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375425) (lf 7010402336126691033100) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 101166076919844) (lf 11074117765)) (node (lf 131954281685164) (lf 918834384642424856) (lf 131954281685164) (lf 131954281685164)) (node (lf 942163) (lf 8265042165009354391606) (lf 942163) (lf 942163)) (node (lf 141303419363561) (lf 1004399485067329574) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961593097067773902854) (lf 927848736225869854) (lf 140753058922600) (lf 9961593097067773902854)) (node (lf 21207416893) (lf 819749700785061918) (lf 21207416893) (lf 21207416893)) (node (lf 104576584825608356753915930) (lf 1135012667536113728) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599027) (lf 116012436029500) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805747853) (lf 107214598504502) (lf 8707800044979138199594) (lf 10805747853)) (node (lf 13893181639) (lf 1134993975972691998) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 113258154360910) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 828753600028393480) (lf 3408153) (lf 3408153))) (node (node (lf 163830118498314) (lf 113260637388878) (lf 140753058463804) (lf 163830118498314)) (node (lf 112713566560397) (lf 900819992575541302) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1099000914021089292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424585) (lf 1153018271025725452) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 1071947981517602854) (lf 10134610055)) (node (lf 12416606357) (lf 105561572507672) (lf 12416606357) (lf 12416606357)) (node (lf 729159) (lf 8265096208204882935862) (lf 729159) (lf 729159)) (node (lf 9445818464107210014896) (lf 950357389318963242) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5435924489) (lf 105564055535656) (lf 8560081973902582349860) (lf 5435924489)) (node (lf 12819292319) (lf 8264961087021922041886) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 8265096218100487585864) (lf 778271) (lf 778271)) (node (lf 140754468946164) (lf 1062977069569114216) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 999903581619609750) (lf 927848738507571264) (lf 1153025970023153712) (lf 999903581619609750)) (node (lf 99135754527523827993837576) (lf 954863182198259752) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449944167) (lf 1135030259856408672) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 855785093397463048) (lf 3326245) (lf 3326245))) (node (node (lf 130303739125925) (lf 1135030264486920288) (lf 9003074065242245660740) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 1135012670757371968) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 1062972117136277518) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391829) (lf 1153052355886694412) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3195235) (lf 140749837549582) (lf 155659)) (node (lf 16040583345) (lf 86869471903768) (lf 16040583345) (lf 16040583345)) (node (lf 7583965263) (lf 1135020367338766414) (lf 7583965263) (lf 7583965263)) (node (lf 13503521126143666995278) (lf 116009886548010) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1138699) (lf 13087637528) (lf 140749435043890) (lf 1138699)) (node (lf 11437512784544503480342) (lf 113258154016792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023623) (lf 900825486644019264) (lf 2023623) (lf 2023623)) (node (lf 13724936103172250681444) (lf 122607895969840) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1243039678052057092) (lf 109964250415176) (lf 1153051257985663012) (lf 1243039678052057092)) (node (lf 565315) (lf 900806795349000222) (lf 565315) (lf 565315)) (node (lf 876645) (lf 927853681880711244) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 6493893499862860808200) (lf 3162371) (lf 3162371))) (node (node (lf 1315106069458231330) (lf 954873085252239432) (lf 129754720993340) (lf 1315106069458231330)) (node (lf 8560262138234951729288) (lf 1135017065582231592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500738633) (lf 122607895642120) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277107) (lf 1153035862943596552) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 1044923084413141012) (lf 2483101701)) (node (lf 1071961176731336846) (lf 105564659515416) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132506252353743) (lf 138550008856700) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 122606552842276) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1207006482449645572) (lf 13087211544) (lf 1044942876427747396) (lf 1207006482449645572)) (node (lf 12953526455) (lf 94568603516958) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 8265096213702441074752) (lf 14564368585) (lf 14564368585)) (node (lf 135805928259766) (lf 140752455073840) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10671546503) (lf 11544060030) (lf 1153035864956862502) (lf 10671546503)) (node (lf 125907571875973) (lf 954849990474891294) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 8265096221399022469198) (lf 1925315) (lf 1925315)) (node (lf 3293455) (lf 1062937482117349384) (lf 3293455) (lf 3293455))) (node (node (lf 1035927981061849222) (lf 1008918479804039244) (lf 140753327554668) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 116556688949288) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1004392886252634124) (lf 7449976939) (lf 7449976939)) (node (lf 3506497) (lf 747685508469276684) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3277173) (lf 1062939682751217700) (lf 13221798021)) (node (lf 1378164161560985618) (lf 1080963973643681816) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1728659) (lf 900819989488533558) (lf 1728659) (lf 1728659)) (node (lf 141303419363505) (lf 1004407181648838694) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671480967) (lf 1080953531370700830) (lf 140753461575790) (lf 10671480967)) (node (lf 69823350956087) (lf 927836091842150430) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 7822338331533634011208) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 129757338239036) (lf 2056427) (lf 2056427))) (node (node (lf 1212556) (lf 1135014320695902262) (lf 1153055656434892842) (lf 1212556)) (node (lf 13893165191) (lf 112161729380392) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 1008922873220038740) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 1153012773199069192) (lf 3522841) (lf 3522841))) (node (node (lf 1342130965958639626) (lf 1008922877850550356) (lf 140753461166140) (lf 1342130965958639626)) (node (lf 130306155323533) (lf 1008906383632629814) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 122606285078542) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375437) (lf 140749837533196) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 936842191719497770) (lf 13356032135)) (node (lf 16443138197) (lf 1008916274136809496) (lf 16443138197) (lf 16443138197)) (node (lf 778263) (lf 954863185017077814) (lf 778263) (lf 778263)) (node (lf 9445818463007429755056) (lf 1004407181917274154) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1225023080049508360) (lf 112163272884264) (lf 1062950678135930916) (lf 1225023080049508360)) (node (lf 175926223028272) (lf 819742002056183838) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 954873080621727816) (lf 1843297) (lf 1843297)) (node (lf 69826975227967) (lf 1099005867393450088) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12953329823) (lf 1008913531800387648) (lf 8560226095687728234544) (lf 12953329823)) (node (lf 128106595147973) (lf 1135007169977434152) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 138546921832568) (lf 7449927719) (lf 7449927719)) (node (lf 3260711) (lf 1062950676256882696) (lf 3260711) (lf 3260711))) (node (node (lf 130304007577741) (lf 1135039060579942512) (lf 8781695128555888640080) (lf 130304007577741)) (node (lf 131405666967695) (lf 954873083708735560) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 950352989795991572) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359063) (lf 101165808336910) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1153025967741452302) (lf 1335429)) (node (lf 16040419495) (lf 100059182333976) (lf 16040419495) (lf 16040419495)) (node (lf 62128917192781) (lf 116559776251988) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 14966784160) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 107214597963800) (lf 127555698163816) (lf 2885902347)) (node (lf 105015777091751) (lf 1135023662652096536) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 7822338327135587500096) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 950367285326413872) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220741) (lf 116559776604244) (lf 7674638259462424887334) (lf 1220741)) (node (lf 1630403) (lf 8855355976573503766558) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 9298113888429124780108) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 1152999579059339272) (lf 3252619) (lf 3252619))) (node (node (lf 11611185285) (lf 109962102505544) (lf 1062957276547874884) (lf 11611185285)) (node (lf 5302231115) (lf 1008918473160097832) (lf 5302231115) (lf 5302231115)) (node (lf 66527500509225) (lf 950373879711924232) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424567) (lf 1153051256106614792) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 936849887495585812) (lf 2483200005)) (node (lf 62126769446953) (lf 116559775957016) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 7822284278442500816950) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 1044951123033391140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758472325) (lf 13087260696) (lf 1044949473497514064) (lf 13758472325)) (node (lf 12752142506) (lf 918821190502776862) (lf 12752142506) (lf 12752142506)) (node (lf 761883) (lf 954868682575216704) (lf 761883) (lf 761883)) (node (lf 1693419988264583256) (lf 116011631575108) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261021641035644936) (lf 918841538581725238) (lf 1153051258119880742) (lf 1261021641035644936)) (node (lf 8412634141899923931268) (lf 1008893186003435550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 8855446074954330406990) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 6125057697579801018376) (lf 3457297) (lf 3457297))) (node (node (lf 26940786663433) (lf 112158239719491) (lf 936856480001851452) (lf 26940786663433)) (node (lf 100344827939109294114947140) (lf 123153758814248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 1004399483322499084) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 1044923083876270092) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 792724804620124198) (lf 4764803079)) (node (lf 1466515) (lf 900825483422728216) (lf 1466515) (lf 1466515)) (node (lf 102762089264516544363790356) (lf 8855355989767643299894) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 1044957720237375526) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 927828394254614662) (lf 1135014319085289502) (lf 7674593222366639472676) (lf 927828394254614662)) (node (lf 1581247) (lf 94568604172318) (lf 1581247) (lf 1581247)) (node (lf 6510321741) (lf 9298077857433082495048) (lf 6510321741) (lf 6510321741)) (node (lf 68726792364093) (lf 1062972120357503038) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 34636696838159) (lf 107214598553654) (lf 936849889374634032) (lf 34636696838159)) (node (lf 57729796874311) (lf 131952938975272) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 1135023662652391508) (lf 15638241445) (lf 15638241445)) (node (lf 3473695) (lf 828759097586614280) (lf 3473695) (lf 3473695))) (node (node (lf 11611234443) (lf 1135023667417153620) (lf 1153035866567475262) (lf 11611234443)) (node (lf 1062963875027697804) (lf 100067101884470) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13429788191944845590604) (lf 1004396184921784334) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3490125) (lf 7674701295563557027852) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1677795333) (lf 3408255) (lf 801737501433020464) (lf 1677795333)) (node (lf 16443023509) (lf 109959619084312) (lf 16443023509) (lf 16443023509)) (node (lf 103367511432038938879508502) (lf 1008906380545622070) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 1004417077522071594) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225023082331209736) (lf 123156241842216) (lf 1062939679261163556) (lf 1225023082331209736)) (node (lf 106115691323553) (lf 7822284265248361283614) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348688) (lf 1008916276150272072) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884494345342271550) (lf 1099008066416705644) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 123158188531870) (lf 1080971125838446656) (lf 1153035865627951152) (lf 123158188531870)) (node (lf 119311039013061) (lf 927847081589604392) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 1004384089891045384) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 936823494652952584) (lf 3195179) (lf 3195179))) (node (node (lf 8707655931444491223180) (lf 13087260792) (lf 1153051260938453072) (lf 8707655931444491223180)) (node (lf 8781650092566125297806) (lf 1135017068803883080) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167084) (lf 116008409333780) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359067) (lf 1098966279539032078) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 9002947934765865107470) (lf 1335431)) (node (lf 12819161231) (lf 113254932480024) (lf 12819161231) (lf 12819161231)) (node (lf 6510223433) (lf 123156846018656) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796814) (lf 17181179999) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13624254603) (lf 109964249595928) (lf 114359947362364) (lf 13624254603)) (node (lf 135802102669479) (lf 1135030259721961496) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 9298077853035035983936) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 1044957720908464176) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 123158389948512) (lf 1044936279760633894) (lf 1237015)) (node (lf 55531042086981) (lf 7822347315643144585246) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 9298167931624653324364) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 747685508200841224) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 1135017068199903304) (lf 1062963873617641552) (lf 1368103)) (node (lf 13893214411) (lf 1008919572671741992) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 1062972116733624328) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244349) (lf 6124958620587021942796) (lf 3244349) (lf 3244349)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 1153051256911921172) (lf 10000343173)) (node (lf 12953460909) (lf 138550008840216) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069898670284) (lf 9298023804341949300790) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107241) (lf 140751649669156) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080497675) (lf 878301993499017246) (lf 140751448309840) (lf 2080497675)) (node (lf 137451705614506) (lf 1080950779504033822) (lf 137451705614506) (lf 137451705614506)) (node (lf 679963) (lf 1008911878103760960) (lf 679963) (lf 679963)) (node (lf 8523849851) (lf 134154580066420) (lf 8523849851) (lf 8523849851))) (node (node (lf 1261056275853262856) (lf 1008913531129298998) (lf 936842186350624810) (lf 1261056275853262856)) (node (lf 5302198343) (lf 9298239963929923944478) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 1080977168320561230) (lf 7852597349) (lf 7852597349)) (node (lf 3227925) (lf 8560027915313891016712) (lf 3227925) (lf 3227925))) (node (node (lf 57727649128485) (lf 112161125810252) (lf 1071971067906097212) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 138546787581992) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 1004407179904008204) (lf 16846282987) (lf 16846282987)) (node (lf 3293511) (lf 7674593209172499939340) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 3473785) (lf 882796797167697958) (lf 9597689991)) (node (lf 16308953267) (lf 1008911876090232856) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070630109380) (lf 8855364996966898057270) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419314385) (lf 1098994318696153126) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3288457225) (lf 100059182333987) (lf 7674611236765148987428) (lf 3288457225)) (node (lf 12953575583) (lf 7379517371482252951582) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 8855365006862502707272) (lf 8389369933) (lf 8389369933)) (node (lf 141304224768245) (lf 1099000917779185732) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 10551960982613777367054) (lf 900827140743299136) (lf 140749837828144) (lf 10551960982613777367054)) (node (lf 57729259970569) (lf 864791188308672552) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 9298240000213807661152) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 1153018270757289992) (lf 3195173) (lf 3195173))) (node (node (lf 97318390292645) (lf 1080987066810892384) (lf 1153055657777070142) (lf 97318390292645)) (node (lf 61028331806791) (lf 954868685662224448) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639725) (lf 950367283044712462) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440975) (lf 8781587004781436207116) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4899282953) (lf 3539327) (lf 882802294725836848) (lf 4899282953)) (node (lf 134152365310100) (lf 112158239719448) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023641) (lf 1135007169977974838) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 1062972119015325738) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 138549404860456) (lf 1153029267752779812) (lf 12013707411)) (node (lf 141300197695649) (lf 9298023791147809767454) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345441441) (lf 1135017065582624840) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304224555201) (lf 5239505895649074839560) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 417827) (lf 1135014321366990912) (lf 8781713125362212110384) (lf 417827)) (node (lf 119310502109321) (lf 105561169854504) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 1004393985495842824) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 1153025967338799112) (lf 3326251) (lf 3326251))) (node (node (lf 11879669927) (lf 819741997224149016) (lf 1153051262549065832) (lf 11879669927)) (node (lf 44535523156041) (lf 1008918478260535372) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007367613317292) (lf 1044951121959649300) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3375457) (lf 7674593210272011567118) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 1153018271159943182) (lf 548869)) (node (lf 11879637135) (lf 954849988058529816) (lf 1153055660998295662) (lf 11879637135)) (node (lf 5436465225) (lf 954876382243618894) (lf 5436465225) (lf 5436465225)) (node (lf 69826438324303) (lf 122606553661476) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 109960357789828) (lf 11543011352) (lf 1098975076840013872) (lf 109960357789828)) (node (lf 11437512784544503578662) (lf 1080977167783411736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827015) (lf 7822320312737077985344) (lf 1827015) (lf 1827015)) (node (lf 68727597867109) (lf 140751649718314) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46730922074117) (lf 105564660326464) (lf 8707908128071660404772) (lf 46730922074117)) (node (lf 1153027620231053472) (lf 8855337962174994251806) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1153045214564843680) (lf 8855365009061525962828) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1157563658807279808) (lf 7674476113383164837896) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1351717) (lf 918844288233209928) (lf 8707800049377184710706) (lf 1351717)) (node (lf 8560262142083443769540) (lf 954873077803057192) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243913) (lf 101164197240840) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162419) (lf 8707800026287440527368) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3260781) (lf 747685509006147604) (lf 7158066364012550996100)) (node (lf 1071961176731369638) (lf 138546786926616) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178595533) (lf 131952939090032) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 950356289404665892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155085) (lf 123158389325848) (lf 1062953976402378814) (lf 1155085)) (node (lf 9076653869361651925158) (lf 138546787581976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 927847084408291392) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 1098994319367241776) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691241495) (lf 138550009159804) (lf 1153025969352065062) (lf 3691241495)) (node (lf 117111747322053) (lf 927828393113272350) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1135019264605880396) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 882793497022201864) (lf 3178765) (lf 3178765))) (node (node (lf 12282290311) (lf 954875282128011340) (lf 140753059119208) (lf 12282290311)) (node (lf 8634004080183119200394) (lf 1080980466318344232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033582792) (lf 1004380791624548364) (lf 131957033582792) (lf 131957033582792)) (node (lf 3408193) (lf 7674485122781442850828) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 882795697656070180) (lf 13221601413)) (node (lf 1466419) (lf 927841584031383576) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 8855337975369133785142) (lf 1745107) (lf 1745107)) (node (lf 132507192074449) (lf 122607895887910) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671480971) (lf 954870333990141982) (lf 1071986464424575084) (lf 10671480971)) (node (lf 173731159212093) (lf 864785697058848798) (lf 173731159212093) (lf 173731159212093)) (node (lf 1827019) (lf 105561572966464) (lf 1827019) (lf 1827019)) (node (lf 16980599019) (lf 122609505796156) (lf 16980599019) (lf 16980599019))) (node (node (lf 10738630796) (lf 1135007169977434147) (lf 1153035865225297962) (lf 10738630796)) (node (lf 15503794375) (lf 100067101294632) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 1135020364251758670) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 7674593206973476683784) (lf 3424537) (lf 3424537))) (node (node (lf 163834346430498) (lf 113262784872526) (lf 1071986461069115452) (lf 163834346430498)) (node (lf 130305886871693) (lf 918834391085056054) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 140751649472524) (lf 1941613) (lf 1941613)) (node (lf 3457353) (lf 882806691430170636) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 1098969579281874982) (lf 11208351879)) (node (lf 16443187379) (lf 918844280247222296) (lf 16443187379) (lf 16443187379)) (node (lf 974937) (lf 8855392018564662329398) (lf 974937) (lf 974937)) (node (lf 8892402629997261095088) (lf 116010826154026) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436219405) (lf 107215269134376) (lf 1153018272636338212) (lf 5436219405)) (node (lf 1581121) (lf 8855256897381701435422) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 8855392028460266979400) (lf 1843423) (lf 1843423)) (node (lf 140754468946156) (lf 1062977070374420584) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 999903581619609742) (lf 954868685058244672) (lf 7674728336952530599984) (lf 999903581619609742)) (node (lf 99135754527527676485877768) (lf 1008906378532012072) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 1135039055815180400) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 882806691161735176) (lf 3162407) (lf 3162407))) (node (node (lf 130303739125901) (lf 123153758814243) (lf 1153051260133146692) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 105564660023360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 1071979316391034894) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473749) (lf 1153055654421626892) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 936826793187835918) (lf 77978150488493595035746308)) (node (lf 16040468623) (lf 1134993975837704216) (lf 16040468623) (lf 16040468623)) (node (lf 53331750395977) (lf 113261241417806) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 116010289201200) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1006739467) (lf 100059182293016) (lf 12349341756) (lf 1006739467)) (node (lf 93696104730988573316399126) (lf 1008922871206674456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1630359) (lf 9298059838636526469184) (lf 1630359) (lf 1630359)) (node (lf 13724936101522781798484) (lf 116010288382000) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1243039678253408260) (lf 112163273670732) (lf 1153055656032239652) (lf 1243039678253408260)) (node (lf 581699) (lf 7600977379558972555294) (lf 581699) (lf 581699)) (node (lf 942181) (lf 8265096220299510841420) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 828740405888663560) (lf 3187075) (lf 3187075))) (node (node (lf 10773348921001831055364) (lf 1008916280780783688) (lf 134152767569980) (lf 10773348921001831055364)) (node (lf 8560262142083443769480) (lf 109959619084328) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 122604673794056) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 8707908112678497615880) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409392645) (lf 3211631) (lf 1153011674492731412) (lf 1409392645)) (node (lf 1071961176328683662) (lf 109962706092056) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085556937) (lf 7379562420672666271798) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695729) (lf 1004407181514620964) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11610988683) (lf 138549404860440) (lf 1062957274937262148) (lf 11610988683)) (node (lf 12886417590) (lf 819741997224230942) (lf 12886417590) (lf 12886417590)) (node (lf 15101272265) (lf 8855392024062220468288) (lf 15101272265) (lf 15101272265)) (node (lf 66528440393833) (lf 1004410480989077554) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282224791) (lf 13087637630) (lf 8707908129171172032550) (lf 12282224791)) (node (lf 125908377247941) (lf 9298113863140357341214) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 954876378753957966) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 1071944681372106760) (lf 3375377) (lf 3375377))) (node (node (lf 26940786663461) (lf 1080976073842098252) (lf 140753461772398) (lf 26940786663461)) (node (lf 44535388872717) (lf 1080987063388209192) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 1004393985764278284) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 792721504743063564) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3309941) (lf 1071946882005975076) (lf 1105927)) (node (lf 1499315) (lf 100063611633688) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 7600977392753112088630) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 950367284655325222) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113810124955783) (lf 1080971123556745246) (lf 140753864228980) (lf 113810124955783)) (node (lf 69823350956063) (lf 954857689606422558) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 8265060189303468556360) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 130856849883196) (lf 2072701) (lf 2072701))) (node (node (lf 10738630796) (lf 100064014286883) (lf 7674647272159237783600) (lf 10738630796)) (node (lf 1646665) (lf 113261241024552) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1080980466855444564) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 828755799051681800) (lf 3359007) (lf 3359007))) (node (node (lf 1417387) (lf 1080980471888609364) (lf 140753863868476) (lf 1417387)) (node (lf 130305886822541) (lf 1080963977670688822) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788193594314408036) (lf 1004392886386851854) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391821) (lf 936825693676208140) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 1044928582776586282) (lf 7305658333200028598407)) (node (lf 12416491669) (lf 1080973869248479256) (lf 12416491669) (lf 12416491669)) (node (lf 974919) (lf 8855446061760190873654) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 950367284923760682) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389090457404407816) (lf 113260637044776) (lf 1098979475154960420) (lf 10035389090457404407816)) (node (lf 106115691389105) (lf 7379562407478526738462) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 8855446071655795523656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 140753059438696) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15100813471) (lf 1080969471201902627) (lf 8707800048277673082928) (lf 15100813471)) (node (lf 110514274869385) (lf 100064014286888) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1004379691844468744) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 1071957875511640072) (lf 3309863) (lf 3309863))) (node (node (lf 130303739076749) (lf 131954482593904) (lf 1153049061915164752) (lf 130303739076749)) (node (lf 113813078204559) (lf 1008916279237279816) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 1004396185324437524) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424599) (lf 855771899660582926) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 8560226076996030562318) (lf 1597573)) (node (lf 12819193999) (lf 105557411561496) (lf 12819193999) (lf 12819193999)) (node (lf 6510223437) (lf 1135023665873649748) (lf 6510223437) (lf 6510223437)) (node (lf 16175194319) (lf 122609506451536) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 105557411520536) (lf 129754721419372) (lf 5033517067)) (node (lf 105015777091735) (lf 116556688949272) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288981) (lf 8265060184905422045248) (lf 6510288981) (lf 6510288981)) (node (lf 16980549845) (lf 1004410480854859824) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295408773) (lf 116561320181844) (lf 8560081975002093977638) (lf 14295408773)) (node (lf 1663171) (lf 918821193455861790) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 954875279644983372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 828743704423596040) (lf 3260675) (lf 3260675))) (node (node (lf 15369347237) (lf 109959216431171) (lf 1098986073566904388) (lf 15369347237)) (node (lf 7181279307) (lf 112158239719464) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487820840) (lf 1004417075240370184) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506487) (lf 1153055654153191432) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 1062930883168141332) (lf 4630683653)) (node (lf 7583703081) (lf 123156845821976) (lf 7583703081) (lf 7583703081)) (node (lf 8855446076609906966728) (lf 8265006136212335362102) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510795824) (lf 1044957720103157796) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758734477) (lf 89620801191966) (lf 1062963872007028816) (lf 13758734477)) (node (lf 16778772658) (lf 927828389891735582) (lf 16778772658) (lf 16778772658)) (node (lf 778315) (lf 8855446067257749012544) (lf 778315) (lf 778315)) (node (lf 1693419988264484952) (lf 127558315606120) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10330573011789929414664) (lf 927848737836482614) (lf 7674638261661448142890) (lf 10330573011789929414664)) (node (lf 8412670170696942895236) (lf 9298167906335885885470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1008919574282502222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 6493992579054663139336) (lf 3490065) (lf 3490065))) (node (node (lf 57727649128487) (lf 112163273244748) (lf 1062957271447273532) (lf 57727649128487)) (node (lf 100344237589254090412032012) (lf 131949449314344) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 116010825908236) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 140748226920460) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617368583) (lf 3408249) (lf 801732003874881574) (lf 2617368583)) (node (lf 1990835) (lf 918839882200645656) (lf 1990835) (lf 1990835)) (node (lf 102762974726248130400632852) (lf 918834387595395126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 1062965521677123622) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1006739465) (lf 107212987940894) (lf 8560036937906308562980) (lf 1006739465)) (node (lf 12953575583) (lf 1135001674701570078) (lf 12953575583) (lf 12953575583)) (node (lf 8389402717) (lf 918844283602698312) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 1071979319612260414) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960965571011592206) (lf 900825483422728227) (lf 1044936280431722544) (lf 10551960965571011592206)) (node (lf 57729259986953) (lf 11543707688) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 116556689244244) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 7231916385199915925512) (lf 3490079) (lf 3490079))) (node (node (lf 15772000427) (lf 116559172321364) (lf 1153049060707205182) (lf 15772000427)) (node (lf 1062962225558880396) (lf 900825490133680192) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429788193594314358860) (lf 1004399483456716814) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3539277) (lf 7674728317161321299980) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4899020805) (lf 3441023) (lf 101166882226224) (lf 4899020805)) (node (lf 101167016476820) (lf 927853678659469336) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777875) (lf 1080963974181027894) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 1044951123436044330) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 131954482479144) (lf 7674701308757696561188) (lf 1204243)) (node (lf 141300197744801) (lf 8265006123018195828766) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457315920) (lf 1080973869785677896) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 115457101795695841518534718) (lf 140753327775852) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 303139) (lf 105564055994432) (lf 8707908134668730171440) (lf 303139)) (node (lf 128107132035269) (lf 954868679756480552) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 116009215262728) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 1062924286098374664) (lf 3244331) (lf 3244331))) (node (node (lf 1062946280693907596) (lf 138551552360572) (lf 1153052360450097232) (lf 1062946280693907596)) (node (lf 8781650092566125265038) (lf 109962706534472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855504637150434525356) (lf 1004410478975811604) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3391835) (lf 140748226936846) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1153035863346249742) (lf 1597575)) (node (lf 16040583335) (lf 116553870016536) (lf 16040583335) (lf 16040583335)) (node (lf 7583965257) (lf 1135030262943416416) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 17181696160) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 112163272884248) (lf 127554087092284) (lf 11476787339)) (node (lf 105015642841255) (lf 123153758814232) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 918839885556187200) (lf 6510288969) (lf 6510288969)) (node (lf 8121147507) (lf 1062965522348212272) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080579607) (lf 131952939393136) (lf 140749837746214) (lf 2080579607)) (node (lf 46734412128261) (lf 8265069173412979130398) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 1008918475173527628) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 765699906710355976) (lf 3350935) (lf 3350935))) (node (node (lf 10846928731713944436742) (lf 1135017065582231619) (lf 1071971072872398928) (lf 10846928731713944436742)) (node (lf 15772262603) (lf 113257751363624) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 1071979315988381704) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277117) (lf 6272532573176966791180) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 1153055654958497812) (lf 11074084997)) (node (lf 16174686381) (lf 11543756824) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898670280) (lf 864791192469504054) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363565) (lf 140752454975524) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080497671) (lf 878307491057238046) (lf 1062977066146562152) (lf 2080497671)) (node (lf 21206925373) (lf 86869471985694) (lf 21206925373) (lf 21206925373)) (node (lf 1007691) (lf 1080969471739166784) (lf 1007691) (lf 1007691)) (node (lf 8389615731) (lf 17181597880) (lf 8389615731) (lf 8389615731))) (node (node (lf 1261056275853246472) (lf 1080963977066709046) (lf 1062942977796046890) (lf 1261056275853246472)) (node (lf 6912860231) (lf 1080950780444147742) (lf 6912860231) (lf 6912860231)) (node (lf 7047258181) (lf 9298239990318203011150) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 8781388844198808289288) (lf 3277077) (lf 3277077))) (node (node (lf 57727112224777) (lf 112163273293900) (lf 140751447654460) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 8456699944) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 1004410478438940684) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 7674611223571009454092) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 3506553) (lf 936839992696242214) (lf 10134560903)) (node (lf 133602945163411) (lf 1080969471201902616) (lf 133602945163411) (lf 133602945163411)) (node (lf 972894631594852500) (lf 927841586850152502) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419314353) (lf 140752454991910) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5435940873) (lf 100066497314856) (lf 1153014974101405732) (lf 5435940873)) (node (lf 1564855) (lf 7527091324072197799966) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 927851482454802504) (lf 794719) (lf 794719)) (node (lf 141304224768237) (lf 1071979320820219984) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521357582479) (lf 918839888039215168) (lf 936845484885508144) (lf 88521357582479)) (node (lf 57729796874249) (lf 900819985864507432) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1080987064327864416) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 828760197098258440) (lf 3227941) (lf 3227941))) (node (node (lf 97318390292621) (lf 1080987068958376032) (lf 8707800059272789360708) (lf 97318390292621)) (node (lf 61028331806735) (lf 1008911881190768704) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 950373880114577422) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457359) (lf 1153035863212032012) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40134926082057) (lf 138551552344099) (lf 936845490254381104) (lf 40134926082057)) (node (lf 134152767963284) (lf 1135019264605519896) (lf 134152767963284) (lf 134152767963284)) (node (lf 1777815) (lf 100064014827574) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 1071972721200316458) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 138551552344104) (lf 8560226089090658467876) (lf 12013723795)) (node (lf 141300197630113) (lf 864777998329970718) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345375905) (lf 109959619477576) (lf 141302345375905) (lf 141302345375905)) (node (lf 141303419248833) (lf 720652915320127496) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1351843) (lf 105561572507683) (lf 1153051258790969392) (lf 1351843)) (node (lf 128106595131529) (lf 1135012667535654952) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 950352988990685192) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 7674728314962298044424) (lf 3178801) (lf 3178801))) (node (node (lf 12819243179) (lf 864777994168942616) (lf 1153052362060709992) (lf 12819243179)) (node (lf 53331750412365) (lf 1080976072298594380) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1044957719029415956) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 7674611224670521081870) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p38733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a981c79d05894bf6186845106450ac67ac802f1e760ac40d78f47052606140de8f850aee06b40338f13003e05dc12b826504ce3c647c580350a964c0c7a8819303b61d6c3af853710c6214c2a787730f3a4bf47c3530382ee024c0e292d18eee4856429875f03250ac615893031eb20ac410a82111f123dec7ba92d10c3e48543148f8525a7153c969530581264bea981cf5126061d6c4318773260a024c78982211f124c1e2d9920aa5a34c0c174875d25a208ea982c02f25f63cea158c2b110c61d6c981c02f1e764c041338f8a8673155c0178f3b005200e401a80311efe3c64783831308b60ce2980c1770a960632158c26505623dd2976cf890ada16cc97652ff9f0e3e2490a92e98b5a173a158c02f1e7605dc7ac8f19006a062c3af88530f3a3d1c97482b11ea14ba63b98767038e0714288800903450ac615892e8a5fb00bc79d817725823d441588f7b1eea0ba436982c08e2b1c543af52fb82ee071297cc61f0be54bde2568492a5eb14dc2ed85a0a5e7151c2e752f182ee15040c9406d80da06b2428c04b24a11c7e38f88509037214c40d52ef85aa0ad2953c17b05d24a9a976c17b0ece1dcc0d192eb80120722974d2b71ef54b9e0bd81c48e271da4389877503894b964398854a5c716cc7c4470d8e1a003a388c711001d1cf639e92e190a61e7296fc0f9049906860bc81a103460a0c02b8f7b042e3c4a96ec5650c52165a96dc85310494b663288f8ca59f0c4c19cc3cf06714a16186854908a20c9293fc3c309a100be9678f8b1ed249fc01780491e324b3c7c5804d1efe11440148f6904c63d840be80f925094b5e39d92d590c61e1a95bc2e9057d4a3609e87258e4a1d32017d2cf1f163da4017927f8cde49fa017cf69005e49fe1318f60805f4a3478c817d01f249fc017484f899e0f52424c68f021a1c74427402fa59e3e2c7ba92b71f0e1b4c2a1928d1e322084424868f089e11447bf83130ac20ce41d4802ea56f4a3478c8f69259e3e2c0bf855b033607941318f511ec205ec33780f9049a4adc3c588530eed202e2d685650b9e145c410886310151c5638a879d057d4b4e2bb85a0a58f01a4249484d86260ce238cc8270e324b1a017d2cf1f163dd47c386d30a8600bc4268f58a58f1e7c160484da58e175a3dbc7b710622132411c5cf0476208c968c8650f014b3e1388f68a59b145c3b4886510194b2e38f882aa593218c3b352c78c3e18bc90a8f85258b15c42d0476b8e2a1daa961c77d102b145c38f8814a58316bc0e352bf8be64af62db92bb8b72134295cc6e31f194ade95a81c71e0e16bc0f78f86a56b02440e252b38ed24ac64328774a55f1b4c7ba470f8e1e1e1a956c0f904911c3e3878799057d4aae38c878ca55301140cd52a781220afc0e292a5a5261e62951c17f03354a8632c8f8ca53f09045a44727a5261c9a94ec7690e261dd40e4529b862601342b083348e830c4c0268561066d1c7638e8740a53315540bf819b008a053294bc8492527218c3b9528b8ed24a064328788832b3c1c0a28f28805f00bc9408f68805f4a2c7bf856103d63e1c7ba81e91e0e07747a881950b5e4a3478c928f1ec209ac7c585431f161b4c78c802f012216bc6ca9293252b175405688290e571fec395529386260ea419a8339252312b4230528f805e0c4c048817b01f2072c3b9870f0e4e1cec056810d0752113c19c528d84de3da2945c1e91e0e07747a8809103d63e1c2d7817b076600cc93ac1cb0ee61c3c93a52898e524a1e42987b4a50349f47bf92810052012478c826304e23d847c5817d01f219bc2289285821a49fc39d5283812202b2940d27d1efe05fc0cd826f04c609c429c855b1e323d847c58f751f0e03e4228817d0cde1b4c347884924ff1c3c3c3824ca4fb05fc0268561033549ee412927990a61d7a93bc547006a064a93ac727015917f625585028bf317e428d85fca4e705ec02b81a2a4e31cbc937c8730e9d49b659d80c31a7949ae935926d19a2100c66e526d88321034665526b883e104c2038d06a40f481c900526980a615a40d15267861a00e4192832124ce0d642288f18a4cf3e2c1ac8f80a4cb2ee45db8689174d481e9028621240d498e33b85510d35498635086b724bb0bb442c885b0f511c8e92e8ab316121644583472190ba217c39087230f8e1d2c1b384710275497e41f87c6a4bb497455f858f157949762c98595167516a632e85a78b5214642d34f3d836e06bc79e525b89ce10941ce83f2a4b313a491d525786f60db42494dbd9d2e3a542494dbb9b7636f42495255a49e1872929c2bb07231b34365853687170e4423d838aa4a30c4c22d855d0671493e2df85bd09a149363ff924b90d61f92924c86b0ffd491e1ca83b6a48b0e941fc446d88e611b4378524389d20d141ce842307e54906364923f839e0ae291ec4e7085248ee1a283f6a4730d14273842907e548de273842f0a0148d636486e8a4671394254811f02ba48c609e922f8e9e21cc3a1522d8de248ae3ab9229900e21ea913c5af0b9d48962b285b30c1917b62ee85ed0a6d488e25486b4a4430b2c90c521f8c4e188c8e0521d89be125c26984f2a437135420b84f4a433049c0ac521789aa105c1db52159f123e1c3128f58a427137c21084a309ed484626a84df082e483e25184eea41b0274268520b82f6071a904c177031d) (ReplayFast.packedGroup 6 0x1d7443287810eb6218c3b9800b1e8e001c7bd81770a2a071c7a882151f1218a411d82e91ee9064e0178f3b02ee144c38785390aa6064c01c8f7e8e1f144c7b487131e321c3c38a41959ea2084c78980d903291c569338f61005e3cec0bb875f049a00140c9854b0e291d7e9338f610cde1c561398f8a8e1f06247ac80071ef63dd4174870e8e27144c0058f470aee00bc79d817724ee3e1c96c85a08a27001c7bd81891eb23dd4174871483a7074c29b450b90be0ce6403874a801706247ac802f1e7606bc9338f61000e3dec14181770f721d6c43187670f0e067c00582488563153c2d041c58aa216820d0c55324ae16920c4d2671ec206847c5866f005e3cec2a58177038a3d440c48f47040e144c7898093039a1ddc429875f0f1649420c4c1c51ea2499c7b081a11f1619bc0178f3b000e3dec0bb828304961e34418876d0ef20ac4789820f1f1216cc2b681888563024c02b82b1039907169338f6103423e2c337802f1e76001c7bd8177040207f41018f131e8e3e2414180570ada092c94581a4834300bc79d8713034214e42a385411f0e3e1432a81c503c216ec95c85f4838b1c4c0d080071ef6499c7b0802f1e763d442858f13040e3d1c0e282830eee214c28781770671142e003850b005e3cec38981a10a823e142a38f8701764aec117450b8e26068428580071ef6499c7b0802f1e7605dc1018209041e3d447a38f130506015c049929d03491c4e0038f7b24ce3d840178f3b02ee14442898f4705061e247c48203041e3d44789805701261c4c0d24789805e3cec0bb85131e8e14449338f61000e3dec14185b31ea208047898057034a1da443287890a2a092a289c1fd04124b8c7a841a1800e3dec9338f61005e3cec0bb81a10a260a0c7a38f6903fa08241038f511f123c4c2b280931f0a07343bb92bb10a63e1c3af8f068a27158c2898f8904123d1c2b48f850aa219242d045138a26499c7b0802f1e7605dc2b68f4703fa081c7a88f13012607343bb885306731e2c12541a1805e3cec7b481a1006a09cc78c41a1a4ce3d840178f3b000e3dec0bb81930eb6218c3b38773038e4c2c7a88f4704020a0c9898f1283134bac0d240078312001c7a84189834200bc79d81ff04223d640d78f46800f06840178f3b02ee001c4298777263a3d640d78f47043e087490a4007a4ce3d840178f3b02ee1d7c4078189105608141068f471f1216cc2b68f69000e3e2c78383391f0d001e0bb866f000e064a783c02f1e7605dc93a482b83121e2c3af81a1005e3cec0bb8f59035e3da47a3821f043a3e247898d950efa1e8c4158f071f0e4bfc9578f8b24eb09cc93b8f189e0f499c7b0802f1e7605dc7838f8b0cde49460c9800504993c1e0178f3b02ee0ce619c819283131e2c9338f61005e3cec0bb850f03124b7c78c4189805e3cec2a58f8b0a8e3e1c2a68f7f034206242868177009649441d483cf1e0e024493a41a1805e3cec0bb81a11e8e084410f821d1ea23e247898d950eee214c3af87b8834306847a8802f1e761ee43ba875b1e26218c11192ec800f001c28b41a1a4ce3d8410c8f890ada06849688766a5c3010c01352d3a5c21d7a968c8630eb61ee295dc65525a5499e0c88f68a42b3e247898d958b6607223dcc02f1e7605dc3dc477580ae05dc3ba81a30a1614440c681cb03911dd60bb87670ed2218c432875b0eea063428681c88f730634980818b0a8e3e2c19c8f868f3f0194249464390621e7a0e4c093039107160178f3b02ee0712158c511034906460178f3b262e06447c3802f1e76099c7c5854b02ee064c3af88530f3a4c447ba41cba5261d6a0c8c1cb0321071698393150389072e158802f1e7605dc2db82b30d923d4413282671e323e2c01a854b03261d6c3b188630ff61dcc3dc93071f12190c6ca81ed1e0e072c0e24d95805e3cec7c5854b0bea17e42ac854f07523dfc9338f8483230ac40178f3b1b2a365c0c883a924fe0f1c7bf8f070a9a00e40e59214a5431fec3dc5215805e3cec0bb80ad242a1ca20e5c091011e3d441008f1283230ac40c881e103da0ae47a88f07263a00bc79d803102ee1ddc429875f04ce4aea0c8c1cb0b760ac40178f3b02ee07f410182011e8e3e24789856d00ae4a842fb85390ab2153c7bf8f85007206cc0c881a305df4b243ad41cb839600a47a882b105720bbc968875b10c61dcc98ec02f1e7605dc10692e3038d4b469688f852637153c2fb93198a46168295dcf8b0a96064a177c02f1e7605dc32a86431f0a3e2496885b30eb6218c3b981c683974aec0468f51056200bc79d817705de17e432a86431f0a3e242d981cb0eee214c3af92d1262f00d41328f18a5a300bc9788f3a8bb305dc0c942ef85623d4495d92d11e0e176415882b905de0912968cd951b2e483295dcf51257602e478352bb805e3cec15881770062024495d85f90caa190c7c28f890a824b4295dc02f1e7600c47ba82b11b2a365c36785d9262e4aec2fb5317805e3cec0bb853903264c0e3af885326051766048802f1e7600c40bb86430bc217647c4931725a316cc96881ca878f0f1c2685317805e3cec6ca8d970a9a15047bf8f8524fe19542fb531581263e241078f12878b0f14268531380ae0692988c6d305894c3e2d785d4a61b15cc29b530b841207f47c493071ea14ba631092e89017188440553098692)) (q (ReplayFast.packedGroup 6 0x188436b4b47a496215a3c4c4df0942135c3c44795a2a62d643ca8b57168e1a9494f8aad09ca049c9c1817316a6284c25084d726de13cc4028801100e216c42f87470d6a04f433f868900f64dc2948c44725214e0e5a3929f155a049c509814926df2d1c5ab84a90d4a040c9b793278272142c911529f8f2a05b49938b53253e2d6a993c79502da4c9a9b9c4430636114a9b5c8730f254d1642b86b4a53f1e54509915316b21af41738b57168e1a940a4936f24462154439879310e24dac9a282c916aa1bfc94f8306a6df454c5ac8b570d1248a608c8b50a2a72d6c5a38b570f2a4dbc509816d155a049c0b98b530942137c35282d126e61adc9c182fd0df60bdc17f8b5522a6484c314880524521bd29c1cb57168e1a943ca936f142605cc5a9816d155a128409382d127034dcc911937f8cfe4cb29b9c4df10aa216442f887310b6201c3a788010e96057427b80df02794dbe3ca932716a61bf49b7909aa64f2d6c5ab84a109be2d1c9938aad024e0b440a48103142604e49bf8742a6df4cb49a9c27302914c9e5ab84a10f2a2d1c46c88db09d6052c0a48a130086040c09081390e861d1c439885b0f2621c4400936b243a0b245a8816502ce044c0968099004d49fe96888548fdb21cc3f684748f2b2d6c93f8b59168e2d249a9932702de2ab41658a1302422d5c35286bd24ea21c443b887310b621543a1879526ce4dca93fcb4716924d4c993816f155a0b2c5ab8a1309520abc273936f09fa13fc37c8b55048a2d6c11c915524c23a2c20684190c5a107c2c18b4f169a45645a586c9068a49fc1c3536f968e2d249a9932702de2ab41658b5709ca284c3528b5b265a19fc911938310a94c9e5a38b570d4a2d4c26f84a114260abc090932716b2135c27988051002201c42d885f0e8e488c09c867f0d12040c5a8844708c649f413f5327968e2d4c509932726de2ab45a482cb16a6137c5ad87090d924e049c1c8730e9e21c490c84c3255d4e065ab84a109be1a9442a87fd244613cc33f84d50dd2179c5a6536f968e2d249b78b4714264e04439879302422d5c3528289048e4e0c5ad5385a5c60bb29c1cb471692284c9c0887310e20b8c95786bb056d4e060908b5709421a9442a87430ffa488c0c48139243a19fc03d810326e32d4498e84ad16954c9e5a38a1316ae128426f8b490d4a4dc455682cb265a19fc911885510b221cc42d874f10024c9c90c5371968e0abc9b8537f90e61d3c438921926fb130c93a537b89ce10d42578500a6a72d1c5ab8b4926a62ab40938a13055e12a484d937d26f61be45ad932516b14df65a98b4716924d4c5568b57142612a416584e5024e0524991810310e604e43a787472432216c25a880109e54c9635e9324a6f72d245aa8245047241da9a9cb49055e4d4c5ad47af8f621eba9bcc8790fbf20fc3ef537780f604f29bac6970dc94dce5a38b570d4a284c15784a90272488c081867f04f54dc65a482e323224dbe1668b5aa66313941689330a6db1bc496c84f2a6d7138c5ab86a50de21aec9a082d7023a4da615b9367848e0a229b2c6fd0a094d8e252858f0d6d4d86273816f24a14d7e169830089df127c20d84eea6b70e449ad535d889613429adc2df056e0ae412e9266a6b3171c91a5357883a4d5603d8006a6a72d1c16682e321214d460638026a69f11bc1b3534d85be42a29a5c6bd24e94d262198500a68f01ec09b534589d6138c35386f10dde0b243028b4f01a6059a9a0c4eb26814cc635e933124314d0e24f841d09e14d0616b8164a67f474c08f880902b21d663d88758a67b0a2499dc85b0f294ce609c933790024cd642d8746a66717349025331a45649d2997c113004d1c5638a8158a65b1b24372532b85120b8c12382b6a6531e943d68873100e1d3c4028159264f12d4279507b859a41ec957470f8e1e21c2425c85310954c7e275931ea64b4abc438887326471d0c990d29d02714c7e1718164a63b111c2305317864e117298ac44708b948be4038804811748bc09c4089811200440455313814e0532988c5ff0c714c2e05d80f2a5ff01ec1b152fb842a0ad2976c24f0569492612782b68f1b138c3c642db89d60b6c924478d89e61ff4439874f10e21e32975c2df056d20ae24e844310554aa60a692a904ed4b8e40288070f593c1e78387e4a5bf1af490e927525b31ff4968c87310e14aee36492b98bce1b9a957c4e30d4e0b34378529d8206052293ac4e30d4e0b44378526783b614da928c2e1249304bc0b2521583520aaa8e9c4a309e54496378907b90e221cc3d282ea9f170b3c12282df047241ea7c4c4e70a093e1e1a2838e9ec321ac4344f5186d23d1e3f28f3b90d61f0a78cc443092e115c926921c9e0f21ac43a482b88ae203e09c87b98fca21ac3a2478d82b211cc37847898db213cc3c3d24910d11dce12782a88edb030c0794757900e1d5a3b3c6b50ebf2014403885e8e2b0bac389c74f0e1f21cc3d245138d7a1b620e3c4e70bf9063e01c818e832b12b422f4193864e117a0c4c4a9027901b62a0861f02ee3dec016818f0eba219440c85990ad2159489291d304420374809402f8afe15f4249400b830215fc036400783123d649338f61005e3cec0bb800b1e8e064c7c281bd0f721d6c43187730f0e001c126800d01f24bec0ca8f18800f06247ac802f1e76064c7c281bd0f72) (q (ReplayFast.packedGroup 6 0x40c228814d014e241c0c8803b01020d2402e838702d649f49b84191871e0e2c1a2927d17b609f4205819085232f7c2568bdd145a0abc0368be3094648744028801100e216c42f8747178628b42568bdd243a200442d8747100a201c42f87ff10d61f3c3fe887309a601b425184df17ce1a8435b86b50e9e160c33f8ac700f204d40818451029a029c48382910022006405c85e724690a46516806d00f20a44484c03b0101241e1fd843108564f045ec429188fe11e44838909071649f4023827d03220a44128840b02d6009c0648bdaa79f2f7c9e793d1145a01b45eb8be327a72f9c2ca84a309be1a8435b885910b6200420e84f6a7a312b49ec8bdc97872f842c893d08e9f047c3a782c905a249245e153cf80da28b45f18bdf279e2f94279c4d727aa2f74223846100da128c26f84f3100a2004403885b10be1d1c9e953d5894648744028801100e216c42f874727a94f3e9ec93cea7a34f4435b53d997be134c51684a309be13cc400885b0e8e01b44838079027a04d409081031786093c91453d78aa21a6c29285a08fcb1f9494e845688c319fc08c8460a7ab1a249e9c6b527a311cc9cc53cf9f162f729e6c6b727971a845f343658b2a0d927c5c44702323e2a9e4c5e10d2a1baa9e3c07106320e229dec37309253a9e2288ea6a763160c1c352db89ce10bc281486f89ce18145ed84290a051ed696d87b48fab201c3ea47e98fd221ba9a4c4e726913cee19e924706c63cec3e74f478aaa168a1b0cf4706c1474e5eb845d89be474c4028801100e216c42f874727610d96223807f09524ef4239846f027a1d243a5883f100e1f1c42f83650d720c6433f845ca78b20fc23787c706cd4ec6254807f0b2a4ec29e1c4df09e54f069238bdaa77f1a9435a46d990d21b629dec447095216549dd86b708e2217442f883f100e1f1c3a58365026a0c64081845ea77712a403f8595277304f428586b6a76f10941e853b589ca047c0ac470f8e1e0bb2972c10326391f662ca86b68d8f4b943ec46c58d8e1b1429b47c590b61f129d9d33702694ec69d1813ca477185c91d450589ce1be428248718d6e2154429c87309c621c4378478b90a61e2a9d7c75f0d6d1e363c6846908ce284a9d6c6a50d6d4eae2e386e6a753165403e831b06d14e9e05383baa47713ac069923a88ab110c22a53a580fa3d72389c4e50e254e8e23986b6a7434e34397539f8c76216442d883aa73b08d4176419b84f2066c13d4aad859e1a84272811f09522ab43a7471b801e1fec38d533f89ca4cfa9cdc11f02714e6603c813ca43313941689218a72f0b7c92453958886040c22b419b8092066a9c9d25f0e912d5e35b860516ae21723f4c8070fd11ec62d390c48e731ec439c5391826a3d2e99a87329e7f3e4479f81b31e954e3643987d8a71700f4040413f8ae2187209ac13f08d204d23a6c74d09c20f943d887e0a64f1be49bd5317a6d61e92916d3350f5143de22393168327111c0c94b5b8b2a129403e833d080e0d9a5abc639107b20fc41e4b558b221ada5a6c1b11ea91e4e3c9887316971e941764b4980e20e3a556c8730f4a21543a182ed0d6e070409e48d98856496238ac4e50e2921a69c5886880db2d6c46c8b4d02e601b2509c4e324591e56254932680db2d5c5a486a109c623645a6879502de2ab450982cf0952047c3a788730f4a21543a182ed0d6e062411c858300e201ec0748b5516960b7c21a838b00da49f487b5125968e1ad25a7c4e32249236e081813691b32d3c3ca88d911b64db616982ad049e0ad415281d92452069c088932f822a009a94fc11b04f61a4c34c85368237046c9974b59891e12341544b538df609041814b51873a13425a7cb5716b61a849b68b531692128426f8795271a0b3c55684eb025e05ac0698b4f081613dc402880710be1ad433f924916b21a245a8824f088e046494f538d96ae1a842508795255249245ac5371852209f29b6c2df0f294aa626f84d70d7a4db23a7c74f10e2056426186f0a4534aa413d855f04ed2d365a6879505b62ab4272937116ae0b4c0a4814b16b6040c021938d16b24e4418286ff16aa48a48a9c4db22a54e465a682ad0f294e3e28586b4a71b139c9b286fd0d9211dc373920d078e02e29c5c86b10ad4e261279387856a0a9e0fe82a5854a124415351538d7a1a84221849b0d12454a9c1d34f0d6148b69168158a6e32d343ca82d326e20ab49af830504821c029b8cb4d0f2a494616992498d924922853c4430d12115a7c5c69708c12d369288aad1426047c5ab93711f1612ac5a88b4d16b21a2426d929d10552d369b88f8b09562d442578b4b08ee49445568a13023e2d245ab84a909ca139c36481490296040c09c874310e61d3c9c38b57095204e43a2886b0fca110c41584550cfe0c6c37483c716993e2e5a49251155a4e0c9b884e70a063e2c5ac9251155a284c08f8b57095213943ca932310e61d3c0ae80c3169e0b7c212842d169a17e45aa85cd214d3e2e9b884e70a0a49445568b490f2a1be45ad8f8b16a949469b884e724a21e529b8d37116a54c8608f9320a6e34dc45568a13023e2d245ab84a109be052408181390e861d1c439885b0e9e20042799387896a05649c1c2cf16b54dc63ca936f89d64942389c1590e260bb294fc27d24fa118a8a9c4570fca1fa4435880710ae21d443786b10dde) (ReplayFast.packedGroup 6 0x4ce427854538bfe1bbaa28c0470669513e22987e98fd21b5aa26c4e302421a9c3de887b0ddd512ea068878a893047c061813728034cd4a005447819e058a9fac42b27e9511621a84af0a05510e91d8456a8830eec25f86d6a87f04640a6543d894e19fc231831927f74fec1b1543b899e0f5a386c0a90e1950e605d816aa86f017404154258d7a1a84a125435823e50ce061885aa86321dc09087bea85f113c18d93e923cd50b63ef87548bef1b9c37284d10aae16e42fb53958cfe4e52a15c5c7014e0efaa14c6bd0ddd509e23986b4a84b181437754238bce4ae49e484cf07aa0f440238336a84313041db541f8f7204d2a0ec4bf0ddd4ec618c93b0a837130c3785419a41a02e2a0bc743282b49bc968937da6fa4862a09c4ab1f1550462558500a81f14dc1d1860f07e150363ef83e4a8171af4a04c6a10ddd501e93a927f17ad142e9f7850b2759501601e8082a8071c9443e4251825609429f8c0b127e150063a987dd10b54ffe9f7850b17ad4ff616893e724e94fee238813ca7f3128c2c7836906ce11c4237813708a21ac29fbc6a10de14b9633f92e4a7eb0d141f953f3895a3e2a9f8c3a107a54fbe090813ca7db1a8495453eb867a0f8a3f9c7f310314fa6020833290c7163c9c141318262218a9f3c87b0eae05729f2c61707e94f8e2698689243a49369268452a7c349bc0ab53dfa4961ffc9e153dd863611541da93db8fa61f9a1b0c4d906360d8422a53d982321a6a9eac129004d4f4e35093cf8d7a1bc29e6c5cd0c6d4f2e25184f6a75311fc0b1425184a204029b2c55d06694d165a38452a6870e741f85329893a1a2426d84571056492c239934486a71a9424e84430d12136c5eb885510ae1fb4925835308a54ba626083e2a5b7150490452c189a61a2495ac4f1249a115a956c12902014a16231929b04fd49de38d87f4a4d30d5c3f652458aa60cd291dc7b9026d1cee386873aa46f1a245eb5221827a4cd440084f6a43749bc87bc7fd09ed3cf61ca83e09e33093c1524d95a71a0f825f3c04b06692f962e383d497c718141f04bdf8aa60cc2439c345070d21ae01e804108bd018e031849290cb19fc2e386d690c704ac013485b89c22f7a42cc4df2435211e26f93288e43129c39045fd893217f2422c4d31e3120fe26f9342831f15340c748358a764ba20e4c179039120c60da8f3c905b05f4956481f837249a2409c17b256920460bd92c0900f05dc93b415b89ca056a0cfc179033d13de26f84f6849705f4125424d82fa0932124c17d0491068e0bc81a2834b05e40d241cd82f60732190c30d06410c8e1868322864b0c34192418d82ee06321f1c4e107c5115e221845688a7110c22944f589be13d2378c4e30de1055e272815682bb13940ae46f389c61bca377c4e30ddd1bde27186f687d313841f443e789c20f9a1f0c4e107c10f9627083e4831705dc0c547bd900e1ef239bc8070e6d1f2640387c88fe721943f9471190ca1c423cdc8650f351d76432875c8fa720fc3e94735907e1cd2338c85b0ce11efe42d87be8fe3216c42c47ef90d61fba3e7c86b0f9d1e8e43987f08e2f1e8c38b480d8f4620d23fdc7a3103d1eee3d187ba86871fec1a1472d8ff61cb239fc8310e7d1c36431870c8ff3218c4164671908a19c23fbc8470ce1145e40885168feb204c28b47f3901a145a262c7f909891fc63fa84c48fdf1fdc26244758fe611d23dfc7ef08e91ef63f8847486871ef41a147178f7e0d0a007c717001d13be26f84ee97c3049c0acc4e502b12f7625184f189be13c25edc4ad21ed1bd627186f497af1a949114b5b89ca4882563c42b247506562238194945b139c9b2486f806e4a1241dc17b1b291f96274924486630c4c198433786260cda33ec44b0cf904062268100835b06040d6450789ce141a281c4e70a051406273850088c7111c231445f888e117a1d3c317074d0cce1898332866b0c4c19a43f389d20fca284c4e70a110fd627483f487e313a41f843f789d20fda1fcc4e907f105a6275816882c713ac0b1416589d605920b3c4eb02cd1f1e25792da8e9705b416d44f3895e48da0c8c4f3032117f620993a889e728b40368be3107601e427980890bfa3ccc03c84f317ae05bc563811f27964eea2fec07909e62f5c2ca84a909ce1be45f28be70d421adc42b885d10be21ac41f88070f8e1d2c5ad93cf17b610b42fe8bdd0886136c34487e489e712a427384af264e10d45f2850309e62f9c9e786a1271d20ee5f1806d17c21644516824500f208dc41d80890b4e3d6a41dc4a909ce12bc9e6885910be216c403883b0e964f3c28183fb0c7221bc5f353cf82de4f3c09e53d1825e0b940b5c4eb02d54f3e08f8ac6a12f173484b53c186360d8a9b8c4150b9a47d2907c13d23a701e40364bdf82ae13041f14bd9872a0ed25e1c121120f128c26f813d266e483a402c4a3052248723a7c39d07a90a46946880883232f7c516806d17c64f3c0c88be509ae0a448e94747a4fe1ad2279c68917ba11862238460852313cc25693d517b906465f18bdf145a01b40c893d317ad06465168bdf05223e2c5ee921d1002216c3a38805100e217c157806d17c6128c5e18a2d1f162f7490e8805100e217c3fe88730946137c5f386a10d6e1ad43a78583158e04bc275867f1002216c3a387ff10d61f3c7c58bdd09a628b40368079026a)))) (q (q (ReplayFast.packedGroup 6 0x54362168506aa1712d42598a12aa130b5491f5507839e0aeaa82c49b2a071a2426d9456aa0304843ca54ff8866141aa7ec4af1f1153ee353933da67a21daa7ccf991e16038c7f554f7884213d2a50d4a1278553d61958117032953ce1fb847b0a01236e46d8386a9e34a4c0e654ef8bfe1992a76c8530ff953ae03c8134a9d31a2435a40138026020a9eec49927b9539e03c80f2a977027c01354af81a60fe22b5c19102e615aa9c0c65b0a01306e21686170cd5172e35e94068ad715ac0c885cb24a2306a5a9c2ad05b22d4a60dd4af2702306ca5cc6fb0d9253a29c0c16d270228d44fd8a2b29b228fa9c0c16d29722b3c5e58c191826047c35382d10df64e0460a54b982da539ca5d94b915a61bec90e932d100219fc3f88bd6a9cf1b24a7386fb29d34cb416a82b704ce534aa73cc27179e536690e94d7a82a1ff2a52c061121148a616a82b691b7010442645cba95e06442e588db146a28dc51e8a3b09a61a2490e87ff2496115c08194a491b7064446d891d12360b4c12782ad29ae529246dc19102da236c5678ad72976134c344921d0ffe492ca6c48db8322047c9148915182e135c46d93c2a453047c0c89229124e487446dc801266a236a914c4d3032248743ff880124964cd4914868929b3115c0818191294b0b4c156824f056e09ec13b86cb25bf157c34d5229823e248c46dc2ad049e01b4914807911b5172e0c8816d0b9628d451b8a3d13f628ac96f8a3e8b9706440b685cb1822307c5688bcd1842307435e8689280d172e0c8816d295e529456785cb15ad5296a5794a5182e30545e58c190d4a5362a52c5cb294a01b22e5c191243a1ff440085cb0fe21a2491b94cd17a9539691b94e38ebe4872a70c07d01e5537e404873901e5536616892a8a9a70904a63c2d506054fe626984f08ad706440b9856aa6d348ac37a456b832252bc2b594c726d228dc5f794d300f6536460e5369832215aca639251295e4da45178a351456106c269816d09e227ec3fe926f25a24df451f536982da4fe49b49212a7f348743fe880124de4b442e587f10f8a4cd49fc8ac9178a4df45fb54c7a98e0644a578a371822307c2b58bef0c3e537ca658bcca9bf01ec60e94c98d124ffaa63d4af298e532451a8a3d09a6487434487fd0ffe20049688f610fe2530451f54c98ad6532460b8bed09ae537622e806ca99306442b5816d243a20043f887c5266a4fe4a648ac8a7f310849fc54db80f653662c7850aa98f531c51d54d7856a0a94088811529ab07640d38026a98f531c0c8861f29971c04a5ec2ad2979531e0c892130b961ff23b9c2ad0ee54da63fe92d124de05b4a65477388fe11f416987728b97531c5e8456b8ad606442e58a3718424da4a69d25117994da60b68ad1023e1a9c16886c929a24da4372867f183a48665eb940710aa130c9379218a6d31b2417b9368a9a31e5c99d8757299f21dc9be45cb8ad652bc0c885cb147e28d490e816d13f61ff4968926f26fa494451554cd8d421ad22e5c19124a2172aa64c4d3084253222e5c16d24261ff493792d10b96532e60c8bcb26fa2b3a2e5c4d30842484c2e594b92993047ca6445cb8ffa172ca63d2d124de30ac9be94baa957099c15b54a18ebe2f5a2b5c191295e52ac2b58c110842531ca50806ca99301b434fc079120d15ae0c894af295615ac60f921d0d3e2f4ca63d4a9297b0b4c9c3c24f270e0c0aa54c61f0e011a7e61485cb90021fc49d6859100d915aea5794a9146e0d3c90e87ff2496108426d94bd08a6115c01b8803107a20043f8888b110e28ec03682370b2218e4358863b0b5a15ac34f85cd0b961fd49508320a97b1a2451d54a9832252bca54816d15a2047ca5e8c1d00da531603c94bf10be0ce409e54c381620532a60c6bd0d421b5c35886210ddd52a690e88010fe20644a5794a929761a2403694bf8b221ae2a2fc0c328be0f92a5ec6891839500ea01813ca97705b456a54b982da2b12a5bc1db057152d606180eca967030c60754b183764572a57d4af146a128c60854af893a125c51b54aba95628d4608921302da20045679335241f047c90754aba9560ab4a57806d10be52949178689243a2f3451b807927fd52be156806d0b221ae49d6868917a552b607180dd28be0eeaa55cc1d147630540b68ad52953047ca53d1d3100952965e98a3d183e048403c8804978701e45e154a38bb21eee3dd8764a94328d460b8bcb182201e426b8bc2a93f45ac2289032a93b156419a549b8192058aa2dc6bd28b6219c36b549981864faaa4bc45327b60efaa4ac4d9248e4f6c22947d58faa21ea5a3cb470d61524e3de885ea923049c9a586a70f7e21daa47c34d01a2496aa46c19f2235522e937815aa9131d644305487a45e4f0aa42c7f10d69520ea28814ca90312341c7547f868a0fc2a3ec4bf077551ee0238332a7bf4f7c22b5479866e15641ea547782d651d606380cd004d51ce2ca93aca7cb02ec213839d27c950ce19e9432a8e319fc91a538380fa16549c1546f8b2a01b2a36c6a7279d4c4605d80dd26220fe2a35c561109951a698980eca8cf42d482f81b32091519633f86e8a8c71814a30c3e707ca11c4a2fc4c102ad517611b806ca8b74b449c686bd0c0a1bbc23783e6a8b30c6433f9314a7f301ec9fc474d823e030c3a681389ea30c6c26c8f5108a9515e8928456a8ab) (q (ReplayFast.packedGroup 6 0x8341058de69b7b375c6de4e4d9cda08347404dd7812607342d795e503da3b526d9cd9d0eb64a4c9648db30b6620ec0e680091c7236f66de820b040a37426decddb040e39326dacdf30f0a578c6da8e931cfa07cc7318dbd0eb64b249498e891d4a087c1118e450eea375a744c5b3107607346eb8009043a38e47224e7d9be63a4c6da878503ce3a842a3818d0eb64b2410b82110432375c7228ea51c07015c71c4df389920b2491f4dbd82ee121c244848b08f2063c0c593011b7a00d475483cf10a237ca6d6c2430e0136760bb818f0316063401680350a82152c2a38dad1b3a07b46df8d6f1b5238ec6e24d9d9b3a380c77a8edb1c77116cae74e2fa5264c1a6d9c23f047a13a42738db303da39f42a385ad031a1d949658e2f0baa173c1d48623087a39d2717c4e70d9e1c1c7444dcf80ae068a6d6cee703da37023c2d5e3099236b40e787851b9e38ec7178e29041a0ae2717ce07046207ca703c57109d216d431e861c9b9f373c11e92b71c5e580c70352b78bfe13a427582c9256d373e2648dcf05714ade11582271c4b026403380d49b9f389495b82051b9e15b471052b783e6139c71f86510e1138e62b681a28f0b578c0e78e251b5a57f471c81ed2bfe02dc70381450f0a0bf471f478585ce38a4716827f0aae580c7178303256e1b8c3cc864325261e14983823b1c76581630f95d4ac070bdc71f55ffabc657fab00c5e90e1157fe27384eb02ea381aafece370b8e389426481f3057208346e785651c75373e102820d0416388471d8dcf24e64acc41d55fb869e10e2afcc0570ad2068aafbc4e909ce2e742018b94abeb09bc0a655f384d20aeaaf8c0992bcd57be27a84f7096257baaf5c4c92bd557be23283e2abdb01c4a5a53f9892e4fe2af5c24f0575578e26495092bc63bc627384eb02e93b567788ed49bab03746ea55e98ff61dc2af3c05d01a957962438489091611e46da8dc3041a36ea778cef1043e3962af1cdab03c63854264826305755786018818a9d6f072c0e6428f9d6e3a340de8e2a850f049c16894d1051d0a1614384730509577e0de81bf1ea9577613c845b04ed576e0189208abb30de494d55d781a64f42ae9d5d31a3a10542088cf2abab16d42f955d3882a106c66a46138c260d2c1f855d1873a109c2f1832f07a1032606480a4ab9f0dfc2a98041066d52d620194b4a92f1264a4b449f893e13da405c53b1015573605b814cab9701042a9837f0669572686390850c5e4302ac8c6a12b21571e8758f6b03624472ae2c83d1005570e1a7859ea1a3060c7a1c18505693cde2ac855d0dd53cd679b81bd036e070479a4f379e6e06fc0d98f429e6f434479b55c183660632adfc63d056156f64f0858f131d56ee1e6843cab73156c95155b7ab660b02adac181035a007c2f655b38f3a49e42ec52b5892e4ad2ad8c739101156be2128500aa37546c35b50d1837243429d7c4a10b224ebc9e155ad89563e22a9dd5192a7556ae0b6814aab5312849e155a787ca12c427855a589aa13c2ad1c4d5082a13c2ad0c0cf0192009aacfc0dd1fed567605d811d02c555d60389574ab37128c20e807b09ee566699b93eeaa172004908481d903a16623f9c7f30b31535e09386a509420b44a859351a9ae4f0a39dc02b276a057425e8143028201443df810d061e1cea972c7f1266a4b920c9c4ad17b6064c33f810326a14e4e0bc817d05150da6254858f00f604f49c98368ab2f12a409c55818952536a972c4a925ca2f5aa2cc4dd28b10f8625f83e0a5cb4b9409c54598d7a173425581c707f60e54a1288750f9e3d841da94590dad54061ca860507761f5437753518d4a540208bd55f2b0205940b38117025a4d42acac1cf03e5564e35e95918d6a49fc377558f874a009aac6c48f02d5562e2568192ab1316e41d35587895a0e3aac2c101004d560e021804708bd56060b2955f08fe04b40b3814708be02640238026aaff12e41ca83970fda1fd402a8342aafb128c9e1557ba41255e62cc95778ff61d92abac47f091e0e32a71d4e317ad55ce2a092092ae30bbc0d1556f81760674114556d8df64ae2ab5c6a725514f7e26993deaad31a9c144556782da0522a2ac4d3092e5152ab2c7bb0641558e16b8166aac304a49a0555f825205923b3c767278555761f6843ca8ab105ca2a555b872a0f92aacc67f0f29555e2f486e6aaab073c15a5511824254429eac12d27a9554e03d813497c710441ca833d17c5554624d84a514d5553e16a8306aa9b12a499a93eea24b1a24892554baa1217e2aa4c4af086a1422892d12508a5525e26c831b292d022e093808b17c1512619e9448aa8f1a94a824729a4f21ca2aa2c6a50d423202aa1c47f1f1154de2509536aa8317a40f9553f823e022c9da553d80962132a9dc6a7149d512603d9448aa7312cc9e152d9a5b213c2a9bc49b09522a3aa9ac4d908ad54ce2ba8573092554aea9583f2aa6310447a8552f892e127424c8a6caa5b2a4c2518d4aaa57088c1f855298f9e0eea969c42307a50b1e0c692d3058d53b6a7684f0a6734ce49085527824204e2a92cc6b165e0b446ac55238d425412a90c31b08a91d1e35e87470de1547e35086a518d9547635a951b8ebe13c2a8cc6a10d4a294aa8bc6a10d4a31d2a8ac68928ad544e25487f1266a1adc2398138aa23047c574549586365252a87c09325cd) (ReplayFast.packedGroup 6 0x207a263c2e71de2131c264814904ca37bc15b4d7d840a07f415c44c7898e0b9c6be824f055d35ee6bd8d849afb132415b82110575131e6fb8005098e00ec0228d9d00d935d60ba81488b2f55dc2cb45e1908e0bb2263c00500da37dc17384c9098e139c6d287090e0a1b3c2f087851aea194432e82c50dd21e84133869725960aec6dd809b1afa573c1e880b88bc3098c13782710bc136ee30f87851c5236ec3288ea51d4216b49794da5800a01b472f8ead035e06d40db8e3f1b4a37ec77745e1800a1324374827d0bc24a8a716c1751c3d38ae2af92a29c4b0114adc4e218aaa385e02292a29c0f085c15d4dff8cde09326f1c1bd00d91c7e38f876485df378c2ec419f85de067a6fdc5551be537de6f2814a9be700fc9514def83fe0aea6f2c2e71de1378e3ad92d504990016002823d047e15ec002823d1de2387a6f0c4c9247d366e3cc9293102135ee6bd8d9b037638da6bdc1bd1af5376e2bb8dd49baf09bc0a44005899254240024dd58ca20ac26e1c3830109092e3ce878b049537061bf80889b7719142bd428f81863282002c4c9039e0aec00282691b8100166e184c9039e0aec12b81852bd6001414781f31b76153c2bb81ad003e4bd26e1c4c9039e370c15d4dd18a4e06ac0134d859c5236140df8e9c9b9b01840404dc58aee06b26e1c2651b833bc40a44dbf80c201741144dbd818637326ddce8d1c8e06bc7154db98aee36ce03081ac9b5f16bc0e64da983c605326d3c11f277135ee0e08d7a9b431d9496585ce9b3f16cca784d9d9afa39146c281b11c5135f66be81af036a35ea6becd7d037638826c7c5ad0ba136061ef92249aeb38b474881af1c951e163c28d751c4206f472a4d75836e06bc71b47859c523a740d98e448f031324aab44898ef2190c15f4005899254240024437869e10da160c2ef1c050016778800484471324a834005800a029c0a5408d80a638e2014c093039900163c295e3091208c40028029005a062c3ad875d25924a4c3c08223011a07ec6e18e0705823702046d5e30f0a12240028029005a062c3ad92c925261d743c0822303ce026c0464d7186be16622bdc4e70e11023627484c909d6037404680d50436084c10b804f1d9e396c76b819f05060ba47588ebb0476099c30f86e91b663bea046c4e709d6379c6e6808d0476121e1738174844708c40bb81f303e2121c2bd8d711c0e088c06e8de3103e3742111c0e9044635d430f864104763b4c1748ec69aeb13ac274809901aa013c2da84e70c3a158c0d18d911ca535c672d805303461444905457b89d213ac712857b01ba379a2bdc4e90b6a15ec30e864101ba03a46f044879d02381c73c881f1c8608846ea4029800a122411887852bc6073c0f981f100523a046cf84871bce1dd472d803b1aea3ba42a0818d1ae21d6a6bac061010a0e0c0708ede890f13a427595f0805313a42758e07005239e46cd84872be2378a243ce070eea3954243877f1ae34a4c98240298a8206343ad875d25261e040148d811b1e35d49828d709aeb139c6ba861f0c66001c6c8c3cd2ab935d611d82e904463642014c541031a1d743c084e909d6121c6ce95f10a8206343ae8781005235d411d4d9d89d2139c1e68641087935d63198e751bc21dd472944878b6a13a4110857b0c3a187c320802904750b0616082151b5d0b062b481a300ae086c6d3408d8c3e13a42e082150c3a086c2b18571011a18bc6f28dcf1cb1023672a8dcf1bc500160e7800480530b9c27384eb005203840ba8dcc8053139c27581751c2d00163c28489058208c4af181f3000a1d6c3b192c925264a84014808d090e13a42758da901ba03a46f0809901aa013c0338e391ca535be2d981cc890f01c4274848709ce11e41c4838d079a194c21e408d9b4200e42a6808d069e36d46b7408d9b3a0c846dc862b1aea0f340464db99b3a13a42738da9011a101c20e8d350bd634126d4c4e909ce0f3421c408d89d213ac0464d9d89d2139c27583a90872023427484e71b2f105c201841319b535d627484e709d6187c3158437011b39d46cb85b3107607346f0808d2bcd35be6d0834f06420ea49838d811cf20e0c73a84172bed00a60028047079e15649678335069e00a46da8d6e800b062c002818c9adf156402383cf066a35bc2d992cf0eb61d84949873f039a000c6ce81191ae900a61a78db51ade16cc01680290396062a6b7ce791b5235ba6dac5410c521594abc818c80530d3c016818b0ec21d9439f87fb005215046d5c6290aca1662014c0291cf236a61bb80e91ce900a6227802901d204646ff83771bf536869838e709b3b011c1e792cf066a113c0148d6f9b020dfc73c4029839a003408640058a9615042a6850f0a1a14e40148003000a00b401a8d6f039a1ddc3c58d9d1bee3b74136824d1d5d36761e783351aea214477695cb1b4135d66ba837f1bfd35be7388def1d0a0f3c22d953c8583122411887852bc607ec160861f1b3a1e0c93c818b1ade06326cec4e709d608ec17381751b550b0616084e70a9637146ce8dc89adf152c6e285411b8215346df802d006a35bc71d8da8858306343b086431b9236e42738db30d9e1c2417382c09b67139c3804d9d8dc61c02244c4870912122c23c8df31b6a36740ef81ff1b7536763c28db51b3a1d6c9498df31b6639346de87751bae376c1078ed69baf))) (q (ReplayFast.packedGroup 6 0x3302a2ac7230e7a1a2465b84a109aa4f0c40087f10d6a1a8466147898d4231ea39ec73d13ba277c0b683abaace04541d5473d8e7a559c3c4810309420464548933982424ce23c4c74b0232319a39ed567022a1cf4ad5810302da1e2445482d7115603ea3c4c12128a91cf63a5816d127e25041d5d5ab05ae03ee0b28167013203ea18fc6bd0942135426f93c31dc61e243ff831f24960eac8538141057e1cf408447238e46297c57c8cb72422200499a84a12736040c6ba5623895a4b92b0ad3f32c1f37dc1c5560d90be48bcb0a524d8ab254f23f7c06101090eae7b0924b09ba126c344845307561fba4edc40f06364934278472393b6282c391960d15cd1d9e3508766ac1b2cccb0782ad095213741d493c310021fc499a8abd09523e4403c8473026a1ad4081867f0d12587459547239666282cb0784dd024212a49e194e510022cac3f88edf25ca12b439149dbac1a583cb0d8a992c1e31bc352811f0952276c2728d5f05a21af49a5808b280e21dc43d8689266a1d5c39d87f6860708f4181562180f650f2b0fc31908c52e2603d8b88ac1b5834b0d960eac3b587498e561b8d9e532a1d5c3ab0dad5836b07841709ba12849e18801266a1ff4968961b26962eec5e1960cac37586c526561d895a4a12b0dc11f2c333e445b4560fac1e2cf46ae9619299631e2b0cd4d71ad5585e94d8462ac2b105cad2561382fe09dab07d60f14162ccc26a84a92786200499a961324a22b9ab09c1211f222af2b07d2512c1a494408f960f1abe484440093351f222eeab07c6c9023e1a84b078c6f29a20b4414482472451583e350921129ae1ff4968960f05921b2415c81cf179d584608c86972509583e71b86f0ac1b2a6455294d71499582e9cd9609a66e55f2a32c5c728c954c6a3d95310665522e24d95350fd21f8c261948a9f0f12bc2148f86ac0f0b3c429846924c1580e119806cabff0e540618157285a0f8a9cfd39f0d6d5796af2917ea62f4904a8382c9048e0bb498b8288ab7f49bc96895beabe30b2c08f8f4917ae2154430926f0f5e57c2a83c6c92a0d57f608f82cf10a64f4c43b887b266a1d5c0c480dd02b91c56167871509862d3aafbc11f0f2e4dac19c87570f4a0624af8c15d01ba0bb2045c1210272022c3a184c325a249d2af5d183210e13fc8b955e5a10613fc8b755bbab764282a3ec4b328f9578e16f924090a71a8416782ed0e261e942618852ab830bb438987a7096a1304a9455bf859e56f69fb84c3276956ee8e584ff237556e68aa84ff22b9564e93792d102b6130c9fb558f85be3c62abcc4ab1d49554625486b6a3430ecc8b34da78952369a81ac4ff233a3f243718df7028a46848c98451206952cea598ad890d321a436b4c3f8d4a1a8461f5543816654c608a814eaa5b02bc0a55501862a112424954f1a33246b41d98fcca97f37440d653ff863616548f153fd9efa475c0df90f8a7df0e9405253e3871e0e249e6c5531099365602e803b01091fbe22184d90fdd2d5e3028b570c7211946ca883696af1a845ab45178d161a0c12692ab0a2d1ace35984670d713bd6208858f1de94ee630b947ea76f1a849bac6050dea4de4aad534589b2126c2c7831b268a1ae23f4c49b0fd122f606587e4917722ec45e802691a7234c46a8026a67f07640e780b8a60b0b8c0b34169aa8605a2970c14902224b840a552f78cfe1b9292cc61724b14bd60a4814b00864b02979c4af0852140a967c5cd15a54b3626e831b22494b06364924105724ade0ec80b8a56b19fc8f5521b88f6140a8f5c4ab22a7046498e51318c0a100431b51178cde4b340d1510989c64b443f684bb27ed439626c952081f704b407d8026a1b316442c78a189b6b06f46da50d78d4a4eba848c6a12b253e4625493989ea31264a984f4989524ffa79fc4a9297d142e254850a9df3049c9fe4ef589323d421b0c49906c137460c08dd09de315449624eef89a64ad2776c5412b813ba6a9b952c9dc7125c9f14edf89524eb23fbc4a927dd111622287f68ce311143384717861e1c5a1a1c30f068539162ae8e449dbb1af49574edb8ae256fa064c3a501913b5e2549550831f0b84924417782ee063a76ac4e322a53b4e255845e9d9f1b249ba43e18c0a0f8437944ef87ee0fd41a6958e883713bc20d88031d8f20f431d4eb1888e4bda757c27f04ee19dc34d4ea986263a9608c845e9d43424417490769d3b0b541804e9390ea3a467b086d69d1b1004a804e8986260c5c9db4e8589564c52738ce711e7e06e40df90d88fd31a243f44e818232052273ec4e91cc539e68f5916d0c4a47b273ac8ad0b1e2272738cf91226206c48844e55ab7a277a418cf351caa20c486b81bb1e9139b623981589cc70c5c2248e5f8d92134272dc3170892134272cc7d31005395679a8f5b21ca06c488b4e5392c20c6c4b44e4d937e269418d89d88fd3136c3f484569c9710649e64873885621ca723c1cf03e609ac15a4e4588b60cda2dec5710b7a14da721c4a1258138fe90d815c9c77030c0ae4e378966130c99f4e2984ca0ada6fdcb8115620b445ae4df7808e1564967461584ca0522308c6150c2214da6f7cb7d16ee1a245bf4de78c0a030c6f34dc989d2139c7718ef92b7637226f2c4c7000a0642263c4c71bca38526ddc659048936960c2818305750a1e35382869b0b171429b481f82f2) (q (ReplayFast.packedGroup 6 0x292c169824f2c6d207639180bf0222045440e89e318e6534e37d93b904e6534a4f1c2ad049e494416982b5054a27944f194d4903b02fc08a8111023212a408184dd103a58c4a918c65049e0b4c15a82a503062734a6a563f8f2a19fc9dc5631a652353240ec2ad2a2e545463240bf8e4602fc40e9631141258fc59b93b90cfe58f2b1fca0902421a94b1e867f0d122ca49488abb27762c12b1ecf4900f22aeab18c81d0d4a02fc3919631153e58f454e86fb27723b3c33f9537290a533ab1bd637056958f612082d50d7a3be405d80c3150a185c1159637839e28dab18d6370952049c352963105a25344a67828d0fe24cd476f8bd7027a19fc0dc93b9176558c66b29631277158de09386a5075258dc168934b0d7a21dca039335267619fc3448289048e09f4b1d9617a522585ab1dcf91174958de0938bb509521a9403c93bb1e92532467a867f25223532b1ac5570d3558c633f8f4900f22ed2a67c753299d58b635287f126762f5c144867f048e09eab12d3351f2158361a683f8903b02fc1d4881d2c562b92a50c1cf0455207605f881d2c5a292a45ec1cf044d207605f881d2c5a22f29a7c6a1277522f6622811f0952104c03d813d0e92497c5b38595269e4eea40ec0bf0e4622f4b16881c963b1cd4075481d98e6047c2549517277219fc40e48bd817e0ea445e867f0d124a44b158c64917b047c25483a92c562d9c7c8872510c2545c35a481d8d6a217c19c8f9116cd1f6630b83f6881f22f41fb835781a2009a02ac56700aa0d0c40e40bf817e1c8c58e83570942528450084d5081e13c43528a0110021fc43ec54a1a422200499a87f72b3601e455952858f9e0eda1abc357024e128426a83a9082e13c43fe926f271a4b44b1b9635269619fc3448a75152e50cc942846302922a340a682fd05f2514430b85590aa619921abd21110021fc45eb8edf09aa12849a8867f024e12844009335027a1a9426f93b92942110c34487bf06ae3402a50c5830752589494284630292053417e945105f2156433686650c2e10e258ec0bf0e4658c458e84a109aa105c27888010fe2528450793b90cfe4efaa50c8010fe24efc33f86892522281a9b3d33b26cd2c7609084a109aa5284b068edf17ae160c33f92912c761bec37585c7029a029c6fb93c30ffe20043e793350fee565c038838b07f610ac1df83bb08a20e5458e563b8242135420b869f1581528625084d52942048426a867f0d124a4420b869f157158e612a82baac6358c4b1c963789421354b1b867f27724d445555639ac62128426a96370cfe1a249489351152d58de25084d5278658d6250963390021fc49df563189421354908935110021fc45eb867f252219fc40093352c4a1a2409393b92c4f3e445e05625824e200499a94539f222eb23ecc7d913f1496603d8cea92e301ec625470d8856496225cc4a1278620043f895190d6902fe05f84b92c5a27f225cc723017e12e4b1684d515ba117455744b98e1a06549488699095a3aa422383a92c560c6490887ff0cfe1284b138970817f1c8c38680bf2c5a12e2419c5db0a6d12e625c86a10942135420b84f10ffe1f3c3fe92d1075205240a680a71066514423186a10942135420b84f110021fc433f86b492e7171c723483387521a64942846305fa0be418c85590aa60edc33284bf28a512e626a8c4d14a611745b740bfac5a1c340ca831925221a6433f84ad1d52111c25084d5278620043f889730d421ac426a84a127861ffc3e7834f029a029c05f8417242e491c1c98ca5148d02fe05386a1094213549e187fd25a2047c3ff87cf24de137c20b9217248e130425f84b9072e055c37787ed017e15941a188330c1925ce26a84a127861ffc18c8971829a029c3e784d512a2105c90b924717aa0e4c631800509a210ac30983908e1b25cc386962d15c51c363868973075258ac56e897113f925ce386897309aa0ea4b158c43149211745b249738942135438683a92c56105c27888010fe258c435089730d6a19fc9dc962512e2312a4b9c6a112e558c638683a92c563134529897180f625c2386d62d0e1958be1208300ac5b0ea4b15c2ad2c530b4c6d482ad05a602e2b13c8010fe253326d4c24f056a36a413b40b9849e0ad413b814d0136011405c562594a6294418fc689063d0c1e12083068e1b1c34350847314a6135425093c310024cd4a2acf9116dd252e16a8e468e1b105c26a84a12786200499a870d14922b8c08f89479f222d92386c9730886135425093c310024cd43f887ff0f9e1ff41a784df0d6a1adc33f868b0d064ee45288aeb128e252c08f939b120e1efc7c88451020e041403985670b3255fc40b870d076d4ee637d932c994b10ac9dc497389aa25be25093c30e7b20043f894e88e471c8c39e8cb714be25bc26a8c8b08ba2dea4b8c4a109aa103c27888010f8a0c6c1b18471120d25be391873d196e128452f8971187225bc081933892df0484352834f0942135426f896f12e64f0c3fe87ff1002105c99c87cf0fe2241c76f8bd70a7a19fc9488caf08861a0c22887ed0ace55fc0a680a7242d25c6391873d196e135425093c30ffe492c4b88103023232bc853962492e31c8c39e8cb70942515465794f5032a0c6412884d512ea25c49e187ff082e1f3c0c8814d014e02bc9238027194a033c9e854558e461cf4a2a9625831e) (ReplayFast.packedGroup 6 0xee425883be817f163c8f7407f8d2e5872002c00505ea385c763872102e6052c0218689017e040c1d48265055a01fc179d33f056901fe16482f31f1253f424a8b8700fd1c860b980bf212e05cc0a580bf0c3e1b3c1d496551d3901fe54b8bad18da33b42c88edf082201fc39050c980f216442854b878d424f4c43b87f126c61adc2c88b869d8f385c17a8689000a02fc2e68a8f174a164408f963b0e92106411b8ec6a13342642ac84d10d9a17ca714c37724892ed60d382aa8bf318ec41e874885eb001405f85cd09ba0ea470b82f5176a38a40b990c90296187c08186cf0bf2079c87786bb0fd21b5c876886d0d421fc4b2186b30952164450f50ef84ca0aea876cbad152e12a408f94c49c532ed40b980bf0b9a43241d480bf0c3e2ed40b986cf05ce17e40a58df703de463c8cb90ef057e00e42a695b2976b05cc05f85cd0c3e040c36783a910a240f49eb811504da09d4139814b176a0b4c8d2858f0b2245348764bb58602597415a42f78936429a17ace17000a02fc2e6810309ba2ed493286bb05ea0bc471442f589ba040c2e692650d76187c36783a905ea552c8d542f584da0adc17b82f5298d2ed600280bf176a46a2932c7e90dae2a3c5d2886d0fe23cfa8d4c61f0d9e1c048674bb59c2e001405f85cd0c3e137436783a9207a4f5c139861f0d9e1c0418291fd059216447498bb4a2b345648d4862b233943b68ca90ed2a0a172a84cc5590b7217ca70bc1190009172e01c854d06464a843b19208897316ec2f9413b8a4617ca05fc10309ba1b3c08c9099017e385c25c868924ca0ab45488c670d4a047c6a9934b05a221dcb3587f1267604ea25cd099023202fc08182ad0b9502fe1738151017e05cc37f84b90486553aacfcf332b3e422225cc2e702a202fc0b986ff288a046404484b90d1228d4799966780f601e45c344b985ce054405f86ff02e612e4867509982320b9c0a880bf02e6599cb348e170972040c84c86892712354cb368a90acd31bfc1218308accf040c1738151017e0464b338e1702e628e4b3486892712354cb36c81d18cd59a608181192cce0b9c0a880bf02e6172c9c4c2d327124d7a84cc2e702a202fc0b9909889730464139826d022a19fc1738151017e05cc08196690972052c2e582d326be077c15a45cb8f1254145488d530b96319a25cc2e702a202fc0b983a902964adc15a82d30f1228e425c8bceacd71d0c3a292d124964f4c8538d52acd309ccb33c2e702a202fc0b98b538dfe2d4a3cac11f0f29597e08f965eacc7030c1f1565f8d421e52002d3b90009594602e8080ac9f1a8435e96429d271af474954d3952e0c6c53a52a782fe09f28eec1ef0bf1453635286a116dd40fe28d852b0d35385e24d84a915211e26352878898cb157c0f48e16800b0014a6986cf05ce05441d4831f0b9a0524b2f965105fa0bc417c8c65240a473c8c191dd0bf240fc0f781e51fce4a9c8a6503fa39e40fcb27910eaca3597c1738151063e1734a6986cf07525944b31827f235a59960f585f8acc709fc8d686cf0ab617ccaea85230562595ab30c6cf0e01597e0a482e702a20c7c2e680052a6e534c36783a90cfe40f4b2f82fd05f24f5c8bf91fd0b2218a48488bb4acbf001436783a929a640f41738151063e1734b2891ac98cb1a245478ba5055a164403c850b18c959760ef92b6acb31574b1ac047109940f6b249634800b4ee400247d589ba2a1c55292470faa4f4a002d4d305ce05441d4831f0b9a5944b2c8005207a472c0a482f922fe596c886964f806a0afc3ce92792c9d0016367964d0be616dc2dc85f9088e0014268565b84e2585ab2cd65105ce054418f85cd29a60ea4b0e8699235a111c36785f90be6001495e5657a2ba46bc31491a69d273a4c9e9565583da17e2b29c47909a1594636794d30e01593e11b818aac9b155c2ac8462ac93147429585f2ac8f08f418054d385ce054430f80bf277305cc0a453399dae287c9668a1896a7090418440bf8e4602fc18f8b5329a64ce450786fb0d921b9c2f489faa673534c25081032672040c08c9647277219fc9288ae3082e3bbab23d21110024cd4a758ac0a9a7534c08184171c86046450354d3a9a61af408181192c8e390c3f483ad1dc5591e9088801266a58fc09a54d382060464a69563f80f22ae2a69d64716612d4e0818a0916a61a9409094d32c7e2cdaa69c6a50206541408c8b2896a72b94a698b53166d590626782b68e43165439054d382060464594952316710c7e05f81030e460c7ca6996412c920464a6b8aab152e105c9dc867f1ddd592e1ff95a4ac93040cb20811929ae2a5cb23c4171c8559060939211266e565aa69c31f017e1c8cb20964729a62a72b23c723017e0c7cb2081270d4a040c254881d2c7e359209dcedf027606e4146564182061374b208a9f269621d492581192a6e429c5475641824e1a9408195050232565c99a94cf1a992076168808a8973049c3ca431f817e1c8c40e84d52c820c7cb238a51277219fc25c5647ac82040c20b8e430232292218fc0bf103a590418f82ad05a6044408a824f24a20ad415288b1115e535218fc2ad063d590e43486b4863f590c16981190222045412782b5054a060c18f9645914a5352b21c103082e390c08c8a96ac831284081921110024cd49cd5637830623fca6a49e3830623c4a6a481d903a))))) (q (q (q (ReplayFast.packedGroup 6 0x43b6255958321d959ee11c8852acf319fcaf847158d421c52a04c6052ab61f843ef875910f2055c261940891b710a41a284af11b63e1ab3bc5590a9e0e1a9e3c4a90d6a215c42f924b0672114c9e3813caceb12a43f893350d6e04f42c180711f0d0da620c831b06d159be08f966eace708e467c567184722ee22fccf910b2217e2b37c6a5059659b648c966b8f520bb2b34c07b01860cf4a008188acbb0c6c22987eb0e4a01ec0c451a989521a8416791a8ac7702bc098562b8b9a23ca207c345081d580639287d6abff185c3335457817617fc91e53e1a4e203c29e2c0bb01e14bde09e8da7278a1d2252ec617247923ce26e811f0952030c479846f2c861ad426193e110a923ce061839509ba57fc1f184c31d221f6a1dcc00502a20ee452e8a9d11e6531c54784d902a2531c5478d75020654dc364939714961a94a2b867f25ee580491a55bd8bd248d252ec3b9000a29740a894c7250354dc9408a8e80b301640a08143001f003c39f8108a5031a2454f8c758d420b3c3a34bb5976a009a479ca37077300140a883b911e6541c6ba826d246a580499648f3a50223cc63a55b392321ea263ad54f2a2e047c5e68919299e308248cc7f1266a4cec76f8bd72b2e0624144828d0cde03e463a48f3a72e0ee694088f32a9e24641dc546b848e57dc14443b998e61a9408f84a91aca0ee492c91ab29a2022c42a87430cde03e41468edf031231d6126928b103d246694088f3000a054448c94c7039e1c140ba907302f604e463a946b1a99553e16782cb18e9552e08c948291e74a04aa588f31ac9552e940824f05be0ad40e7891992324d7aa6dc24f2aa951ae34495f09d5f09fc2ab8eae91e72ab45d988f302714d7e09c8c20a50300141d4935f0d924e5c61b8cbd0d4a047c25482d12356533ca68808b24ca03e43f89335051a32b435b86b5027a207c3418769250209329afc11f000a0ea465d946b186e1a9465e86bd23564d7ca0354c782ea3a029afc24726bd52ae61b82d11979520e34c931ca8d7001465d84a90752093c65e86a126be1ad442a92d103224f4c1649554a6bf19fc3448cad0232585c13e473b8e361dba09cc11f0952139435082cf0d7a1bc492c887710f621543a187570d6a062409c86890e754996350811f0952496442a87430d6a04e433f8103231e1ba292cd26f25a256f28cbd2a1064545363ef87e6970f04c45c350d9805e06b2710c51f0a4e168209dc51902752eae28f85270b3d2e8629085290b412a460f48e208edb126ca2b465b87f2192c1f942ff8fc61f9c96887d327ee01fe25f83b6800b001403f82ff0cb61db454886fd02e628b4257861f21b21ec25c4c07d143d2a46002807f05fe1db432d817307522aac3508a9125e62a2c20c80c30c0a4edcaad82c90fbe21e40a486ef02961aec021933f05712a46002807f05fe1db454a865b0c3e05cc1d48a730b1e0c6ca9885a721591db63b682f102e61bf484d476d8cb605cc3b694fd0c3e02242d392650b2243123b6cbab0cb605cc17d876d095e4bcc28183fb15221a842548ba095232f042c88079212a0e0c791476d8c3e0ea4a9885a715221a845c4876d171a164484a4bab8952196c0b98bab095e4bcc28183fb229a1a845d0d1a517420e54302814902061d328a6cbc1046e164403c914d21012eae30f83a90112169ca988a910d422e243b68b8d046e01e47904b89975649645a9c5911b4d2a466ac876d1a0129be026946a8edb163c18d90ac8cb705cc1d48b530eda2e2451686fd095e3b1c32d8a91232e29ba32dc6fd02e6196a5c4c17315461bfca22850714e6289c04486610b2a01f47c9476d96a605cc3b68a2d0dfa12bc044865b26be2e24799465b8a0e196c760c6c90dcd1db608f8b53046205cc7608d51177201e47c8874924be1cd42fe8cf9095e4bcc2818d3f07f61db2760c1730dfe5114044935f24c92d4e5a9948305e23b02a41c17315462a5437f94452a1a141c5398a8b07f60e54061833d07c61f743e293ff8bfa289a8cbca230b4e4ffa5a9cb5305e2465a98cd31926bf01e47995319a48a2e3a8cbcb53023e465c98c8bb91f224cd415694cf18f14c660b986ff2a9d49965c6924580f63cca8cbc1731ad62f0437f944500f23cde0448f329d8f3cdc1984b53895205cc7608b5326be0524180830902060b2437f808b18f12d4e760817316a635aa760c1730dfa0c2217fc00505fe3b041788a9c9d830bfc1738151063e00141788bb30b2201e428582ad18e50bc63648ec105fa0bc4a55932c9d8305241328ec68bef146c98c42ffa48a465c1738151063e187c1d4823d0d920b5497a82ff1d823afc2fb5245a32e3a7403f82e724530b5490cd2410ad546aea6882d1051146a635a885524de4b44a0d93b4a34b164403c8da6a33f0e0c2d35197800a465c11e8c1ea32f0b9c0a8831f0c3e1c04a63407f80fe19fc8f5807f0cfe465c91a800505ce054418f807f0cfe0ea454e84a9023258ac9488c7329b633ca8cbc07f0cfe0ea408c918f88c64a44b269482a29b0e0c79050ef8232587203fc07f02e63a02876c4ab263a4d94769509797ae2db2435c37910d60cd203fc11900fd3b1e36492289c2f18948cf4b8786923ac2390c17f030607c203fc2e702a20c7c00283a9029201fc54e84a9023e53145d9407f80fe0bf476743b9953a359490c8c7285eb) (ReplayFast.packedGroup 6 0xaec365869b0aae2f860cb81f292e309549318861070d0bce0a6824f29265454b2c8c27086a0b7c17982b700761b2c4b8838a930732043448c6c92e3167434d4861862a4c221dec11f095e0ea475491eb2af20464a41867f0d260c640a695f1014e1d346408bd512a231ec26e8435047e1844a2a87450e4a1f3c7b088610d66160c33385c70dae12fc1de474da9ea255a1b4c28f023e0ea43a689710472214cac1966f272e0da24bfd335059259aa4b8c74d0d920a3c08f83a912e20b3c42991a92b7e499433f87430f9a4cb437481892b2e1be42e3807b01d2038c17a845119cd25c6147811f0e9a1b244b88795272e4904a838c7b0f120b24a354971984e4e5c37c8bd52cf24cb2415c41301e91e5637c95568e9b0a3c08f83a90f2a08e442995832cde0da4127874d10550da6626836918d91d3620c82390b9a17e43a6868917591e56147811f07521e54ac1897f2a8a260c16795bf0e8606244ad89709307551408f8d591a02320426c831b082601ec165966f123248cc3a987d101b250845f0497f823e57f44bf868918da547c6768d53059659bc03d95f7246608c41468c190176030c0ce81cf0452185c699497fabfa137408f84a92be23134b2e8c6c92b72464a674795851e047c1d49583049e1e544158aad2b7e1d0c0c4807b171920ae16f82b5039e30b23cac24f023e57f43a6868905be0ad40e78c188e9b093c97f84dd09521c5c3a2924b18324dcc5fb471783123e4403d8b8e8d7315640f946018f9e3d84a20451782064c4a1dfc0f10e721f5a147c28f077e0d3c08f84a909ca256c30086a10a2e1ae43018ca108864e5c61982d1299e53443f893350f7e0a3435b8f910ace016c0d187170ee1180e20c84af023e12a41d48345085259d43ca87d10cfe48d42e3967711b6160c6d39407273d145e350861f095e1c0c28083fb08521ae46508517195118064ad828f077e25fc4c18cb50886136420c93b1105619fc3458683246a4cb42e393c719564e5c61f8341020605240a684ff20690d0606183950832047c25484e52b2e1d343a187450c02180c93787ed0f9e1fd40ab8341077605040a180ab0e3540d625785030b8e029c1579034a78f32d49d8882b0cfe48d42e3841909b212bc08f84a907520d14214967711b6160c9cb8c3f2cea369c9cf87530fa252b2415ccb527621b2420c84d9095e047c254882b020605240a680a7278e32ac1ca940909fe4eac9cb83bb187e52143e85409823e1394a04938ea78f12bc1a28429278e50269cb8c3ea763106430f84af0e063324280868908524ec2a03c07101c60e2418c82f48f2b047c25487950d6a040c42f814d067204f403893e3008e0e2235cc4190d714ec6664962b19551ae60619408851f0efc257811f095213944ad828f08861ae49938cc30d424ec461c82d1299e022c3f893350f7e040c5eb86b7027a0cec0a4867f0b0601c41c784ff26594ec608f9249059249643a18f9116f51ae614784d9088612bc08f84a909ca1ae461f93b1280e330461e8435299e1fc499a947d0f7d2d2619d8b48a80f12bc08f84e50d121af49c79407086a30e29d8c4af1986332421a8689271d1ae6257828f09b20ea412786b9276210d46609329020605340c8951581660bca9d8c6a10886047c25484e5271e19fca8a81032b2e1d0c3a287250fda492c430833b08aa4ec435b5515849e0534a49c27d008a0bca9c7c4430952524a35cc4af09b2047c2548cc3199210d4344932902060534053938f0e8a1d24392924b0e6a218422986b90632160c439838b2bda32aaa49d3c70d6a0ceca49428f823e32bc65a93270d4232cc35e9687186a533c77c9675051d51f619d86b7027a2d262c18b4892b70efc08f84a923d619fc4ad8c3f0d6a217c3f8833928fa533c7c88b5ca8fb047c2548c3f0d6a217c19c938f9f222e024adc119029a53d41d48957849e0bce16f82f28a2f13642e686892a2a1ad4b21810310ae05343e780a728f90efe1d49583077e4e3c20c811f0952145c081967d06c23244acb8743266a58021b0c4d90b1e54841b0924b08de215c9b145178832047c254814d014e59f41b4895b12ae32443509397185e0b44a6791ab29a2022c92c87f101f20a343e68bd70d6e15a422885170b920bd2b27c72f01e14e3e08f84a92cfa13641b48c8f19221734344964ea59b49643a1480fa72e30ba1dfc3a92b06047c25492cd101e040c0a680a7271e0efc6458c910df21a84996867f0d6a21543f89601a4b2533c1649249185d0efe26c84a90636597c33f92350b8e104c03d83bf2c0204f2b2fc4a908a61fac3929376a71f12a49c78cae901f4b341d49583023e597c26c880f191659fc415480f89b2047c254880f2a41597e657965f2cff1be49bf52cd8752560c08f84a9259a040cb3f95970e8a492cb40811f26525a0a966c3a92b06047c254814d014e4b346478cc919660c6c350841300f613649dd813d1b4e1d143a4858d0f9e1cd41df83b701ea0e5c41152cdad0a1a249668c910d7a501cb44cc2f2d0f093c0c892ff85be5552966c68909ba12a418d92cd08a611bc3f3925f08264bfab42c11f190e5a0e65a86a127762ddab2fd65f1969560e08c9582ad034394659567f991e3244a918c86acfb321cb3e8cb4a71f321c65a86f900f61a84996813d0cfe4e3ab3ec58f00f61a846d35583829a)) (q (ReplayFast.packedGroup 6 0x226444b83430d4217e452c80c30806103c52d800f14aa4c9c52f895726e9003e26c849b0886100c1ca84e5067a0c6c1a087db0fba1f3c92587bf076e54840918125015602a400745f986860a3c1d4881b14be10642078a5b143e29543648b490b0617e433f86e90b8e255c35c88370c7608dc50b45f986860a3c979849b0d420ea4358885510ae1fc435c924b299e0b24a9a8a410206578c2fc814c96930d1421484af11b60e1c2ae96770dd1287e147840f14b60d0c40d8a5f08321a841b0495785920b449248a4086c30c6c26c849b06c24d149b181030cfe215c0a692350f9e50aa40dc3a9264e1be42168a552822104c52d831b1d8e47823ebc5830cfe1ac235cc6a125a2564ca2b86f4881f504c1a14369a72e290a1a1c369051e0d0c2078aa30472106455587030d711b1e25784290a011ae616788530d72049c8ea82df14a11ae616782ed2c0e214c3d2858f08e24e349688a7307c210a4545440f86860a3c555836906860a3c167840f0d722a2c06186c68fab07cc0f885c7274d1ae616786170d7229cc91e80bb0d8f564c3d282ed0466289a35cca95059e10b435c80bb2b261f049ff46b98c2e0fd42678a3d039e08fc91f822905760b7c0ce8247050e2942207c28f06860da416788af11620ea425591eb2af2046433f83192b0610d4a7a814d014e4cfc2078a8b01861f5c25a84b302b648ac9fb45fda5361ae419a43bd82ba50b41de43bf894a0d0436386b486870da414787d506861a2454b82cf11e621f43d782ed0466287a1a1c7d506d20a3c2fe8343077d1c562c886b2877f255c26e8a97151a2a941ca80c3080608e42e68a3f0e2a522c081814d014e0efc1dd43438bfa206c1a14971a4ba1ad22fec7d506d20a3c2fe897112af255c4a98a8292e32a5c5468a3f0936030c38a895114a6546409386b52912057238ac2c90596536c52945fd86861f541b4828f12e210d426e85fd11e61c5443b887d0b8e1fc43d78c3e8bfb12bc54b849b16920bb43d387a924961fc422985fd0d652d261198a2892e30b2416782cb14a63294127964092a7126c4a947d5a56a1f524abc0c3072a0b3c479887910f61f7c3ab83bd08e205722e1c5c3074d1f565a48971068653d41b4828f0e0650441fd957902320c6426e814d014e255c16787150b9a1f524abc0a7154a255c11c85cd0596049cae04b4992e20d0c2578369051e10d4abc811906322d2263ac403248d255e1d4895714a52d2626e814d014e1f5c54686bd11e621d443b887b10fa1f3c3f887570f5e31d23ebc3950186100c92387cd0fa21f5c9c687f10e720ef43598b4901d925c695a834308525044381836909ba55e408c831912e21af4479887510ee21ec43e87cf0fe21d5c3d7814d014e31d616786a10d6a0bb42348a1302ba130407083b6987f1acc1768583046257fa4b8c343051e22cc2578ea9147e073c2074873872213422fec3190b0621ca1a1c369051e0d0c76b85fd14d629d44a9c68918e9253e54b8a8d29a60d048a6845291e70b3c9e945fd8bfa1a2454b82cf27a621f43d786a105da08cc99c45fd9dae137463a8ed7152e534c22987e724be17f45144715859e3a4a357c3192af10da61478a6309ba1abc52f84190b9a1c5452d868906d22964061945b14c90da63578369103712bc214874d8e06140238ac28f14c61abc52f84190e2a29641ca80c314ca5094302944a8e2b1abc1b484290e065042357c28f14c60da453286bd0322073c3578a65194a185c91e84cf017648fc77c82df14811abe52c80c31df22904301c2df25d9103ea7a8435194a185c2679639081d0ef620183e286d30a3c53184dd14aa1294209834314b60c6c34484530fce492c92f88572706285a1a1c3a92b050d06209839529310bce255931c851f0a3c08f83a906d20bcc36483bd06864fcc20c82392cde1c5433f86e90b8e4e5c636894f12a6110c26c868b0d061d3408195970e9220f431d86af0c060d04631474d8d920ea40a4814d014e5704164923f0bf11c5608f82392cde0ea41de84a9298a4e5c5b746e7848e541a2fcc6c90572076c0ec9327095e139c960803b008e17e41d384d109020e341c484ff26361b9a2fcc4af068a10a41c443bd8d92047c25486a1059e46a4adf92650cfe21543a19323265a1ba4aa881892b2e13fc2c1807102060e2c6fb814c86870da41799327069e0a3c9cb8c7b068657c2179c369051e047c179967b095e187c381850108520fec08f82392cde0ef438a898305be093c15a81cf185a173434485f917591c56254811f298a10a41fd8bc10952047ca6285cd11e62e8a1dec2392cde0ea48f581190cfe05343a68c812c56318a179c369069e0a3c08f82f30d420b3c55688532bfa46a438a95bf058a21543a1879d2aa2062440d853d01ba16640ae856526d10bce1478369069e0ef417983431306093c16f82b5039e30643448c2c8687047c25484e50d4a0b2c48c966f2bee1d4c146828916b6057402b866f097a050406180dd049a0624285878f0e8615a41a187ec85e70a3c1b483bd023e12a4af882f30206565c3a2924b2a6a31b460c895185be536a179c28f06d212bcaf883bd023e139c27283a9029a0bcc6408bd512a231ec636895509ba02bc0598435047e4cfc9c7869d12e230fc12a8ca9855e09ea61fc02710c24f8c02f82af1d7a124a4b8d65912e2) (q (ReplayFast.packedGroup 6 0x4f8605b85ef03f615841eb53d7823258829e3c11908c54ec61ce842328fd4c8626783d50862133c990814c90e75744439535d8a6e0e449ae53a787f6102c20e8d471a020e74193958b028a0f4a9cfc15728be12d49c687fd17b94e4e3aa926f0fbe1ff4ad3538f884e4d0a87fcc5529ae34927c2ca7f1a2a047c4024d2385ce054418f8d2299ab33545c68cf91896135486b4b479f0a43fc0d8912888af2d1c22b5383833a17fc11453698696124a9b2d5330b414d7e2c893aca42b0b7c90a5359a5ca533a9a9c55910994d1682881af20d14ce601693238a8e4822990c3d71c8b012c7224a4b90aa292c42f531baa7e4e6c25a9608904f0b143218826a633117c9b2931ca62f00145ca530985be528297fd4870f5921c63508870a583128496052d7824e0b2c0ae52c18f4a1eb4525d2d1245e292a959c75d241108d611a85912c0d299e0028a66a51706d40465281947e535c51552718176490a932c591046a18e292ec5530b41492619e83fd06c548f6115922b80ce06b2846c5590aae4c52763c7e10eb2055a6a6c1bf20a134ce26b84a102a20c7c2e6841509e218043ff4be5a7a63c1c76b479f823e48c40ab406980d21e7a3f4ce430fd20fec5f24c3f8cbe1c2a5d6c4d72c152d5e02e802693af126ca7447918d124d1235cc4a528e5043695981cc80571ae43c8802b13ae2db4a67810d144d1ae65ab89d70f220b3c015823305da214cb0387a5024e1654ac98c4b0d72030c6304b5780561e444eb89e7059e08cc17688530f4a1eb4234812725a248bc6398a4baa724fda4f3cb6d29ae2eca4ebc7910056275c25495bf0e864c824ebc2df049e555451e493b8e0a4d32416d47907a5206e11996708f7f0f2ca3d47918f2213b401580051a56052c05b8c2c8f2300ac3c88d648f6349c4079479180562aac08f8e811ab2201403c8bc082734f840ad405981d213da015c2e70f6200ac479870510f648bc7e2879100b223cc43d922f1f8a21dc16786a1023e04e448c893a8f2323cc43d922f1f8a093c846817d02723a0494046b78942287c40487af10021fc43fe936b24de1a94165812716ae30fc5ad828d0d6e0bb40ae86810282015c2b481b7049a4a2c0d1410b905a03e43c7871d0216042401b8ee28d47107407a402b80561ec4351805902923a04081963080b3292c02c8e81151d1a8e17b84a1143e1ffc92584d700563a0435189d714911a8e02c8a9685ef128450f8801266a4c82086c11f0f7d00ae5d682f70952047c140861f049e206c50f88010fe24cd49cd813d005634cc84d908d01f220b43c787910e3a1fec08686891dc6433c35986b50a7e09c41ae86a320a206fc2cc481b8f62279c74080051a9a347c9af93290206573217bc2810f62093c699908d153e128426b8a1f0ffe492c9158ee305ee00dc40d4d338f620b9c3824bad85ce1ec43858ec705ce1ec43858281049e42345d6844f0d12433c69993292136041c416827125aa4f5c828875b25e24312699ca9f154a052408184211c852eb6699922b09523a046a68bad143e164440081490206544a915ce81152d3b1e157909a9a673a046a94bb58866140a02cc68909b6126c22184e50d4a0b2c09393bf224a541442a830d006e49bc9b587ed16b605749c98058903703e412492d70211143e126850f0bb11ec63d888f310ee4cd440d811f253a565a40dc7b105ce2ed440d8ec7029602dc51a481b8f622ed42768e8110352ed647988752496136c4ebd29d05ed206e0028a788f63206c3d884330a0611fc23e847b0f8e071c91e89d7245631b467682cb00f648cc05d80c324b634ca4ebd22b049e27644eb814902960b7c088811501622ed291ec14b016e28fa3d8c81b0f8e0b9c38187b101124c623d8caa514ea163c3d8520d8a9a176244cc6a52069206e173881b1502483438188991a2e48ae94e93289133071c1fd842d086a2262906d5ad2136345c3449353219d475690683a6a29b08e4176503582065412803c4a1059e1a8408f95bf1c6e2d263fe8b4914253f162508a1e9daf136c17b4ec7838e56b421987029133335c44c8d0c9d2712042684b87864e562c9f88b869c7710942814da7883a127a5c3d4f5170e046a5abc6a5024e0a243cb922f0eae2d5a61fd3bf10aa217c937922f16af2d6c5a4c4b52785290605b814a943f135c9e1495789ae253e250951c9133047cb34489788d2509a40dc4ed00091efe35282cb12311b9e11982ec87730b2c1dc46c3846a16445ab46c1863617e624d84d908a501fe3f187e725a21f4c03f86f0877f3f147ae80d7200d0ef6061839507790ee60938e3a86c3078c95b434390a24cb2007c5590661001600283b9001e0d0c1478361077d103e33f9358877f1b9c35082cf077e106411c960710a60bb42c485850246049c09287a50f4e4b44ac987cf27ee1bd405e84b3097e1b0c3608621076a0eec186803324ee221caf1888e877f1a842fc4361851e0d0c1b093270d921e545174361881e003c1a1828f077e0d8435087bf0bf34e5c52681270bf246aa1b0c413152e2a941b093972a311efe11c858f2c0d0efe2078343051e1be425287bf0d924cb43ca867f10361a841df8a3290370d3c54b84d9129d1efe37c8413069e0ea421686c91d8e1e548f0831b14691b9e5528239147e578c5299519024e4c5a2fcc6e71471003e1478a65051e) (ReplayFast.packedGroup 6 0x287c95487ff0592492c15689e3017229e408190a680ef1acc161868f0e7a01dc16990d1055a094412787d7056e0ad415286bb099e240c0818145022a59143f488b129a901dea6b86a10942294450f86bd0ffa4b4437782410bfe216c35086bd0942287c3fe92d10dde139426b846b2552054c3d185b102aa048c09288010fe21ffc7b0924b245e535c447889300ee29248538ee30d12042c01b86d70d621114084853b0aca1c7203bc6a10d7a128450f87fd25a21bbc2d888090e7220043f88891111e224c44a8873023250fc523958b014e102c304839b148603b49d180770b1a1c6c93b878f0d020924338485b8942287c3fe938d24de13944c1885b1491260e2508a1f10021fc43ff8f610ffa135c2218ee30d121fb436b86b10b8e160c1a886670862290a42dc891112a21cc08c8a472b16102ca198a428e7b0b0c347885b297213b417381510c3e0c7c4c186a113ce0b4c27682e702a20c7c25082ad0172040c39e8079175a3e1239ecb930e7a2e624f3c98313c70b4c1568119017336a405c4983823e535c2508c59143e200499a8f9116c1216e359885a928f1bec95d485b8d1e1a8416184a110b6251c4c18a1f0d7a4aa43fe82c925a2434437785ff13ce0464ae689e293cf109c43983152685278eac594d7178a128450f87fd271a49bc08f841d28662f224c1c11f29ae12842768949129a21cc630840b130613da4a3c11f0d421284a6b89e3143e1cf44009335128d278e08f94d709da31ac90e898390024cd47c889e690b71f5c34786a110b6128450f811f10024cd47c8873d05a60ab4128824f056a0a94481811513c5216e3eb811f05a60ab412782b503060a9412881d9034e240c08a9637004e01e440289d48faf0b4c156811912051cf6250873d143d1a3e27682e702a20b0c30f831f0d1e1f5c37d92bb15011f5e34784ed05ce0544161861f063e2a0434782c3094222d44598aab143e1ff4400926f271a1fc44c1951914a6049c6318a4910e62a3420580c32866216c53a833b08622f6c19384ad0fae0e1a439c44709d20e74213861310e5318e2508a1f10021fc434493be930712843478aab143e1ffc92584d713052d462748b5093070b4c1568903020604648538a969207093c0a68da904ee09ec05a8e2a8d1f0b0ca5c868e8d670b0c37d85e70dd64ae499080b705ce1a5c2b5468f823e13b417381510586187c18f84a112061a3c62d8d2b2b36539450f8cd719f2345a347c9031a46128450f8d51023e200499a8f9110121ce43fe938d24de0b0c347958b0d66566c5c746b3823e313420e807b286651a49f28c628d1f128450f86b329ca1a3a359c4a1143e200499a87f1023e31b44c18ee306321284699813d0d663134038858308620e2a6a8c4a102062eb2691c4a128aa348a481c251055a047c27682e702a20b0c30f831f05b2093c4a8958f056a06040d381d9120626fc99780b8920712846a88a1f10024cd47c88903004e02d46acc115029935462508d23178258944004d23a43a13dc9d38d5899f3588c40042c399f20b0c55294d7149a1a842509251055a2a94276870115464aa4164938699f313b4173815105860c7c67c90ff1a46535c27682e702a20c7c87f811f0942425c63c8d51143d425e08f8f3f88f2319c90e8d5190024cd4b0c4d23823e31ecacd8cfb0326354c4028079177533e6276961b05863cfc928811f0d4213b46918bb900f24eec4028cf91096354279fc2c324a235aa699c41d00f6488266ac0c328c5212eac58bdb02065562161c4a109da0b0c42586cf09ae287c38087fd0ffe20049688f610fe252f42108d330d122924a1f811924323352699d51929821ac42c88a2894932924a6b8a9690970b0ca25884b05aa4904940484b94a21e86a6b8aaa85870b9c25084ed28960b0c42584d7143e1ff43ff880125a23d843f887a1287e04640538cd529822f5c6998c5a99ab13b436787010cfe463c948844108423bba3d0c4a1143e20043f887ff1ec21ff496884d70f4253045eb8f3f16dd212ea25811f0942212c66a867f0d2e484ca6288010fe2425a66ac84b02320b0ca2584ed21de463c94882fd246a1104ae985a7017e3352425d44b05ce484c914811f10024cd47c884ed28ad0b0ea2584a109da0b0c36784d7143e1c043fe87ff10024b447b087f10f8a212ca1f81192b16108490c94c117ae218c62652198cfe118c1e783cb1ddf46fc36991f49097128450f88010fe21ffc7b087fd25a2135c3d094c117ae50ac63647a18942287c40093350ffa4b4408f86891f221a3c9a58b648d1f200499a811f28a50b0ea2582e71dde108423c8119094213b427b82c310021fc45eb93fe88f31b2434b8f8b08f24fc2161c119287e113c1d4867f08c60f3c1e592350e0246fc8fa82c30a861e743d0884b25961a3c28a85d49ddf1084a2582e7094213dc3fe88010fe251045eb945b24b20b2490c8c6b27fe040c777545b85ce31b4a038eeea883128427b8801266a512c08f84ed1f225104a2bc9e728a951063649440a8ab200499a811f2c4d512e276925129950d5e0658356a88319fc17386e90be215aa3fac1a904591c7638e87f4a857128450f87ff2496135c1739407214d509e205945e8f371e6c3b4540981865182a03c1032b9a15aa9ffd5cd17a54fc6223943f02320f14231425182220942431c07b10c5)))) (q (q (ReplayFast.packedGroup 6 0x3cf423786ee854f0bec153542d82e250b2954c4a32551022e081808aa1cb0454872814aa867105427a430785ba0c1aa17c6ff29fd50b60a495ab28570454872542785ba05b41804309847a0c229f6c4a127d9507e35295b30d0150761719240a83710941cd540982de3e22a03c0b900554ffe233941aa11f04bc31a4ea18d92052c1e38ec08a2b3a84847400da5ce482c001800d05df143428a82eea7e35934231931d079e12b4a284d858892112c26584cd1b091ede2a487b69713599c5c48a6a805316bc01453e586ee0cc28cbc547006a465c40347b788a24bf43db8690909319bc07c8848a76f11fc14d806a8a1f1ddc93c878b0a1d4e9e2a99634a74702446d753938aee01ae00581ad00d6124a9c3c2d52aa9465e3b18451232d0ac632a82b0a4f749ec2ec532186fe4c82160c2c12411004e00c8012a6fb0a6416a82aea6f3036c7d753778a8e17643ad92930b5e07226c7c6231b1d4dd6339867904f94cbe1c280888ee31dc43be8009834600240e653218aa61692988c4af0a014bae25393769e6f01ec79b52e98dfe543296fc3a9089e0c6ca988f26a5731be4a864e2b818638acb2752a7822a02cc0a65281a83e36a28d5c6a7235549de2009374a4e306c40dd9118a48718a43179202a45310049db522182760ac290cc2d52c8d4666250951aa1ff2164822d5b101e12d265a49044a1df43bc8bd862722e943be315862923dd0f9e9bc83e6a1cb051407d50a78a7615a41af862d0b31425e234847106cd3e160b68e809e7713ac72d4ef1894213da771d38d25a20f92763c689235116ee2dd85b705713a4e87090eb036e434a5a4d077037a4252146c6a705190f961f383e508de5072521c16f28890fa640086a102420b3448c415d881638ac3fe8b491485056e0ae815b08e211cc26084c307d24de437b4e6d82e63e2231ac16f02c909ee31a827a9c6f49fc76e446d859e4b44937846c9c574e3493794089c0f08cca704a4b8eaa4e4c3ef846507cd290e27a84f70962292a34bc2cf08161fa43fe8a4288f311e434b4153892e054a6d4c49921c935463228ef0896f12dcabf4d4381be4c42691c34f285d0d4e090835299f3126ca644cd589c65242636c49d2885318e1fe8f3a98bb19ac1e486648e23049c3884bdb85960b3c6364bad879a0532521c0c30816290c27b84b5096211940ad942d2cc52d8e70382b6949711a45254b49896a13d2525c0c31d8e0f92470d41511c129262f583d688db056c0ae84c308d9290e20584f50fd21ff2509c5eb08620f524f3c0b70bd6073c11f81f693c7186c1fc4983829a0f2c22f46f3a4de4b4437986f5098639b2481c593083523863fe84f491bb4cdc09b4893862e0c4c1eb48919f4e038c802488f9ada066c63e448780f62e2a1f0c6f508de0f82039c07302a213b424345e38e864cd493788010bc51f5e26b84d31aa91e3e2108bc28bc755f425a93b48337128c08f82d10d4e4d4471b84b5142501ce0cd847902a213b40ba86c92ada494405c807318fe2aa46b48d570842484c26987fd1786178a039c15109da05d49288479017201cc52794d9152501ce251811f0d92054427681752ada494423c80b905e21e3cabe93510ffa200463b926f271a4cd4210889300f63354039478f896a12cc2698c6905a21c463538a128847128c5d6419b8336054427681752996066c05c84230e221e3c2108aa08e23128c9098a1f1acd108e05c888e82833a542684073823e128c0a0807324e2108a0a0c8090e72200499a8c5d02822d8a211c8090e72200499a8b5f188e050603c8237120501ce251811f0ffa49bc0ab88910fae050c0a0807500e623845af88dd16c61c4492193b108461da4110948c920704dc44ac51701e9224ea0381369123047c148488f8ffa4b442f1888f15522a9c9a58a4e911f200499a811f09464e622f1d2d124de2dac9be8bbe8337066c2f147d7823e1a7a0cdc15109da05d4169824f056e1b2c15a82ad054a09448688951034e076448187d7022a009c28f869b0335216e0618ef88bc7054427681750172178a3f4d38d24de030c39ec15d02b611c49744613823e05722f1c24105aa43442f186130f1e102c3f445e38c2e178c39e47e99a862a243d1c4a3143d1e3e27b84f50946135c55346138ffa49bc9c692d10c2617fc30b87e9024e4df4a138d448c27090416a90d10f461e3c2f1c4cf084e4d0c30983150722178c1e885530ccd1e8e39e878f8f1e1e8c3fe47e9a71a49bc5278c5f023e509a3d1c7a325a249bc093937d1ada2aa426b869f177d1e8e63e8a4f09ae047c34f8b6a8f1f102c6a18a891a8a317c26b84a326a11cf6274839d084e3a4c9a1471d8942292a38dce37023e1284350925916911c568cc835d234d17e62fc946507691b962bc86ac8d6311448b3469782321a5c8c792348b3b16743584361808a0d82359c6c9246a195c37246b18b3614da347c6890e291a0616582ec8ce317c40fc4635a5be09da2d8c24f25d5163620e8421191513962c7863488d70614b094445830a4a9a1cdc39d07e90c7e2f886e885870f2c1c64249884213da0aac11f2b2d054e2698452824b4a8c13e412388a231aa085c239179d04260a8817481730544276817500ef13b40a882e70586187c18f868f29ae1cf403b8a450172494453f40b989da0b9c0a8831f29ae291435084a109ae) (q (ReplayFast.packedGroup 6 0x2da637a8a2d85924bd2490d4fd0c3e1c0a48fc911288a1f1c5ff8921123e2b4a490ca39051e308a48fc921123e2da23f9c68b0d061fca488d50d1d2212bc51687c712224bcc6008a31180630145ff8bf909521af430295910cfe1a248f58bfa9d231bfc9bd4e8da84a0e543028e8d288221e406c940c92233a442578a2d14864bcc28183fb1222249c49493649223244448f892126c924464888923924624949b249118e9624445ea86a51f0a3064a2d95aa92234b3c488891326c94b3e35086bd0b9a137474680a72b553a462578a2d0f8e4e2456b8acb288a13749798ad515a64b3c5668ad928b2509435e8acf10ea1a247485389895e28b43e3938918065114979850318022ffc5fc83fb180a030ca1283e510f21f7ca315389895e28b42769445000a4bcc6158c291846302ca2e944085b30ab49c442a785b20ab412782b5054e0c02a86c90b121a54349b28ac8aa1b2fcc276800517d250bc5f8950d17ea2fdc0a481031daa3a045f6550d89da2fcc0028be909ce28b437e84771d414d1e2539346a8f30cf4a3c54018186101c19e811f28024baaa80cad315aa163c56454e995a64c9c56454db9eaa3d140d78f38a4cf499c11554d9803e00940999500a9ab44740de9112a9a70c6c6315061a08206f483054cb83764102a64c4a3298b04849cc54c1984e21cc607411782da0b7408b54bd885651faa5cca2b024e27ea292c5250b4952b620b8bc2a9434cdca935499867a11d2a0fc3cb1c514366249829d21b149ce2b49272a8331664a0f8816a4e71664af49272878b011c1e29418a92b198c38554938076594297ec03725f9524602f8080a91b0de40414dff81f237faa45c047066a4a44426548980825272a0fd2c9103d501e1a78082a5ef114401b8848a12f0534aa892230b0619fc9969235252213fcb074d75823e12a42c7841f00f64bda35bcc050d6e08cc5cd4c5b8d921e5235bc6b316362a0408f86b71a561b24af1923f18b60b24a0f4ac78d4a246252ec07b083e163c17687a90f8a4cd43edd09725d51ace54084a905ce1f6c0b78d1f0d6613dc9098da70816349466b8ac71a1926f617192f48fb726fc4de81490296010c088947502c64f540578c048eb31b3ca0346b795021b3c17386b716362a043ac816f1a3e1acc7e24759950212a4740936f1a2e316c352929d2a051ace40093350d66040c3ac46b38d66316c3ed8a5c8d67200499a87f109da12a49df8edf0fee549cacd867f0b0601c40818cd72522345ca728d2b029a4cb491a87090d66585252ec4ed1ae91f6e40093350eb2040c64f88090e7204bc172816b01762e6c1198079262603aa3acc13500f22e6a35bc6b70eb2316a35bcd2b0d6e347c3ed8cd72b0601ec67c8d168fb72a0408f875918b61a9416589190ea61ea496b86810176030c11c8d0d14ba34923acc95118091d5638194088ea3048497246f3859e1bca1f2c75910fa1d543ef80c30c0a0f9239ec7db0ea21cf2a43c2cf0de62d2aa3dc4670279515ea0280830076051aa1ec07b080e03b2a1cd3d5092512c625086a1097e12c4a76542d89361d1e34486a10e8d48b634493de98f748b409a4c798da60bd263bc42507a531be11980f298ab05c45164c39a87a040c09a4bcf85c605aa573c34f0636104c7d9947b2155293625286892929065618d9248826f31eca168ae718ee04dc61c8195200e29320cacc6f026e29340ca8c55051e31da0cac19518f204dc61c8c7723522f3c33f9454a85b065463c941d179d4c2e08e94388d4701ec3514f3f81723a02633c04305c603ea623c11f10a52da60b7894182920b8c872493f8fe2275a0cac19516d10e9e2df83a6832b04dc61c8bcf04661b3c5268079127e319c08c8e81287e31dc15795cd014e12a4b0e8c55285a19fc573945702de311c637870b032a105c7b98379234524fe09b8c39127e250426d849d285a2b9ca438c6f1e7e4ecc4028809020604743d787392b9a0bb462a82c9082e4c2c0b5548782de052408190e512fe04d2a42d3352cd550b609b8c39023e04f499a87a905da0b3c63d4f3f943e128c52647238e6e1eb209bd42d15ce04dc0b98c6f017231da09bd42d15ce293408f813718de31dc002878918aa1f1c62393bb16d104dea168ae7149a047c251872318f2287c4009335026e0522391c4ed05ce3cfc62a872318ed3cfe526942d15ce047c79f8c76a907386c750542d928224fc16e816d02ca50b49ea9543179d50b616e816d02ce0264ad54137820604dc03c8b68a6cb0b5ca165297816e0f4a7edc55526c900262b685b300111a36346910103d23f6a346c1ed03d63ee2288c66f2a1e4a5c34641c9a5924a4c9398511039151f6a3e90d503722d1aa3ec187037e2d1aa3cc2cf023e0ef2a39c5950d424662a35c0b9000951a62a785f2a8cb51d410b955ea7674ecc9e154618e5202b2a2fc72703990af60c281830579516e05384d90b9a275c344860110ad326664c8af9000a32fa944cfaf01ae3c8292bce5312b9487e94480aca3ab475426851c38302060c11451bd8ae6495c2d351b9a37a487c8dc8621237546f68de91c30c5a471a307c60f28fd515e254807b082603d439987f1266a225c09e54558be248d2a29c03d2ca1512ea2591010a8a43eaa25c54d0a8e477aa21c1712ac50f9e30283e728495106302840d0d7a392c41b938d25a2) (ReplayFast.packedGroup 6 0x22c44568883115622940618e750d1240825adc6891f2d2b5ea0088c294930c4c9e389388e471c8c1764a3981020e224edc4ad1d51272e3448968939319fc7a449c789563aa24e0c313062e02dc5244965892e276a49bc0a72a51244e3938dae918b497c92445138a26272a450c4e71cb5144e489851315962722436c6c91e75144e56b89c10a2621b43f889c3138d144e56b89c10d7a136c28988a116b61b5a450ca3912ca228456b89c1093a244c36989c70e8e46a416482cd118a423c49b451395ae270426d851316b71a244e34b4b86363e0a449c0b711252b5e18995791225270e35089d6922728e44b289cb15ae272445089c30946287c3fe92d11dba24dc4a8891295af28e44b284c7898e398a51ec2cd2ad528e651e89c91472270c565c4e71cc528e651c867f15ae27044508acb126e538c4e34a39938e28f44e4932d0dfa270c73182f11472385256bca3d08f22722565ca3d24a2272251eca3d1386271c51c8e81147a270c4e38a39253a271c4e08a3d13862b1e250922c947b1b3c4e383130a62147c0b981491396040c9ec86a11d0a54144e04a3980ee05b44624a338dc617ca264c4cd0992124a518cb3f01863502419c5e5106525fe24c923b1b51256e06c8efe923f0484acb93372b51242e50f8467279d20560bc856d102921c62c788708217022c085816f09ce1b24731814b029236946334681824228ba25dc16f1f1211fc98f42a9859a048497591090e85042e48f817312fe12ec045810b0d0213b41548a39121628c40028a3a92171be49939349086612aca1142a983220aa42f38c270df2242a2f3c6a50596049c4ad42a98552179c611932717e5179e09382cb145e4bac3a1874524de1f3c96b8b5b01b2038425a84c11d82171c1dd8c010bce308a340c4ed026e1be45e8800525762f1a085c1910c3e28cc3408a2b0216311c5ea46818d02064248ccac70f511a0635282cb024e08e434088530f52246451f4a3384722f4416582ed0f4a50546154a2f80f6129c516d485027925fe25d808b158a25fc4fd8a2d15a6560456a4a2d93f601ec37c8ad526fe3d224bfc97f15a926f611c82cd07c22d2a4bfc9fb123e12ec0458173158a53a40c8823915b2249e09086a5059a59b248fc08b0976247c51d89fb2972249c37e86f9032228e4b3d8a3e924f13b451d80051462139ca41491f81820d3c253807b123e2b5456281210fee142c35287252a021be495c8e1d1c325264566491f81820d3c79b80c10df2247c49081371aea2f42490c11f282a0a9248fcc2b17aa28fcac08c26921713b40028c0509e628fc5fb8d752576309a25dd397011511c603d858f083e4d8c42e885f24be0ce43ed42a98df2308a045c2a917a6022c2388190811730a46168a3d01160a9c56b447582060552045c2a917a604bc0458c1f05ca18d2045c2a917a6022c23a8191147a01b425193d10176580c03c95d7181a102ca6f84f688eb0aa45e984719252249c9b642a98552022e0458c2886ab04843528edf24d21fda154c2a918510d46a64806c855328f41548c1f0242566c5fa8351182e064c2568c0324224b944004351947a0aa460f8121294d0aa6154819102de28f461484a90d4a048406092eb2b0201ec3a18725184a142c968835508e211d419e8c0d085a0d42238c4bb255e30b21aac4e318590d460e3834f06760d541a88f2921564fa4020943724b50aa651e8c290d4a04840b880c1277601b20edc6a904ba0aa2045cc2d08e2064451e8ad71252249c0458c1f0336076a045c471032230b451e8ad71252249c04584ab03b6047c9ac4471947a2b5c1538c2c83b74db45e9408b947a2b5c04582a7032215ac0608471184a560420f81db17a511c606086ff285e42f42098c02854f2ab4036408b947a2b5c616808b09fe15ac27d8c4728d608e4485408b818228f408f808b03220b3c23842a58e864baa045cc17147a022c16c8bd281171274168808b0291076e17381db123e307ca08856b0ee614220edc929124e0b54173824f055a0a9c15a82a50ad6076c0ec81a703524a7a48fc0b92179244609394d105192436166941516950cfe206833e921730949a48c0287c34b449c68605081a0f82445c0b9253911c696692ea87cb1b9c036433f859e056e30283e50186056a060c0c117ee0cfc5f88a2f122206445f984a908e210cca7f8bb5038e1be423f8bed17ea1d1c01582c90c6a2b22238c911032203045178bf3095213b45f48005159211c45fa888726de2f12443c121264911c606084ed17e60014564833f17e2242c486850508fe058c06680c725c10cfe0608a2f1222064411c833f15922fdc6238bf2867f24440c880c117ee08e49b79305178a02ec06982cd17d60bb420686051dc61e9207dc0d326090306488891f01f61f1c51884af03224bcc5198239018228f4a208a3e818308e428183fb110e222c51884ed147628fc00286a10c0a27ec5b4887710f21fc499d87df107a556c79e86392262499405d80c108e2119419f85890b92058c0b3812f059228ac9df828d222e0a2207dc91f0f8e12bc488819109da4bcc2818921047203ec6008c05188e26f456540fb81f6302c00289bd159903ee0c883fb047228b4497892d185600142548ad926de2f540a481150296040c07d897f2a4d28b65fc87a5047228b41764bf98c0a4e349688f3d08de))) (q (ReplayFast.packedGroup 6 0x5440ae85130046007c16d84c7159610144b68e63017203546de44058df6251c1f3890f28d6387c73143e78d92542216dc2db024a05442898023003e03546de8e6285b70f9c36482db1142277a16dc52d0a4e18741f382db0d9e144c202860513d2139c4fa440593a615ec73143e7824a02e40ae42db824a057403b82db0a5a149c30e840507ce05cc4f4440582e6277a1f3c8bf0a250b6e29685270c3a04940a8815d0a26008c00f86fd1cc601dc4f489df01aa379a120c4af1cd9049612082db09d605741f38e6313ca04940b6874b268224f423f86a51d52273481a82db2ace04961f3824105b613ac73189e502ba229c254896d024a24f435284050eaa273437789d68eab13ac73189e50626118c33f93bf0ddf38dc4f44405927a1a944f281032a0a1012092c15d04820f9c45382db09d6398c4f2812f05c24f4409281032652101608c89cc824b0494754847d049e0ad410982aa824b005c298851f0d36093c4a8812487cf0b6c9b082db15960574289840508fe05bc3aa940911423aa428186bb07f61c0ca2181490176040c1f388b1129a27dc4f689d509521814377844310f251343ef833d2ab626843e389ba87cf1db43c483e7116a3b54452478992aa3b5449c43e789521a94a8289d90c0a0f9c9679591067a26a43e387468edb1e245c489cf09b61db2436c68921211d563aa851302ba0b6c202816f08fe2b2c2708bb5062614c428f801f281228e475486ff12ba1a6c4b4889b12fa24c472994570d120d4c7c0475585b610140b7847f0eaa5024281866305ce0b8c15785148eab0b6c56582e7080a11fc3aa440585b605bc98f82da84830b6c12084048f031a9409087ec848305b412046b3a62a09d422f4241a68211fc75482d702ce4dbc359886d003e005c04184ed02ba144c293851f110a0904103823d0b4a1e042ca843f08164a8c5a34885802e007c04185270a3e0c040d685a50f0220c4131955525451e0647888e3110a539447f46b38f0219fc1898be90a26102c3a586b30f020b5c0ae84a1062613dc40087f1266a227449c8edf0fee05b40b285832ae922760ae84a109ee200499a874b0d1212842758e63129a549c08195668d671e040ae84eb0d6622943448e6311611e064ed84eb1cc61d2c0ae85130f0224e44ea86a509ae23523c0c16d02ba128494e93de8d6719fc1898be8880b0b6c35984eb02ba144c7318ea9095a10143508ea9095a128420584f710021fc43c088b1113a135ca3988848f030c4c3c09222880b12844fb88b5134a287c2028d3300f6200423987c5266a30e44ab46b382ba144c43686b311ae23444ea84d30d42005c28f801f05c6102c45c919927a2093c4a882b5010223fc951821304023cd2468c15d11a24fb4166893912a2245a46bc15d0d661a84436851312d225f4269868911ab102c4a748d182ba233e26b86a112dd22ee49f88008d670574436898513b22eac43689f702ba144c45d86b30816390c08195cd125d22ee0ae84a10a26592c40087f1277e24bc4a88954917312849e188010fe222e44e1894c91731ff49688edd07d222c23a3cbf513190bc64dd8935113e53944d442db85e205743a38513004a005c00f80231196220c16d88d5117222ec20588d117d6233a468c5310a3e1a6c7548e810ee605d2467c3130a62118c127814904f60ab40ba48b989ae128420584f110021fc4189923717ae231c3c0c67f278d0b6e3c086fb05b51e067318781117122fe30289d285e30bc428987471196233c204852d02ba128429388d70c3a181477d8e6311aa135c96c942485e3144c3a388cf117e235c38487010c0a398c1788eba917f14b4293861c8e8f139c46889c717ba22fc0ae88c70936005c0128023003e235c3a382cd1176254445c4bdd89ce05744e381731cc6231c0a488d50936040c46b86a12a052f0e05b85f482b710340ad49f59cc627da4e9cefb1cc5249611f9308832b01ec0ca48d19cc62352377c6050d4e1bba443c451206d0b6e6f28e6282bb057428982db110e02ec061944311a1221e16d82d502ba22844fa817309ce398c4e382d9128a1a9c45689d3093a110c4f886bb0a26008c00f888701aa059423f94090a061bfc1fd89eb0c0a50a4a268879067a1f7c4cc955b0f8e26da443d44311a20b447f742db82ba22b4289897911421aec4fa84e71cc627c44e389d3093a0b6c468816f26c2221c4a242db81863be44a2895112490576456851313c2102c0ae88d105b602ec9e88945260a2f0c4f884d717ba1ff4968816d12f23b744fa4bc382ba21b446842db82ba2344275851317fe22b44f0840b09ae2f744048739181a25e40b682db128a2f0c47d4c0d91f6292e03c8c6e82bb144c011801f02a2035445689e1149617fc061815102ba05d46de8e6318071c147fb4a4b823e030c2058a4b273d05760ae89f50c0a27ac16a82410456073c4924bff9cc627c247bc689139923a61898689278e27322cac8e90b1e165447b48e9932216444744bf9914a1a244584bab93b21a244fb4b89939e1a244f64087938e05cc1898017003e42cca7e8bab218a021c7998b8906ba2fd634489a097e3030c7fa4beb8206046472188c6937f25544f489bf13b21a941ff868912ad2fa6256931494730c4c00b8315003e12bc21a8a3897a7232c5e3c00513592da63e79246915714c428f869b1756) (q (ReplayFast.packedGroup 6 0x19864ec86611bd927660fa84472b9e39bc2a6803901120d3c1c185d91ce61d8c9508321075e27d2330c1f50cc239cc3dfc3830111198612281870cc239840f887bf01c2374a3dfd49303e9198612281f5088e573c73780390a9a17643b292cb0ec64a8408186610ddb524c0a6466187f639bc26584811ba60fcc06d8db103da39ec1e883ad0642363c1a78e7f0c9227622d1c34f011107d66bf86611ce62f1c6bf81f51cc2081c72081b1005a168a330c1f51cc2399c5ab86ed03ea39843308ad70e123a1a376cd7f048a061c73b86ed06be1efc7398be903f11bb673b8d7f005a06fc0c587650ff615040fa8e6115ae399c3768e7f0aca166430f8e8705f61c22376c1f51cc22b5c73384850dda383417c8175041a05aa376c1f51cc239dc6bf802d037e168e0c5875b25922ed20facd7f13ee35fc0fa80dd1ba507d66bf8231168e07d473b85a30c8e0d3c56b83ed087d168e6bf8231168e07d473b834f005a06ec0c5875b259239fc9458e4101ba15dc6e985a30dda189473d4b479afe2d1c0718db0968f35fc0dd802d031603746e9875b25922b5c5a38e7717d62fc437686472ab91bb673b83fb1afe00b40dd818b0eb64b2456b8e67088e39fc9458e411d0e019c6e2865d174e0a545d78bbb176e134c73586ed23312fc630f955d1cfe4a2c3128e411d0e376c73d4b47837600b40c580dd1ba61d943fd875b259215046d58e7f0442207c72041f5848a061c3df8be903e92b5e56b8b471afd2fae1d483cb113e39ba5d5c4ff1d0d2d1e7308b4713ed168e2a786530b452b5e6bf8bab15ad2d1e5a38e8697d3111c1a7835d1cde0f240074bab805a187c5d58e7b0a8e2fa473b81bf03161d943fd8e870c9a198c73f8e730aca35c25f4c4770cbe19842804ad79d0e2d1c6bf802d15ae062c739875b25922ed45e3c0df1ba52ed610782071cfe02347204b4789fe383256bcd7f090211dc0df81b11cee39042d3857724ba0e22122cbb515ae2d1c1228e8715ae19645e34bdd8aa60e223dfc4470f7d2d1e7438bb5168e19fc56b84cd1b761ba25e3ce7b168e022c3698e68976b2b5c5ab8e66975711dc32c938096af0be47064b479d06399c266826705752b5e7308ad71bc639da56bcad71c8206bc0364ad79cd2399c03681bb1afe36e414a8e6b05d20ab40c84acb807601846e147bf869e0d741af8e6f0f7e39ca524ce611b62038c6bf49f781d239ca4facdb1028a38324f4c03b0892113404c8b5693b310ec9358e7293a711dcb2949cd92ca327a4e0c41d084233424dfc44709a1269624c9372931f322464680b915dd263620c8421199d25be4b78fd923c20ec48f3496f92de47d41d78fe292df0eb41d98fde92cb1adc694495788263dfa4a6cfc9129a3f2a4aacc8f063632ca4a6c3ad1f8d251e04c814c821b16cc086808c8f6f1aa498646c18d121b02327c64f2ab900de01b87b6927b12449db4939894e34ca46bc4db11ad227e01c889e926b12a4a9349318a924bda263c4a7098d24a626a94ac921f151c98748f7a7e65842307c4d512c90e8e1d1860e91e3152497e402b8d9e00aa2e1c1ef1c49028e05185c291d33a2403b45f989b217e225bc311096d218e252886291c70484b1644578936115a46bc49b224923561d48d2291a3128c98d48bf824e46aa45cc4d927b922d6251939a91571aac90a48a78232596a452c41721fd22862a080352af5227e2a6956502ed22760238df7079e561ca4e48859042209494992791b5e000c2ec4789a1d606e4869476d836a536a3aad49f230515ee2bd8f452226070488e457b8af606d40db8f6a8af73d540dc91568a2715ec2898e928af753548694513835e06cc8ab4405ab9210143128629217d1016841862121010bde86690bd0c46432a178cb29166e1a2459a42db95fa2bd43448afa82bb23dc4f24125a3de47d431091f680ef01dc2024087a03213fc811407785b604940a8815d0a2614c4011851f003e021c17880d500ee279445389e9023e1a8406182f72802263c425869b11d2402c17e902485ef2794298851f02924f644748ff480ef128403b8149020615ec91682f71d02229217bc07705ed15ee25088b10186102c2638ff31fee2684218870085e304940ae857b00ee3a0417846ef80ee0b62178c2db0a62057428f869b024a15ec03b81510a26008c00f80d517e2049400f81510046035416d815d0af601dc250851306260b64178964b10024cd437789d51162030c9cd84511fe11bbe0ae82db010e04942bd85310a3e1a6c03b82d90a261a2452494d7137d15ee0438125178e0572043c12502ba13b4002812502a20574298852705b605cc16c86ad09ce536425784950292040c2898087113e261c263c4072891021e0a885310a4e147c4e3869b02e60b6435684e729b20c4c18b852d285e29042fa83d109f2021c867440585b604940a8815d0a2614c4011851f003e1014263897d12da271c34d89690d12001406a8961018640943818433203a28e4203895c898f0b6c092815102ba131c0ba802a898f1014092815d000a007c09281510046035416d89c709ce144c2988527098e254435694d9095e15ec3aa8a4109f61bba3aacad7130d1bbe1898317252d15ee44f89c11155131e16d812502ba24a4446892f1d8e245a202c15d05b613b409281510a26008c00f80b901aa030c60142db824a) (ReplayFast.packedGroup 6 0xaf273ec255255939eea3e80069cef39a49d0943c9ceb13a435593689cd30e547344e538a3e14c47294e7396460cf4584450b862a0c5c2854e6f80f23c8a736c41711c139ae308926698b7073c62d4e6987fa4faa640c2cb1901399e11c870f859a1c3a732c41f26a90af617182bd28ed398e9b5932a9cc3111c84692be8c6f173431b4e5b8302060c1124d139a2609e2729c611062e52bc03b4e41846253ba71bc67f292d345e4a88c209a2b44e427f91369a274e5413b4d11884a4d0a687c1f907ae0f5421787409a070b8c91f4ccd80722faa224c4491041325618d8b0898b748f445e474f884a1d3a2cbc597031918de20a863698ab526c067802698a31b3c62d4b5188ee2d425fdc2cd0d012e4e33384ff0cc92d4e2038ca096234e440764a79a05240cc27f90308b2316447c884732aa11f2e94687ca87570eac91a49a9a19607b47db49a78d4210642e686bd09ba3a324a0c413000d21c6267950885bb0b74b174171894205c237ec4cf07a51ae607190768a170fe403b45099f2211cc9d7447188123b8a1d5c26b03e50c1e1e581fa8493034c1154241859a128c175824920f5016625192af0e1e048443b887b266a48bc02c813c82d311c412089a9134e05a41d58b1082d305a468782411a2e29e40cd830688e332541208e53162226a44d38940855348c430942419c6e0902124c4b325fd09065fd8c511a2e05a46878249192a05b41208b108493345c35381691a1e394c1668b11283a34549548a788483066c53c417184924b8c8a6416984822c444d489a702d24d9464a41699a260aa468a8d1704822c4471b8c511dba21dc3f882e702d21c0c5218ccd0d722e4a0b4c2a91a2a11c46888a7902d232540b88d130952345c35e8e3718a253f41668871199905c6120816f162105a61208b1102e205a4284847f268105a62388241162205c416e816901a653f421d447184822c440b7824116225524666940914f211fc03d81631e660174a2b4241848229e2183c2d918a109065c980790482344468b8d130d422d4a120cd1708e209046818e53192a1bfc36342419ca6325437f940104823332154c2a9162229e468b830708e33334689811f0d424eec5c9430785522c447298c950dfa0902154cd1314f2345c25486a108e2344437c9327199a01ec1838c951c82314428582cd0552160c340833d0462306c681430788e2344437c8171060d11c668b86a114f211c466684af18aa32547208239124e3142729ca791a26345c5568b929c831b3c9b08b111c8208e46888c5b98b6042a720cd13188e29e271bc95117f51c3e38792ae9c6b06cc7a246b3a5361aca712c183030a4bba711c173285d387676983cb282138661d8894c9c2b128c9d94525a306443c0dd8f968a3b14742924e0d88f611f42c04e018d920aea6f9c611044d37b687894b11ee5379e18a831707e201da6f1c255056d269626c89a48e3b1c74a6646118c2e01dc30842ab8bd2565212fc25f0555374e9a290889b7b104418d82f48e3f128427846918e3e1a426ddc23101d203744484db180f62aca6ccc421208a484a6bfc4210c7535e6364814b03be0ae2519c657146535c68ab81bb21d534ce38185068db3136c35e86a10d121b644eb4d238f4a1eb4968922f121530b699a88e3020624d23dac545185a1ed42ea4cd18c4618ac8414c6f825e0b94a3b4c67a7aa511c9704c65894e1f1499a93fa985b15140198320985330a407080e91e1530a679080df1fd5309683f8f2901c63eca60fc541037e482260bc0910362043212cc2590cf9303635e8ef8852f0a5c2494c039dd254dc24b849d15352f765ee85a697ff06040c1822697eb42342f947878f0e1b5a5f8ce7d00ed2fb6171947697d7151c93d85d097d309fc3718eae978f154c9f24bb586f24fa25d7ce011de6114476c45a9870616a25d5cbab037a06ec6cc4bab9af2070471a4b578da63baa5a3c1b72bf12b5e32095d4949313fc385478b8a961762287c7770f1637fa177c2ef0a1e07324fad29325cd19866ff92ab0ef24b9a224d2931b5d0be601f8080802b0be400a41f58c3e477200acded1cce07d400a8e23099a098c1388e651d06170c3748e6903ea005471185c31cf61b4c0458447126239bc05b8a6e848b59446e6822883eb00547118245007e36c40fa8e612ca203646e94245949207d600a8e23099a57cc00a8e2303ea0054711824504ea31940a642459d06091417cc0151c4609bc7334245802a388c12292991ced09166f680151c4649f47378451048a35fc223848108ee160c1ae838d17d9091673380151c4609c4741826f1bda09146f9927d0ab6098c7378e7b1cd239943698930848b0054711826f03eb07a40a6401583ea198473b80151bda00f4a298dcd1ba639040d9856900ae55c477641878cae17ca00ace0d002a374c01a86611cee061c1228e41036615a402b9571031509160fa8e6701120be4330848108ee37340208387090a08140b58bab02e9061e0fa80151ba600d43308e77048a061c73081f1037a00ec0c5875b259257e46e68e40802b07d4122818700ba27d47068015121207c200ace6703ea39bc122805d0cc239dc22584490902120c04082f90112242400a834f1b62083c103823f0b0239040d9889f076639ec74385ed0e0527de020935293eb07d4020965093b315040d985690b31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x994ae6814d0166052497b823d04c607cc9a985c721ae128c17e86bb05ce135c34f8a1f0ffe3d8436b86db057e1e7493c9287260240bc87e845110de2ea4a358ab88d3f135c11e81cf05aa0ad491f86cb04ca098c0f9825521ae128c0a680af01661b344388e252646002ca5f8dd1003e019c62d88330bfe187450f83f30ffa0fec968878f2816544434f478f89ae4c243c750d785aa073c15a824721ae283c52888bf1555435e16a81cf247e1b2c15a8265029a02bc05986bb047a389497b826304aa300c0f98a1f0ffa4b4486b89f9142a49d451450d789ae4c8ca5f8dd1003e316c41985ff21ae54eca145323839e22f41128edb2ca220c298fd60911691e863d08aa6927f3f1405c8801127e2b8a984c4d726114c6e05c89d7140d21a635086bd0d1221a44eb5317824e0b44a7d934a8f1f2cfc508878f15d94c367d881bd03763caa984c07925dd4bde11e92f69cdb2aa45278e6d14f9223e4478aa6a5ff279c53d52fd80e6290297bc1cf270e099c1328263263a118c0f981f1095a394a97acf251e621b4c79650d79552294c86b8aa4a5df128c08f82912af92376251811f11ba55f2181c2c9060519b63368800a5cb16d430e52e397a24d4461541d383f607dc0cb81d2a5c32cf45758b4126be2b0296fc2d506054b6611b94e090cb09fc43281f2a5af293c9a88aa89a2709a40f8431d830a05fc6894153863a1a2c0a952cf8592040c5f252cd85922f92963c62122e14aee0c2852102fe14cc34d82789a5331f4a648bbc92532efc63f89291a513fc6081961e97c318fc5f08610976b0104a464059859a0162435c86b1769018e0d88062855708fc155476d84621db2442c547110924f6245893c9ca70f3c7f845358a6a394a3face5b0fe92b9e1d48ae68f6b0ecc3da476d833a1db2957c0d300ee51d2366c6cd296d4aae6328800a5472bfc05c8cc69873102c6494bdf883a105c641466d883e01ec3f887c5266a30e4431400f97be003c336529f84664e923e5c4a70f96492273fce7f1e114a667c18f0907663e5294bc1b31e9920ae03d882aa51b129c03d841327814a2603d841f1f19499e26d9266970f139c5c3527da4fa2a9a0e8c1d127dd2e1e2178b868027004c00f94568027515c0098011003a01748ab52838c2e08a2540ca11000a2a02932d265198d3ec67909081037e410a35ccf230d723ec293fc68902d10a6620687e8852f0a6414b527d94fe001450747db8b1e01ec20f87da9df70cec2378efb071d49ee27186a728623b72934d27f2445499e26e81689dfb03840738efc9f4303947d0526595fe001464f4f379e6e27fa31ac16f0c6a11fc281525d82de4ea4281525181b63c3a90dd21b07ed48f6646841319353f7603c807d14e1121e2438a249f7f3b545c74fa99f7e406c0728fa89f7f037c06b8fdc9f3f48f47df80df1f3d48f606b80e51ffd48ee1a785a49ab302bc0a29584853b3564416429b85360a7291bc3cd088140d62018417194504a60948162a043105c5b947838832347a2ebc23b0f061dfc93c92932041174e1c190348a1b174c28685d69d5f4ce4abb8eae83930d3c220406383921d6c99c405f80be018a918d32f245b5244a99521f80fa323a90ad24f0af218724c6c41f13192e0e5c1807b1435482692791d4a3bb12ac35951ab8aaa4b128ccc4eb2871455e9ea8162a2734f540b55131ab5a051487651259a2211ecad7510f81aa443c963511d914e29ba88bc49d09b201eca69510f80ca03520b0c16102e93b467688ec308a237d2004d29300110dc6030803b06e144261a7843a866b0d3c19a50ffaaee36aa875c1830721439601d9490903f1dac40f50978072425a86cc4211739429e82287292bb5425e93c920ca11f16cca2f904580624a0a489c91301591c9e0488727015940d601f87ee9e8f0e0c7a350339b7e370a000c1af0a8e363c4108825259249e471c8001264540961bb929a9e8f191c7a349d987b657ea0d1c1bd0a8215a44ec881710324b243ae81a300024822810cd6f000648221c0d5c52b450a7614e849286e3524404283710702436280ec06105f1370e01d8dc29383105c4e050198ad216643fd87709d6f3adc0bb500b83921d6c0bb4ff580663fd27a3c5711e8d3fd690f83209fe31564a284a6794ce28022cbc5410b2d3fbe2b7805b03453f8e01d814c9fb300fcb284fcbaa9e52aa533ca6714e13f1e52a807d142d3e066d88a0100fa27e26d8c0791b612ec698b8bb09e7b347c0028d629e77314c0028c70992b2c5c64a8b2c9e6f295c0028a609e6b2bc42e68afc8e4f1c9c6b74dad836a436a182cdad06091c46168871096e301ec03c8b709dd73bac7d84ee987223ba2785c75110ed3bee2c195509de71c2437544718c0a11c24b8c6a512e13bb64a896029dd713fc7e44ee983a60ae248cc12112313b5603d807d1451244616889109d7715b430644ef9bce13ba17dc2fb187d36063138d80927b121449e4eaf8372429a729c3151ca5307e0168c1e9d27011ca0f43a388560e8a748d09702910d56254835495cf113c5734e8da1a24392744c34f25bd3a1e1a78f3690c7107c431478189521e0252ec23914b929361fe8a4c9cd7060ca32495ba9f24a2406e895a9be71aac743486190c20e3a3fac6110fea39aa017c02f1be53a1e24686a9281d3a0e11f88bc9cff036478a42bda7aa) (ReplayFast.packedGroup 6 0x3041f2810b095627ec56494f50d3a219456282df10ce50fc95b92ec90cf0c9cabc46ef896605cc06044b387ca0d3c37784b290cb3c2c76e44b393f605bc2594117911a222408b46ef89560d94036469d82de2b621f2c3e5032205cc060834f0967071c08c9579029e0f2c87643e587ca12ac2768ea9000a24b44b28a3f023e12cc5ea869d17ee50046ba94c08d3b212c34e8b8689670f940a884ed147e00144b2892d09563aa416589190ea245343a98c270c2621cca5943e5821623cc167887d05af1ebc1f242a7983212cc16b8acf146a0a9c60a42d7982a0b5c608816f0292245c48a814b28560b2408180c10216306435e93f710ee4cd4aa98a3489670b5c6088917122a06442599365159d12ce60c82d7182230540b9800502d250bc6098a35150201b216bc6ef159e12cc5e593d1017628d425182d70322575c603840b09ee202439c87ac89671bbc5678a3509460b5c0c8812118321a9c166805909661aec9e18e630ff91ec699a94c500d90b5e3778acf122e05b60b682d71d1a05223d6c06d2c06539a38dc7a50f5a4e3491795ee8ddf30543778c190e3628d2377cc1929ae2f2c16786ef03210f9e11883e70d6919c605b86708f433e4c0d891328c4f189c3119107225e06c47c74711a1de46048ff863323ed1c06380916d22ee188c8bc47018e0218b4313917c8e034b1c8b746b59cf218ac31891fa87cf18a431991f0877f0efc06c80e11f910efe80480e71f450e7e1cf83d4861341dc0e08f22860b080c100850a86071bac0f6814a82af0f9c0ab430189661c42178c4a916a90b564e082d485bb1ec430942d5931a33bc2098d18854b02cc0a29318850f02ccb1d41d1815e07420abc95102ad090e44b8f9082af0a1c0ab8173243108f6689814c83df0efc0b3ce7f01ba038c7d5415782ce07bc0ab823d18e22cd46b18d6102320a1cae68d1b2c3a137433f86bd282a219c16a423d83de055c44784d702320a1cae682432c3a128c33f8a1f0ffe3d841528b4315d21af4ab586d7059208f44b942a58946287c3ff8f610cfe135c1528c7f0d7a0b5636b85c7047a252a152c4a309ae4d444944243941a4bf473641ef82ce07bc0ab824315ca001416e8c52848707bc0ab828704860a9459c88c9166e232c16a82c9047a3d34a8481cf2aaa1c04365943f254e09545f080af004e3a0c11581ab24550b569e988770232238a152c243024207bca8b815705aa2ec46b2884b282a0a9467942d583de0c22121c1ef1412001497f8fb083df12840ab81ef04860b545768aeb0d42287c40081190fe2128435a867f2522118c56e8f810632107463242d581723a72121c28713fa294c52880b927da0b2418241ef82ae07bc12182d52b362c2c25681930ea2542c58c42d58942287c40093350ea21fdc2568db084870a1c05c909b0e02090c18082c9253a23420f7c6a50942055c3d084d705e2284435e83030486046450886bd09ae0a1ca1f95cd2c3a287c16a8e47039e1ffc0f78f6110c90c0e50882870e02282c210830329d90bc679f815685bb02dca1f41579806055c16e8d4b0886059c6388d611ac61af459a8ef919aa02ec061833b1e9a21c469b865b0e010b760b3815705ba2b940028c531e9a279c38042dd82ae0a1c17882dd1aca2cdc168902685bb055c17882dd06130b547a695550e02091c4f393171b590bc65048a9f05a22a3a16ec2f12c79055e1438157047a509a0abc2dd0fae0a1c95d8c0327861ff43ff926f0f9e0c24a888e25127e2514574807318ae105c11e950905aa3d340e795550d961c0412a92a717c222f411580bb06ae019c0ab80d50982251c13487d4927f1f5c18493c310024cd4a628bbf03362afa184d2d714190b7649f816d050e0b741438701061124fe60190fd1d3a02e48168aed15d61a8449f502d824240b48178b2ea05b287c400933520593a7614390d70e02090c74e50fd850e43f44fe80b9243143f6a8c8c030f42135c9e188010fe20b5498d82870609435e14383088f431e84507502f900a01e4560502da9ca58fc3fb488f911e2d023c3c5cd0f0e568a813cc2d299d09861c88027056e098477447e5ab1a1f9489c4fb18e023d323dcc7b9268d3d3614392de9e7b107c96c4305860a0c02712c287243136b679e8b38929f13544a74d2989aa134c0b44465823e100c3f483bd0e86119409e4c5ba82e5312148c4a300f20a449094bb1966e001468e4ba98232053a54dc577060d2a0635091a48a13484c99b850890db3ec49868f1b0382412a143c3e7050d149681381b720590c1e292830724e236b230ad4d7026d0a1e16a81cf056a0a1c0b986148db7126c436469f95022aa2292c3071e8206bc7a643079eba49c487342fd87920c1a143c28702cf0b5c0b690d12ac2059caa192ae850f0ab416a81cf056a09940a680b302920bf4ae68247047a1a7c3c792f704ce098c36d819d294a14941788f3b050e3cf2547ca9b153a2a3ca168a9e90df2cdc68e80051ac11e3e5d88aba8d3f0b540e782b50d3e05b430a469f855a1a7a36dc1cf264607ca34fd0d705aa073c91f86cb056a09940a680af0166052417e86cd047a21c471292f704c609540f9869f0db62ef405c8ac08db7128c991800b294a52fc6e88067003e316c4198edb0c3a4ff41f9952507f64fe440087f1266a4b8405c8d288d3f0b5491f81cf056a)) (q (ReplayFast.packedGroup 6 0x42c02c8bd500b230ac0c8812100b224ac06084a309da137c3528117054e110c90e94e5100a1ff43ff8801011601c43c087cf0fe24cd46f28bd71dbe549c1aa867f08a21a0c34585830ace040c5fb814d014e050c4e6816d08ee05cc036838a82e70f342188ef282db0cec1618efa828712dc90b411780b20304acd8bf7095a064c3a8950b0d6d042e0858059125e05b456c410b823e0164060810b029230ac0819597266a0464400828c8217016406080b9185501b636483c50299016602c80c109da01b40ba810a81d7396490b406d81d601b41538119018205cc08b80eb018228ec0cd877317a1045e03682a701d604640608f8b0116135c08b82ad028605ce05c8148828703ac3cd80c0822f03ac060806d054e3e2c04584d70232042c05c8a3b00e6128cb1492e2821701b474082a681d7030402c806d054e2b5425080eb0116287c40093350fe204644fd810b252219fc377410b80b227ec56a80eb0116030426b94dd159103ae075819100b201b41538ad501823b3c9f989fb0df62b24569866d1b4d03ae17380c100b201b415384ed298d016603682a7018201640758191147612842598a2b059a55ac23c808a81d701640368117054d016606084a300b201b41538f8503220304083847917a228f4045405980da0a9c7c281910232030425184b300b211e40458a1f10021fc4a66867f278e4a4418c869917890166251805907d254e2036c06d02164dbc0758191018205cc0a1811d120a0f7a0a1c06d02164dbc0a1417380da0522085c10b0182487440087f102e6022c4e18ad482e7042c06080eb032227ec08e93971589042e06084d3092e03ac0c89351021628ac80392e282174e5c075819101820b3c03684ed127501b6085806d028728ac0758191059a030424b84d327860b5c404411d892e134c9e188090f5e200499a87fd25a24dac16686a704821bd2036c10b0182125c26993c310121ce43d78801266a03ac0c880c109da05d403680c12c06532403c82ed027a0b2408e816b0176034c3d6840b1791042e06084ed01d605d4083c0c109da0b84aeb90d100ee0662075c44f05ce15ac0754105892e134c3c340eb85b20414060849709a64d44075810710024cd408280c100da53244fd40eb81d6022c5f8816c81d7041c08580eb1475042e082810710024cd41a880c0820f48740604105818248745158801266a052408194eb00d903ae35088ba8183041408580eb032205cc060814307ca1a2426d82bd0206041c350946f08ad041e082814307ca042c15e81031dae1f9c92f810701d606440b980c10866309c71192e9147e30140ca8c0e886704140a183e502160af40818ed72496215c3f3925f0d1203ac0c881730182218c51f42bd820a03ac9dc8190828728ec08280eb03220af456a810b18561af4083817302860b645e842bd820a03ac4918190820f0414075819102e6030425284a7147503ae0758a3b01d6041c15e8433124222245e84433886603ac08382bd020a042c5f9843514761cec6058345059e1af430b83f701761a7239dc2bd01d6041451d8107059e042c35e80c30d3b3be43098bd124de1e9477682ec88670af408380eb05ce041408586cf0e06308c2198bf30d8e0cfc6054433857a03ac51d811f1846041c16784328adf186c68844f9841a13ba219c239145d0af608280eb057a05bc56a42d392124e2c0a642bd820a03ac060834f15aa004c16982bc87bf0b8c74642d3820a03ac1698f890216030417386cf14761c0c740807b08660a9c7448c0085a7030427c924514750af61718634820f30ac075c2e7020a042c1f282bd01d624bc49682d302a2047c1479329180a040ca61814d014e02d40838bd504a23bb4013806d291e3e4403c94b3163a1d22083c10b07ca1a2408342d3820a0f940858ad90d3a4d840a4889917a903ae15e810502160f9476386d91386548ca1686db10ba040c16482cd05d21cd42ff8149029a05bc0538ac5049e01b4b20807901d603d405d83fb07be0fd456642bd820a042c1f28a3f12a622341f2810b057a27ec0a492cf1d190af60b789fa820f0b2c67c8bd710e2215406e926f0c25041651b8c21020a2f340838ad1282a1d0c60e91d30fed04160838ad1020a064408f824f05a60ab415a8b592c82308478c8215183a084c1fc80050d4230245fe940101862fbc7f6884b0ad5041e0838c1c828749d43d88876820f041c5e682bd0116050c1538f85032204842b78bef25d61d0c9688edd184115be256886518410af6171891d02da1b240838bcd1236378c15c82bd022a053405a836100da0abc03c89c904fd050e8e98cf8820f1d2c48d891d033104166108a3700da2ab460e405b8d7a1274221891124f620749988ef900b615bc082810702861cec6e7488fa4b21d0c0aa4199849e09440c7812f27a20b8438288ab17da0ad49ad811500da084c1008199029a00ec18348899dda0b3c08f8a2e8f3728ec25192e2851b48741534241894655ac0908241051a0bb409e82c50f364a2a438c10b09520f94344897090cf102c2518ee321ed12ce08c814d04a212cc9e384450626011c637469980f6369c20e92aa89671a6425946ef848601b2259c12f05c2093c97682b71156575c03b90ea857b076415e43e587ca0a9a23ac8f3235221dc33f933508ea0bca1f2c4b3018205bc37781910966) (q (ReplayFast.packedGroup 6 0x5c6f94527802e1fd228fc01718a9142e00b8c6689e3005c63744e5802e51da259c01717d9117600b87b688af005c4194433802e4f52213c0171cd5106e00b8e8c87cb005c2ce43df802e4d721e6c01710e50f1600b942a8263005c0984391802e16f21c0c0170d89046e00b811a86ab005c1c84351802e494a18bc0170bd90c5600b8536804f005c0134313a34e43c40df8f7286172ca40028d4a839f073c02c43059d2a3a9c6f842d9802e4f540b242d79c6238cc26842c385aa0b0c201840b1a310b56206841908423412161cd35082e341a15ed2ad255d0ab62f48058851b1284167871c8483550402c41f3a5fa01620c8c183030a0b2415a418793a6140a0b6c52f0a42140c7c483cd030d0576390805882af07cc02c410b8d923692083d52d00b103b6a2a8058816f48fc02c407782de0522012c7a9266a1e94968926f276a4ffc9cd4023802e060ca5d401f8946047c16585e30279005e5f88025004601dc00b89bb1d52271c45884ad13ca05b490889a11272200423987f10f8a4cd49eb9222802f02dc29a80231d5212b44e380770332009414684d7002e257444d845d11cd005e0cc8023138e009403b828d1f8a202439c8175002e007c75484ad010602dc0158883118203b492240b78046271c28f80770332009401185270e1602dc75484ad020e0b542cf8441134202fc4f6410780460c4c00b85270a3e007c24a84ad01060b542cf844123de47847c68de71caa0d742ff8987132208e412040b783321c2c28f80770a5a17cc011897d12da25844ba937113b6110203bc199004601dc4e380b702ea034c0118199138e02dc0ba8ea908fe2f3a05bc02302f22ea2012cbf113e2008c75489c7115a125425689e1133204640cc8979143e202439c814d1d02029c0ba86a30a6a08e44f5402380ee008c0128017003e1b1c041851f0a4e02dc2cf8bf1020e0af40ab815d00f6042c7c982c313e10576012807700461b1c5f887471331042e0838157016e0af420f807b0215055e5f88bf91159042e08380770046009400b801f0d8e020c05b8bf10a5a147c7c68f79084a1b4c2f98f94820f01dc0118025002e007c36380830a3e149c05b859f0a622fc434d831324023e5c8f4835d0b2a2662012c0b7004a0b9c5f88702804b2fc4012819912f900960cc8025139625e205bc2ad004500960118077020e009405b819912c102de0118bf10a5a147c4748bc3032100961d480250216066405b410b8a3e008c03b8e2111b502de4bc896912ba1e444ba4025804601dc2168de70bfe009405b86ff12f225a44c2895d28163c1c36040b7804a01dc011842d075214c428f8bf10d360c4c29691e923f20eb490285fb02ae495a012ca3900472fc403b83170332057405b802312fa25e44b489610d12183c4ae8ca517e20664011897d12f225a434480b712c214c428f869b0a5a17cc385933312e9008e05b815d00ee008c01285350c2e379c1fd817310121ce416b82d90eb2042a16cc0770c2e142c05d8de707f60c5c65289991c0e23ea16bc15d016e008c012853505b201dc30b8de707f605cc3ff8f610f9e0c5c652831505ae1b5c25f86bd1c9a0ed216cc9b70eb2230a16bc02517e2066403b8617062e329402c823f0e0a171c293851f0b4a1992012c023016e057418a8bf1033214c428f869b062614b42f9870b004a27ac4e782bd135e12848f49205075a13c440087f1138627ba012c19917e21c2c28f85310d36009416b823923050b5e012819917e21c2c28f80b70a5a17cc01182d70b9a08e48bf42d7a4fe26da012c305046206645f8870b0a3e02dc29685f30046057418a842129ee200440488030fe21ce441e80250b9a392c6bf914b0bfe16cc285920b040e02ec3bb9135103e03ca012c9b702d21a3c476402382ba2fc401189ed13e20c5447f85091161008e5f880b7137621fc4ea89f102ba01dc189830b002e0c5c0128023003e14d4652861711a626846f3946b0c1e0c6c34190b32162195c32e90af101642b2120c3810c6d042e34488c6816f042c296851f17e20b642fa85c70752005c18b80b7048220b41a8835505ae27aa1aac5310a3e2fc434d85270b3e0664385859524010d461fd851f0a4e167c0cc8bf10e16057418a8313057a0b5c25082c30e8e47148f18fe1006613c420d8803107a13942ff87270a16452410b91d705d2272c4be431597e2134c26b89d485af05745f8819912f21f5c4cc8239120623ea0aec2d702ba0b66449805882bb2fc40cc82d913c20574298851f0d361c2c16b852d0bea09042d38e5524010b6608582d7851a14d44d689e117e205744f281990a62147c34d852d13be17cc385933285872fc42c78746857b2fc45c489ea855b01dc083c42d020d0a9e0b7814a851b2f4c4f040ed80ee0c5c18a865b017613b400b801f01060c4c0ba88c100f61074085935701da3c9c461865707663cb2142c95100b1090603b8313062e02dc96941f9abc21ca482241f78d7a1c3a0ccc15700b106560198726832707dc02c419180ee0c4c18b8c7682f302dc02c41739a5213d20b6c9e5082e26ea085c077084e041e30b8de680db07e402cc06d00b228fa060c4a12c663f12036c0c109da01b4085816d054e041ca63416d820e030490e8801266a128c02c920f15b1050e06e80e91c7d045ea50921c811705e40be828480db) (ReplayFast.packedGroup 6 0x29c08183c50b3a0b245f28965082629341f18a8c86cf03bc0b284bb0332290c0b7801306ce01dc08882a70086029c0b78721085a49742ce8ae713650d9e282807702221be41538043020605bc390816301760d9c4d992ae82c7058c29b812f055e4aea282c0af054d03be15380af0a0a01dc1538043014e05bc521872102ca27442198537022202ec28f80ee8a0b0a9c0538077020605bc39085051d0205a420983e301764c12282c077054e05bc3908e81008605a44518a97078a10cc29b86a1059202ec9e7887902221f7c28f8e6915050f8e03d8b1086cf36a43f1938d1cd22a24094c07b1d1103be5498ce902d239dc697407f854e029c0b78a4300fe323409480ef198904a63908c9b0df24ae4ad68a61194e445c65840ef82de01fc0778e81196103be0b7872100fe326c26e8a43191a25dc91e8077054e010c0538103089e36a418d83330fce1f4c92380af194e14dc21680cf14c2515c03d8f7e80ff01dc081807f01de548c3908c9f00ee0a9c021807f02de04a40578981195610cc29b81110a3d04a607782a7014e290c5268c9081df05bc0778e81196903be03b82a70086290c0b7872102ca05a44b38c87078a0b249e988790fbe03bc650842d24ba026406788b081df03bc73480bb025105960b78e8081df02bc307407f82de01fc46886a101de3a0465940ef854e029c521816f0e421be428292b92b5a11fc24a88ff14b605a46508c8702c6059403d833d072a02ec16483e3055a1bec3ee87e10fbe1aec3e2873910f20d9c07786f70b063902468c16f19921be4ad68cb480ff290c03f8c9119920a9c053816f0e424ae45328cab222e327a03fca4300fe3144647407f8d42241415380a700ee040c52187210df2234464e897b09b236a418d83c5059201fa482c16f1f1211fc0b282c9054e058c04c850707f601dc05381030e4224244af890492131a8426c8da9063601fa482c0cd1161240e32c806c90b72a2442d8a4e91ff2d4c64345338a661a6c13e48fb80de009a476c1790bd60f62474cb711f8d239e30182ae91c7395c72e86d31c91226626684cb11322d5c76448d39ef23e5c3698f9491a332742098c8e877f0efc7e0900301b64552465c413063631e44d2487390e6232c7cc80e71fd5232e0709378919330a483f8ff301ba3ca2463cc8f193a25545bf921f12ad230e1d68ccc918312ac15281c6917f41fc84183ad20f922f6166942c912701f44a048898e02001c44488931e191eee3dd88f091073c3c0708f548e031c0444148bba80a3f8c04148b1822a044401348ad84a20aba243cf8117060014243425f971e2acc5c58c471431008e04f8183004604c412f48ab9e3a3c840d78f1a915317c41ec489b8132019c01348999dce3b9426841419d2e0502449cdbb1df90ff61fe91e0874f0fac1d3489186ba0d647b4488d82d2105c2018d2c9113038406d8f008e03037c3804883912203a47d0487f9ae221fc0df90e090ff07046b842498c2e0922439d07f1f6603647f9402f8bca00bc22b4871882e106432d486388421074583430b861605a2425c101004d20ce36482b8903f00b40c547019b76224406b8fc28d6b151498743e78e020f9c31786b4903b160418a480b84de098c95647f583aa029238dc71b15491f5e45f82470ddd1c6e0cc8a5f050a04dc38d8a0b282a1e9416787d68e3722a438d865b0d1f01dc34782a68fcb2d4471d471b8332297c38d812f026e0b342fd8aa327da2a8238dc2e302d602ec0698a8708161c6c142819914be04dc16687d78dce288a3eac111255d1d3e0bc85f10e9d1ede3848ece8f6309b437741d187d2487202cc1d100b10c0e18180588f5b35e402c4017802e0162152c2a500b11e6e5098058847b08f402c426184c2016217ec2fd00b11e565f080588b2b165402c45318a6201623c9d5bd00b11e1e49280588ee7343c02c47519a0601623a5c9a900b10eae1d5805885570aac02c4747a54e016222bc45700b11a3634680588e771f5402c472994820162393c8bd00b11c864f380588e3b4f8402c46ffaaaa016237dc79500b117f62fe80588ddf541c02c42238446016236bcde100b11b16ada80588d47573402c469da482016218bc31700b1177e2ef80588bbb177402c41eb83d601620f1c1e300b107a60f4805883db07b402c41e783ce0162059c0b300b107960f2805883bb077402c41e183c201620efc1df00b1075e0eb8058815f02bc02c45db8bb6016211fc23f00b117ae2f5805883f707ec02c45ef8bde01622f2c5e500b1065e0cb805883e307c402c41d583aa016218fc31f00b117c62f880588cdb0e4c26793ab0775016e08f86bd093a5054488870f00b61d0c336468f85c60f120e9c1d300b11a0e9cb81368cb7066432d467182364c7232dcd5f1532196c5998cb7050a04dc2f38d5a8cdb06d409e465b80b24a9c54c8cb713ba196c081811902223524278849d026e549c3a192d11dba50746ae465b8cb6016495389dd029a02bc17185348cb7016495389dd255e044473e46378222183e95785368bf7507402c45f58f2617b616695688bd315a4a0c45bd8ce201622d2c19915f100269648008850f11448e44017802e0a1a130c01704c1074e00b81d286af005c1ab459f802e1f922cec0172b41165600b8d588ad7005c8cc4537802e455a29ac017227114c600b8ee88a5b)))) (q (q (ReplayFast.packedGroup 6 0x132c0cc817907ae17c4351826f07a71c2c75f43d189960f442e183d28bfb0a4c6d9459586be22448c94531869a03441f94527890a120422688fa8a3f0f1403b43ff87fe2f62234c7fd08d1141625194a10f45138e16794150f4a1b9a261c0a32b12055a25dc05d1175126e6d493db1b7911a650f890b08d24f9a243c4d5286511d663d82ec88cf047c16782ed0e261e943d484c325a24cd4a3d86f087fb05e446043e3a8261eda152c17905490ede26d886886cf19046c843638072483215bc18111350166065805884bb0b7c8688355056e1b3412e8314861f061433b831485ff06dc80c42a98166165212fd0d10a61067616f852682fb0c6c24c86c102b31f9c46287e70fa61f8c9c6831b09b231d406b8e6880b712740ac9317061e05f402d416386360ff2077c16301de1c84276819d14360014512419d81de06449bd84bb0e4213b40ce807d14cd0676119819126f6022411f8f5c82c703bc0c8937b011212ec4fc8a01047e4a7a077c19126f6022400784bb0e42058c7c080ef15822ad455993c91d9e0cc45a58ab881df06449bd808901dd058e1678163033a030c309926f0f4a1b9c0b1819d03224dec25d872109da030c167848724662e2ca3c8b9682c706449bd808909761c84276842d0a02125417f82cf023e058c2438f8d04be0384154425f988e097c2098b9682c70b3c0c8807902c63df4105836685ff0644216850108f64dec044800f0976185c1f884cf047e1bec0b18ac0833b06449bd808909761c84276823f02c62adc5cf80051721056699884bd24f503be11f8162801f064417f83e303224dec0ce80ef0e42499c007847308ce11bc353836302b23f7403d8a2486c70a146344159859e1b3c24d831b08260d8c3e087c324de1f3c92581591b5213040819313076d003e1f182cf03224dec0ce80ef279e21e443d87df03224dec390823f08ea29f4549834108260c6c0078a8888eb1d5c167819109c6129c08f8613276a02ec25e83670f7a0cf4142892118bd0f8e0c8937b033a03bc25d8721162e2834209823f07c62cb464a84751ce6003e216800f23c111d622184a724f60a1457443e383220bfe390937b2b050676367819126f612ec39084ed033a001414295830d7605a20cec19109764dec11f8721039e06747c081cf05fe0a14ac1874706660f8c17493d3285a21dcaa686b287c71af4387916b15ba2b7c18d86b285ff0bfcac18a06833b1af48b1819d1ef2038c83d8fd322621b64359419d8d421af445d805d00c208941648b4e8323073c2768475033a001437c80130e42064493e860315d60b3448c86e7158106462768475033a001400984dd0bfa06444408a070c060f8cabc943f13fa53d43a28319014e0b34a368a0510ea0b9e2018b68832317f40ce84ed08ea0014173801303224f4c43b85050d66239c6164505833a064495a8504832306742fe847509da001400982c903220b34359811905721b2c36682b50e4205240a684ff09fa02cc05782a50a3e09543a283e52bce2182359c60315c517f623a84dd033a1a84276800500261a24a918103029213fc17f86d90a0a235c43482e90b8e0eb411f95b902ae09c48b942ff8c0622f44fe419d8c061be417f819d18fa24341198bbc833b0bfc1678747047e1af423a85fd01de1e5498b89111df2091c0ce80bb01860aec3868229138a1aca3caca4f12861d1462f846500f22daa3a2c70d194a0d5c26796388bfb1c8417f8747047e1af423a834f0826560c2fe8795149e31a408f807b28f20c6c4bf92eb18be31940818745085a1f440a6924b236a029c46547959242244477c885b033a02ec94142ff8df2004c17f8b408e4b115c11f81d28def240c0f846b38d961e5228fd0d10dfe073c11f82570f2a08aa282c6a124d24f4a23ac0130e4211d40b486f90a3e2c5c58c942d059a141228fc72108ea05a437c84ed0a3e1acc35dc2cf285a49f42f38c588d670b3c276942d24fa3bb4623451f8e4211d40b486f9093726c46938a7d136a016c1428c5688eb1be439084ab09360594a7a84751a4e26cc58b954b23d61a4c30886bd287e0a1499f8c57047e3be4ab7891088eb059437c872109da11d458c927d256a46a223ac16509561c8423a8a0310ca14161428ade88eb1c84167847511e621f43d786e71435126e0e783e389561c84359811921da08fc0f84367885a185ca7942ff80261af41428ae90e1e08cc55f4163846601e47ae40ef80261c842768b0914ce03bcac18ce881df265c4c9805b00ff0a14624402597160b3c119802505d9004e1538077002605bc521807f132a010c08885050c1d01fe077801302ca12ec0cc8077054e010c5218163131601fa0b1c07702061a2476b849b2496215c9df8129aa464d8462640ef8026059425d86f9033201dc15380431486267403fc111255e058a009c07f02ca12ec37c819902de290c390801301de2a9c69381291aa903be03b81110df20a9c05381030e42058c05d80ef02d20bfc54a41638df201dc153804302de02bc0b140ef814e040c05d80ef137222bc17fc41307c503be05d8043014e040c1e2859d059203bc26c84131b520c6c1f182ff155503be53f8d0b080e0f8a03fc19900fe01dc1538043020605bc39080ef09320d9c3448ed70fd6492c39288570a0a044435d851f0a6d1aeea66889725d622ca28fc0bb0086) (q (ReplayFast.packedGroup 6 0xada0c5cfd9010b43d42728085031606347bb805d09761e540fd44bb9d963b346e191c1036623ea0c6c1bb036224120c5c4e5010a062c0c68f7700ba458487a8bb5236e15340bb87650ff612ec1a783831b5647020c6c8e3031a448a471c4e50316084c0ab418d831607ec8b0808521ea063494548cb8ada240a40ec3fb2b75062e87a818b1eee021427282070402448c036808d031b238c3b4418b89ca0174042818b2382370c3ca418ba1ea1504272818d0eb6081c1009123001244fa042c4e521ea17fc8dd818b1eee017440e88f128a6232c81b91c1237200d42a0856525b61d943fd8599069e0d640428041236d23c6272818b1eee524c0fd481da1ea23c48b08157035e2072478d0f5119647040d98902919743d4a299037006a3b2c76688cb236e1534100806d00763654918834f2396197c0e291c9294623c2482d1611207081c891418b91fe458427290f5040e448c0c58201227d062e0d8802d00121d6c0c548ff81d246ea474c0dd1eed238e3ae88e889cb404427288e31eee03748b048e9983e05dc8e08e93236d238e27291612022238c07091ba91c713948b0901121ea238c8918057035e38e43b4875d02ee46dc1bc808891c7238401d84e522c243d456587ef23820d3c1bc8541037a36ac8db881900724aca272c8e1202243d47658ecd11d23ddc0ef913f10761ddc3b584e52376238c47dd12306e24632471ce0303661efc8e044e591d23ddc47081df227e404441d877d101a36048e0877724f200ec87a91cb09ca1fbc1bf88e289cb17fc7658ecd045e4634872932f09ca4df49de48e980e2404447090f51eee037c8dd81df227e20ec3bb9279183e470474988e386c646da470c1cf00d923461a78e4491970dfc27291ca918b098c8c248c18aa20c3a23ed29b14de11f4758488784e209bc44391c8917b06d440ec2132245120e241881c830f05140c3487f87021ba23b6c1bb0eda434a25ac87f09691e26ae387891c6a3ce23c4c1bf0f1122ee7b68f6707663c0a459c34f17cd228e45191ff23fa18948bd43c187820e9a451d24322fe1884317918091373b040f0883288fb11f4a404899820e046c0a4489199022d12446c21b03dd0e462a883909103298c57e8c3d1976066c664487b942e2ac45c08b7903362d7243cc099221d21d68b091c10c52471a434ca6f0f8e1d02432c94d075e38648ca481d8902112c40e4861a06a325a0a3c0b30096051a25acf6b2bbe3ce2093c4a1024e0b2c42386e68603238425a830090b7167429b4829806615141d9929489cb197c2d34433886613923f5c4e71c591f9e13a806c8fbf3b0437781ed04da05323e9c17f0306055a3e8c3572c1a009a0cec23f03391bae37c86ea8f8723a407787c19f7e3b5403c8a7489e3094427847bd86ae13ba1e3d2bd078e47523dbcff701b63eda3cdc1811ba20f7a299c1850a651e56100806c8ee70b341658ac28eaf105c07a8735100621620dcd10b21b606e47a04745a0422de2389d2a3197914f629f853d0a764792386c20300d91c2e8708b4d22250b0601682c08b8317042da8156843308640ab42ef81260bba37dc51f054d1ad608c86a28b8b052c1e2814888ef080429343d584020f4e10582b886c34a94162431f83d257d2182c31f060a111c13a8360863f0c7c182844714de09bc351431f860a0c7c223826906c31a8c537431f899a11dc223830514de133418f819906c2132c1e983d50f360de4217870b1b46038c6e343d3888e0c140bc8a6e86c30f4c26683611d3e11de0f282ba87a7111c1828a6f099a132c2e386e91d1606640f481dd0f361dcc1e943d183325252182c3d1060a09bc13a84770d6a17140cc8eb31d163ad475e86d30d8200540f18db7076632741198b988d83366c16246b5860a09d413784cd0d9e1ba40f285c3002a3acc6db8091058a27d43cc45c5860a09a426682bb060a09bc0f28eb888ef0c141348361899a077415d4305860a09ac26682bb06c20532218c199142d0c161eb8305029a0d8421882631d7910c626682ba87af07a40a64305829a0d8400a83d1069e111c1eb83051d2a05a40cc8df111e24a8441485491d1e13342e186e91d3e1b4c2d783ad0b9e3a6430f8eab149205221ebc14d06c20054022817f099a120423b83d71d8606642e181970dd23b642a186d30b8a489c4109293005237744f484310711171611c823716fd10c6226848108ee27a415b838d1b26393c21885c487af05341a783d71bea3b4447887b3252605fc24084770d6a0e2476289e901c2376235ac361002a05fc223848108ee06642e181971d961aec01484311bb227a41c643d78a9205341b08015008a05fc26681990b86065c1eb86e9175e114436985af0d8227a46e580290efa4b2c35a85cf075a18bc6fc83831bf91b06226848108ee0e341c48d73086203746e582b71bd617160da967116fd0d861e8836087af053402283d1069e05fc2658447089a06642e181e3032e1b044f486bb27ea17141c183d700c21b66057802687af0054240848307ae16046c243d78c3e192c77b83d71bd1171626684cb0896111c2408477070e0f942e286450a02223477046c18332111c2408477071a0e2421886bb8d7608cc11b8cae8d772ddc11c8ba68d67029401344318c8e166c6c243d78b5e00a43be92cb0b9e238c44c81b724e50f461e8842f0862) (ReplayFast.packedGroup 6 0x4a22fac1d1031e31120e8c19919ea322416685f5033233d46788c890d9e1c140e845f58bf633ca230c2cd024217d21f4c0b30db107660ec88b082cb0b3c447412982520594582824316190bae0cc94c684874fb4166828515b905960cc81290d9e1c140b28cf503a20b341428c4483a329b425493d3285a21dc43e8ce502321fc43d7814d299a0bac33f86d327e20b8c8ec416582ca4fb453a87a310121ebc3738b8e82cb06640cd812904860594367870503a2268c53a87a31012102c39c82c902321ad43a3814d0872029c05791bf0a6a0ba49e241d18592074433f811922a64f1c0a6847f008e434473e84b284871a240e8868914ea1e8c40087f1266a225c38b41d18942135c3b3416599da29ac35087a325520fa41648c43039e4bb2094c1650252066c5818b0d01de1b6c3028b068253066c03b81030252551c67680ef137a339a094c12926c2310a094c077020604a20b2c1d102ca28020c8c1910e0507460cc84a909561b3c0cd81d10e0650245868b070c0a118484841d182ca03bc586419b99be06640cd8a6903a22c0408f8c85000a332c3908cdd0472214c67141d18332066c66d8a69190a262400982a700ee147c66e8103059245343d49335126a4d84620419b8336336423c8242833706646428a6919be066c62081d119c5066e121819b031e2c02278c74709e1090e66f84a119c2287c40087f1266a1e5466c868914d2090c5c247958332337c67084ed0f2a19fca1f81190d6a4fc466584391b2e1c1477747958942287c40087f1299a338a0cdcce314d2066c1428c408edf0304146475f82424baa396c03b007e07ea13ec67b0cea09f2307c0af0c1d1c362f5817903f51a6e2a092dd102e2064949875d1ade000c96d462783322dd455884c7142d183e0ea81f08ba702bc06387f48a2b0664430841718710a362e98b6d0a2a04dc156862703322dbc5b5860f16ce174c5b68b5d28e20a3228ac199055e06643078b6716d62d740b885d316da145434d8aae8a2b0b2405c87ad0a291a6e2e985fb16d9183e2e98b6d0c1e189e2fd8aae8c1f183c5b084ed000a2daa307cb6b0332183c5578b5d0e4204dc11c8a15188e2dba307c1990e4204dc50a8b5d11be05bc153851f0f8e0b245b58a5d16bd15be1a5856e8bef01640b782a701a602cc29b45d38332174c5b38a1516ba17dc09b8239055e2dac3678b6f0e06311c84d816f155d17de0cc85d316ce2d740778b6e8ba706645b584a116de285415787a30ebe270ca668b650cfe046435a961c8b9705e4a45453d83320b3c29e8d171f9514f616782c902a214f43ac82850d3a224229ec2cf05960a1463f42f9a32646741d9894c850f02148e2862123990946ad78425073a12ac41640b5958201e450740b1816202d4307424b9ce2189c73d4245910a243a0dec24b057d062e1c0870482131a6c9ec845e818b066438140858316458417c901101b23f440bc82f92022062c8b080d91fa206f40f1913f0126091406e8f77010a471c7a391c1214209448e5864b033210f41ed901d2246015c5a3876f0e5a042406241bd810a471c0c5916105f2404406c8fd1048a055c04d83c121ea428406e8f7704a2472c32581991d963b3429e8441069e0e0c1bc814509a247048db9037037a1c1c2e586dd050d14f60c5916105f2404406c81791fa10be604291c7043602148e38251048a472c325955d031605e40c94251903a091604291c7031645848dd80e1202203a47bb805d05f2063610d81568317066404291c7031a062c7e88085238e036c06b91bb1eee09140ee8f47227e47048c6808904e20d3c1bc853d236e00cc12887b32526543a122c0850e1a471a0c6c20f2021062e0c58f77010a471c101913f031a448c0f490f50362083c3ba9010831702148e3818b2396063489181e921ea02148e38203227e083c8088089048a1dd40d991c10ae217dc38487030c3a48e4272c4cf0dd1091604291c71aa247040d98774831b021410491c6831719348e54085831646ec042818d1fa209140728fd91eed09160c68fd1031646ec06d9010831b062c8dd808503d245840c680e1202106360428045031a59447bb418d810a07a48b088ff0317062c7bb818d22c2038c7e880850bfe091427281e3044d13960c58f77031a458406e9011042e44fc122912325161da425dd2b1260d0a0e0cc88ac848b062c7bb818d22c2037480890a1010a038c7e88045056e06641fd918d2b76202c0ba418b8506448c0c5805d031a4584122913f0b66064c042803f0bfe50dc6e1834f06f2470443a91b70a7e0bfa141d01d0109062e0c68245227e021401f916103164044049938322461fbc2e9834f06f247048db853f1b56367c40b4245831a458404281e31fa23f6406c9010831b42840cc91cb09fe198c384418b831640440c6808503d23f4406d91bb031a09140c59011010a077489f883b0eee4a1c0f48fd101121efc1a78379238246dc8c680330a7e09464438322848b02140c6818b202207a47bb80d71fa106360c5901122c223a4042818d008a17fc0f18244831b062c808916101b23f420c5c08503163ddc0c6825122c222f40c94251810a062c7bb818d231a02147bb82072246014c4658fd10402082c89f91b30b6602440e687770ed6069414188c4831b06340f49160831b01140e081b52382448c0338dc504a2))) (q (ReplayFast.packedGroup 6 0x66457f43a3833227fa182c199198d0abe0cc8c3a854b066465f427b833232e212cc199195d09460cc8cc28323066465e4101833230da010c23f004210b400795fe81971a4c18a402182fe185c0e7802107460f94a5e84cf02010086007823f039e064c30b842d02fe01143de86690df20ff40cc8021003605fc28e88ad1162095413d400f819610b400786510c7a53cc28381cf0caa07c40a282ad01a25044280847f03220fa412a82a8819710b400786510c7a53cc06580d102fe170c041c8b10299003e007823f1835003e32c800f06d21c840418f8725361be42e391dd03320094216872104a2001c20989cd02d203bc46383b72479040612b82ba801f020c37c86590b86040404c800f04b213f40a480d11161096621680831f0e004c31f825907e2132c32c86f90b86003c08085e51ca6139c2818145054a0abc9ba849300ca04cc07f827304ed0abe00b852d09250a960cc85c30bca115c084827f055e005c73a427383320aba12cc0830cb21be42e1800f02020d2c22b83ef090211ec21684e709a2140c0a2827c801f06640c0883111fa23940078900820310b40418f870c7e0fdc1fa921b069a0d2c2678da5091a123c23d85c30bca176c22b82a5028a0fa45f4825904e60c3c0804083885a0f3401d83050c7e020c1e683050c7e524c46c4305860a0f3621687210bca0f34a0888db01110f362f2842d0e42196431f815d079a00fc04188d911b652f402e83a502360532041c083286e0d341fb43cd8cb20da60e781f0860b07b460d42d9888e0c143a0429183323792128c1990f85092697a86571e5107ce1c58024832314840bf853282cb1f1c012415583320642076c39d28fe0092063c5bd04d603b205fc41f017d01ce0c981f10ab617ca012c07302ca009467d8155018e1c842768025161a001466b4155804a33fa039c073018e0594012815519f5031e0b2802500e633ec00980c719fd074616c80b3029d066e0a680a7015e02cc6cc80bb0a6905d630784c282cb00940b281750336040c3518cd7000a33fa0cdc073004a29d40ba8285189a0b2c11c87c108e905d6012807302ca07444d18b0d054e05bc39480a70a3e02bc0598cd7059214dc20c823901761c8c0784165804a29d40128285189a04841488b8e819b06640ba814a80ff171c036402580fe0944740802514d6092450080cd03a254bc269935106d103365008073079a1c6c03f86c904a213b453387e5067e066a012c12900fe03341288149020601cc0f9816519ee00940f9c07f019a01cc583823903e503360398c5101990096039823904a205240818c4700490926128824382920b8c20d407f84860664128807f079a1c0cad681490206092467b952319cd090e0cc807f049201cc12883cd0e0656b435e82850252090c7338c48848709440a48103049201cc0159523160501fe128807303a2090c5388e8119d2047403f43cd879a01ca124c07304920f360778243079909261248073048633f2124c07314e633f4b398c47161609440a5899d04911286094843288c301e4233444181de1c6a128c12900e610cc12880ef19ee1c6c58385e708730a1409b4251833204a4219874709da01cc30f84391402299c19f8179033609443a78702887301cc0948239050a10e4584890d189110e60398c47124e2b72219c19902e907ce03993970dde2b7412384608163052c0f6908880e704a40cc81f3191e2bbc64880b103a201cc2c68301101d07ce0cc8aef01620744039858d0d9e1c1c0f9844102ea42f2039c19915de02c40e88433087201cc0a481030332323c05881d1191a2b1c7408c868873066464880b115de07445ef83012d1110ce0cc8aef016207444c786d8816306642198c8301622bbc52a828f191910ce0cc84390e4210cc2508703224912860cc8721087210cc21284a124b611ec3a644a18332324421c8c8f0d7a02c457780bb1df230bc10d860288731d3c219c199192206640588aef03361c84645815b05a25a22058c1990026322c4ac82a70a3e0b2403b804302de32340888c910162320c21981070a6d10ce05d859d2452066a058c19912b202c2124c2e30a3d090e0cc81d1025205d406387090fd6090c3ac900714e61c6c760814b084248dc85e42438332031c3848e1b03a2218c12190bd16163a84220412985c6434417187510dfe133c12a87470ba610ca063c0c7019b17ec0aa40c78bea031c094815505c608fc0e78248818f066438281551a021b6c62593d12bae29cc05d86a103a226744cf899b0942187c0cd8867081617fc30386091de208fc06680c7100220243f887392aa2533452585830fe619ac3328ceb0872046c5d646db83a2340416692c10dce2e322fac15102ab06640aa83cd03a21b6c0ba82431616052c0bc85f48db706640aa83cd03a202e43ac94d7059e1b6c382934d18951b6e05c86d983e617d60a5814900864cfc700826d0f2505561e681d1161a02e40a4810302aa07cc4b2415590b2200499a815514e90f360e88cff0bea2c2434b819b079a1ff423686f3282a02ec2ff878718910f364ca921d10b233a41e68cd28beb33fc0e885f5059a312453893d12bae02ec0cd840b2796202439c8a4b171517d667f81d10bf633f469182ed04662e2a0e8c19903a22c146788005199e05d439441d1833205446788c8903a231142fa8cf32bae) (q (ReplayFast.packedGroup 6 0x119c5188a4a84b34a0428b882a84a3094406384ed1179094636c871b0b4a047c1288259004a4d3c1524259803e031c12ac0c509e508f611e8259018e13b400f82e7117908f638d823d04aa354c5d386bb08c10956063801f04aa0b9e08c943f018a387212ac2e7003e031c12a871b2af247aca1f9583018a0c6433f80a728221b1c8d483fb1a7a49b46908d670e7a0e5426e928485cf007c06384ab09da03146b49411000a1adc08c898284ab12ac38d84ed059e03146b480050d6e13ccad780252802350211ecb2b003e2cf40638b3f16761c6c35080c5282212ac08c957923d6552ca1f89830632514433f80a7162a1b1c91184dd16420b9c42b40c78cb6031c38d84a3143e1ff4968834b047a2cfc76e8438847b0d2c11e80c70cb61d641758d4e847b031c32d871b0946287c3ff924b04aa031c32d871b094608f43ac853d1ad255ac21c423d818e08f432d434b8cb6169412882a5050a185212ac5a5054a222c76b423d967e233c59d40c7803e14b432d87071ace2cf46b594d7017214f49a68136803f007c11e80c70e36047c1528f910db108f600f80c70e864dac15282510d421c6c08f86c9272e1bbc05b8137048e0b2414441758696278a00fc0c70e3605d414281370596073c00f8d69000a246435b82ed02f217c41188192803f0b2c08f84a30bc2050c00f4175818e0a143eb8136823b146c5db40c78d06031c2ff8b3f16761a842d2871b02420b3437a887726ce1bba063c285167e169438d83e3165604dc08e865b059a048459d86a1119a246437781cf05da091c0638255046217b40ba823d0f2e4dac0a283e9067221546df875f1d22009246fd0970eed1e860e782ba837306e43d081bf252d236e26780a3057110d621a8024885f10bc01248d991b23c1406d8f1091b3037c0728fa48d2b404c7ea80d71ef50e2e00b814c86bf18c4311915a81130224020835f27e6213434a923486bf27dc9f9948886bb3c8461280e51f5d0d6e1c5802506b60d7c1ae8f5886bf0d641af8f5686b70e2c012916d1eb60d6c8b4481f94de447447b47d1879621323dcc419081a342453b8863161e311c3f9469b87162362214c429004917760eb814088ab129c3dc84548b833c5427f8f128a5f003c6a2452b8a3e1c42291c78f156a02e45cb451ba7323d2c5254261a1a2098216bd07f217242d4836869b209106ee717875a828307c4291852f02ae06ec28d83510b6e16e42e085ab0292274c13680fd07d20a448a98dbf09a237dc00a920b0eee49e46bb81411c0906ee46d815703e21774295852f0a46029c2e384570376139c274852d058637220ddc1f10166183c291852f0a56055c22b85b90b6e274c46d85dd0b8216ac2688e610902113400a8df707d21f449058dbf0eee49e416b843d09fe38f41b18d930283207c1b181bb02810b5e4e993e3004a49ac00382d700fa207a46dc17903e121a62ba857107ed1db685b90b90c4a41fa385c76d0e151c5638a8f7286bb459c1ae916c878341e479281c1213d027604e83c0871b0e3401247b18d8e009217fc53b05fd1b167928f1f1e563cc479685af0c5e173a177c03905dd15a6299909a8987084c4ad447f895e022221dc569036655ca1d5c56b08650e9e23f813127250c5e32291aa84cb071c4344257a6060d8a0c3c15709861b7c268417589ce05d497986ef0292052c1368265246905d60838149029605d40c386ef04da48d4ac483a724361b2408581cf016e1bbc30d820d0756095c18b43a7820e05240a58043074e1ec491a81e703da380407e822904ae37443624187829605240ba8c510d92042c27384d1030e1204225843b0f620fe491a861b062d05d662880430d92042c5b180fd04da48d40f685c306ae10ec0ba81868f631ec40a442658d9217740f391d51c02099470948d986ba00923f3c1cf0fcd1d1e9969235055a147a285c747020e142a465c1790be207ea12fc25f069602dc26789e2897307ec25c81f08d7f07ac1ec41058d7e1a1408248c7a70a4f2a1a2c3450049209e257802488e34c440124409881211c43fe93ca8b9f150c36988270b9d219610d820f03e116562ca919a85f317ac2f880c48333219417c400f839e003a010c04703f5003e010800f047e055a0c5c199031522060cc8880918b06646fd487b833221ea35dc1990d751d160cc87448e27066438948bd83323262456c19911cd0f8e0cc83e2911f0664654488783324992442c1991e6d21d60cc8f3482c306640b042db83320b6a433c1991a65218e0cc89cc90c3066461f4853833237ba147c199051d20b60cc8962903b06645bc480f833225da405c19912d51fee0cc8c9e8feb06645b947f38332324a3f7c19915e11fae0cc8c9a8fcb066461847c78332325a3e1c19912bd1f060cc8ca68f7b066465047b3833232aa3d6c19914b11e560cc8b748f0f06645794767833230ca3a7c19919451d360cc8cb48e83066461a4723833232b238bc19919611c260cc89668e0f06646604705833232ea381c19919651b9e0cc8cc48db7066464e46d983322dea335c199156119660cc8b768c1306645be460783322dfa2fac1991701179e0cc8a568b3b0664531458d83322992299c1990e0914b60cc87068a3f0664384451d83322602269c199199110b60cc8afa8837066457b43fd83322b6a1f7c19915e90f960cc8afc879b) (ReplayFast.packedGroup 6 0xd7410d908507f63ebc83c81e5210616b4844865d06fa0dd483e87b50d9e1b4c29682712bd5076e45581af835e06c40da9042835f03e4a659054813700549978617002a087c2d4809b208641fc0d7837d054a41f401c854d06c61d8c9508321117e0ebc0f38fae835f005482185a90c3e19443229083210a16b40d783a92b9622fa0d7c01517d600e46e0907c8137005410f861703b616a40d79049049a007c328864503f61cb4826904f0b5a140c04d95cb208e15141d68d8f10421fe475d83db0466145204dc09b01c23fa402e9407068e4e3c21380d4849b18ac318904f1db6413210fc61701f2374a0edc61701f2374c07c801503b616a482f41db802a03e482a81db0ca23b6c00f862b20c9076e00a861701f241648208e0b1c1241540c181fb0e5a418c04d8631003e191483285ad04e604c4a999321118641720e0c05f280d03e600a81c1002a03e410f895b03c6076c30080f904d205220edc01501f215dc83c81db043e3fac4ad88c90b86078c841906b012636bc3bc8643058a41e400a86d32112421c32e81c4843f00542bb8213043a4bb491541db802a07061428db881f303e483b81cf002a15dc0ab854f03b617f4149922b0381076e00a81570a9e15dc15a8295043a36cc0e0c8c90ca6168207cc0150aee073c0ab854f030203e40e088c902820c546dc82530c01070600a81cf02ae153c2bb8181043a48ac15a814105260a840ed831481f300540e781570ca608dc00f4015802a03e40dbc1cf02ad03e632d8015036e418443680f90bd906de0db81af209503e60f3814a802b098c07c801503ca185415a401581f2098c00a8405043e4bea00ac0f904c6196c18481c10296078c15a821f0446184c00a8370838303e432d8309078207041c781928383078c13886c5038242fc86182bf20dd03e6184865b04c603e413886870cea09bc292824d036e418c31782bf0c2e414a15fc5af0b9d093685f908b0296078c837850f102103e613886870cea170c137852503ca03e40db8fb520de422c048866081f3415c33780f9049a4b543cc8233057d098e13183088d0f419c0db90c28ceb416c0db909e8cb70c24840867520aa06cc8218263061219d484090550366410c13890870c2e41d483c906b0cb6170c7d7826f012219848144675861219d41394683a55e4c1233ac30905260a5437f4309861241da30ac21d0c29196e84188110da60d8230bc1e302950c265a49095061200fc0db8dcd20b118562e1901d12b5184e30082b5043e0874309901d0bdb52940f8437186e2170c1f3c3e70bd9184e4ad83c110da09c42e184050d8a070486090c3217e16cc2e74601856a0b7c10e8db9115a3c8c06e8fec8bdb199c00f45e990fa1ebc9ce45e3894608cc9e588c71002202416493350e724e649858a4a8bc300f47f144cb8b460d14b28808107e6132c02f45d39dd63f322d3c5eb109d11c621a84708b4b0dec04480248287128c276811f0a7a211c2f182ed028606222cdc42f08e1166611e91528b2b0e7421c44db89b6513a2c8c04106650d4e34484430d4a2f5c7a488d710aa01c41a983190f020cec1bc45678fe24cd42c8451b8c2e007a24bc3450fb10a2e2f5801e81830a0435280c1275a19fc343888f048e17a414541178d4a048449c84a309be110c90e8805022e1ff4400807926d61fb43f893bf275a1a2c2b38599102e4b2496a8fef1bfe0a2a08bc497022d13ce0bc833489a708fc00f44c38f521eac99a8735095f225409a446184661182256c34507ed007e094801e88eb048403c82331459119e01293cd06f110fe34782e321a10e861d085d288730d141f9442b89ba18021ffc59503e5056624c815885ff18bc17f43e3837e3aba1c8c89109a50e3e0fe84c282ab0554299438989aa0ffa1c3c0470fa10e1633a839087071adc3fd437f855a1baa1a7c34f087d0cc61a78330866f0d3c19b4333869e0cca1bec34f0b4d00961c7802486f70e1c012437987120092195c32b00490dde215802486eb0ddc012437386f20092193c32700490dbe1bd802486db0dbc012436b86da00921a5c36b00490d262cd802486530ca4012432d865a00921a3c37300490b9e1c28024854b0dfc01242598706009212ac375004909461be8024847b12b401241d38692009209bc3470049008e3548022823b1f4c0e940c78f46128cacc401f803e1c6c11e849d04a204dc08e8b3d018e009403d82a50871031e00f80c704aa096208ec259018e007c12a811c853b09b43d0413d89fe052a08ec02504b208f422780c7023a10941ce81790539047638d823d04a204dc09e8ec7093a047c9368d3d080e047209ec01f0e3604f403c8bb8827b007c38d823d093a094409b82cf023e04f469f80c307c504f612c80c7003e08f412881370e361274173811f276217fc379874302790b9e167871b023e127401282e71a7e119c05d941b0bfe1bcc3a1834a88cf1c6c08f849d07c7184c3a9933506974e645dc42e7859e030c203881b05b904de12c82510e362cfc3518285020604dc5dd82cb00f208cc23a42598e360964128823d003e2af45dd8bb91d8e2eda152cedd0242500a12cc2510e3601e41198259162a119c692425984a208cc00f8259167a2cfc35e870f0871096612880c70e3608f424e811f27321d2439a823300f2007c0628259004a12bc363850107f6))))) (q (q (q (ReplayFast.packedGroup 6 0x106444f82c71ece1b3c08795d486e33d541afcf6d0c62076400f42459ed20914159ca911e06083c92842458c92007c20c8f7105663db47b186d31e72080c1228f4e8567192400f82031e9e07b40f58f031e7200c43c5876308321cac82241d98c8a3dca08ac65d1ee5037621a801e8193403406e8f72814b3c3c7a7883b1edd020e08a8083030604b40ec40a382f217ca041c083022a04b486883c5019222c2041c35f0566028c08a812d06e2434446d80a501050dc60af814a8567028c7a183c481470454242835f014613ac26882b305290d7e08a812d21a20e84458435d881a1084542434f8dbe14b208ac11502d643443ea4347803e21c421089aa866346b48d38621235d0c8641384ab066d0c268ac835f1c2e455217fc64b07da0d3a17bce991d3e188c75142e78df211c216bc1df03d216f2158c827068a119a150c00f003d0a5617186fe84e31404944882684c7140c001841f104d094e00980ef164e0014297424d91b21a5210fc1370049076e2b5910e836b19042ad83c9103e5752067c8a30cca007a04dc21f007e02cc0bc80150006076c04d8b9508162e44067801b036a0d5c46441b5807e2e542058b910842093400f409b800600540bc803f03b6087c04d80cf85060fa204dc03f002a000c20b8403173a21c40bc81db013602cc0b280cf036a093602e8496819f006c322878f019e13ba10fc09b20ed076e47a841711d506d60e9801b2102384400188c903e63c8415b8065113a415423e908307c6410a0b2c165013642220d7c413083a1f1a0b2c4d30462141c001842108321ca44d587c7043e0bdc2ff8165015e02cc10785371626521c68f4165841e1eda001d0bd039e076c83681af002a06d4001875b25260594a338209294a42e40a7883b28a63fca0b2c16506fa00fc28f421f83da052a001c1db2092000c1b190aa836b06bc00a816503b6412400190ab00723ca40da81b120be15dc15881c5216e42ec10f878a84831cdc07841af82ca073c0d782c91066219c29641af835e41fc8528241041a42e2120c1db2092000c85581cf02ee1d6c8368009040a417a0d7c1af02ca03140ed9049000642ac2a68039213a1b3cadb41af82ca08e400f416583b6412400190ab0a9a073c836861f047e005483f8157048205dc3ad87f902ca42d485e863f217216cc2b285d702aa182a0b2c1db039e08fc0b28156821f055c1e781f08007000c0bc810f0ef61cac00183a903b641240e7906d208a3eca087c003039e41b408783cf10263eca087c1af216d000e00181db2092572c794802d021e42dc2a385d9043f1d6c94981af839e204483641658caa06ba087c0032b963ca40e781db209241b40d781ed1f66035c7f9820720be305c10790b8800706bc0ed9049216a15040e7906d213a08fc001806d1f6615640488031021e17643ad87612526190c0e682c50b561b3c2f9410f83b6073c85a823f003e043c2de81650a5a42f2001d0b5047e007c08781cf03b642f400185bd02ca14b2001c23f03da42dc85a821f008e21340e390bd039e076c824906d213a5984162879d0f3249e4949800325e1087e0e781db209241b484e855d21761b4c162879d0f3249e4949878b0007000c6d7410f83b641242a0909d0b26163c087804703da42dc0bc83350666157422790bb0da61a44980410f839e076c824906d00da3ecc2ac95db0ec21cfc08783a9214d043e0ed904900620cd4198804b0082113c8158f2900f6043a0edc1af03d2052a0dad0b51e521a6c85541af813641fa0cac5470da636843c540e18d9214ca04dc015029605e407080a7032a06bc11c801f01362e540778b9a813700540a580a701c205e40ca81af0472007c04d8413213a0ba40e782ab217a42940ab82e30ca218fc16b800502aa2b0a0d7c81d0fea071c5738658832b005407081950b464d5c218419589da038420e90bd013608e400f82ab0a65038604d81b7002a052c0bc809b007e029c2e381e701c2007c11c881d0fea1d1424384d5209241b43ff87cf0e760bd41cb83991d6d038600a814b03ce05e404d824101c23a046fb40e181c2412485e90ab0ca218fc0bb854d216a43fc85c40e1807e03843a28195172a100c5ce80fb0f1d0656205841717322e4407d8ab517360b3c236846881f318c4209841d080e007c0bc8b95001e2e42074c7210fe9026e0a58dd7212603a40708f2329263fb201fc8270a0500ee2d782fe802b00540d78dd7002a03e483b81b520b1005604d803b02ae0654071801f002a00fc18b919f0eda33448428631218d00fe04d803b02ae0654071801f002a46ac8cf82f68077038c00f8237007e065401d80150a9e038c7088e0f0f7e41fc0ed82e7245a16820edc0e3083e007a01fc1950b46026c00a81f1007e0964b288872832b038c00f82371e41038e04d80f90c3e038c0ca8f1f03b63c9410f85c31e463cb413882bf1e61065604d80f9002a065432886450326524c114419581c603e46e98015049a170c31e85eb2b96026c8398fb7217a433485983af0329093630f809b214641cc865909b04e20afc86740e38136005432386530cba064c8198f32813703e400a809b03b6078c4ad80e31e420794796821f04363cbc312801f0cba3cca10fceff1e42039c79440e3813603e40ed81e3043e41540718fac843f06d483b809b002a03e40ed81e312b6) (q (ReplayFast.packedGroup 6 0x3d3c78180310bb21d6c949800d2a1e3c3a006c00103c23d3c79c80091ee2152c0f68f03006217643ad92930122000410781cd0b663dba004c00d00123d3c00081df029900360048f4f0002077c78181dd1e7200c400687630e5600ec42883a9006500ee00687630e5600247a7800103ba3ce40ef8f030062011445d8033815a023c1008f0e801b00247a7800103ba3ce40ef8f03006201147b685470bb100260228f6d0012070c2d780331e7201b42a3803b0aba00343bb877d24f24b2c4038f1708b621441c383a91ed217446c7862d1ede3dac81f81d8801b00340228f6d012e1d840148094812f01147b680331e72201c1368f16812b190c0e18045006601b40538f6d1ec600041188d871b1636bc04a8097058a1b4436a8b1d098900360198f39001a3d7a01dc0331e723d9c07380451eda3d9c01d83ad1ed200cc00080d9001200047b985510cee498c43084ab021100ee0198f6700763ce4073cf5f06c61d6c949800c807700cc79c8f67007201147b685470b5e00245f583630c3e1d8c9508325089e498c01d40d98076198c7b9403b9ed63ce4000801f0c423dbc104820f1e8a1e248058f0e8067011400081e900763d9c45d8032807700ec0228f6d000207a4781855f0b5e01344288f17251e0e8201dc26b075200cc7b3804d008a3db400081e91e06157c2d7803a806701147b6800103d23c0c04880331225011600081eb000201140f08f4e814b237c0e6404580023ce40f68f03012201147b58655014a177c2da85b70b723dbc6b781cb003e02446c68d6f0ef61cac82284191ed226fc5e382c6814b000432a8f3903da3c0c04881c30aae00240ec85f31ede0ea484740459e7200040f68f030062155c00485410bb2000479c81ed1e0602440e1875b0ec64a4c395904507523dcc37b85f30b560732004c35f0d9e00047b6800903d207742af8f031e9e02442d788291ece0134135803b84ea3d7c9478f1680133db40048f6b1e7200ec7a7806d0b7a3dcc02286210c5a3dbc7b4809d1b1a362472f404580123dac29d86cf0002007c9138663104a065493c8851100e3c5a01dcf6d1ee63ce400081df1e0600c401d861f0cc619347b48f6f076216b45f5403b80123dac000801f0c42080c7b74009801200047b9865f0a3d00267b9837118a2007c0008d8d1b123da420f88270a021b8c36e8f6d0c463dbc159820303b216fc26840019eaa00ec09f8f6f00023da40048f6d0c4a045400f400980023da47b98371007600047b486530a3e3dca000c03b027e3dbc7aa862b003e0914441800902ae000410994da800300240ab8883042601140048f391eaa3db401d813f1ede18ac00f80e71e063d14000817908061d140078794808b00240ab8f551ec6220c17482171ec9002601d813f1ede3db42d68f550c56007c1fd866901ce3c0c44181e31e9e01147a2856d014a00243b888210efe203411d860b0c1a100c28686cf02a9029601d8f551ec604fc7b7823309124c1a022c555008a02642bb8067043a098201dcf55014a3da407388831e0600ec25a857b0b8608841f3403b814a3d547b480e71e06220c7b580d91eda0f9c07c818d03c63d3c01d82211e8906567b48f6b1ece0d640f940d99eaa3dac0528f690c66007c79180e71e06036479c85eb0bb6179405981451e2e09fc13b830f0ac622841ac83351ecd03667aa80a51ed2039c2e18f02814b3dac7aa8195014a0e3c00f81e50c523d3c2e18f6f1ee63c0c35c81b501b2024427f8f671e1e14fc1f682ff087a0ea47fa40a59ed602941a78f5504663db4317801f1ec63dcc3258f6f07321c6441a43998d9e0e621d0c26b1ebd0e662998f72870b1c8400f434f86e23dca052cf551ed63db4317801f032a02941c2864b1ee502967aa8f6d0c5e007c29d8f6302fe3dcc3258f6f0b5a0d3c0e7819301660e64411823b0da61dfc7b8929304ea09ac15e80a4869f3db47aa8f6305d23d941a78f030326036410b8f0e869f18bc00f8f730c963dbc29d81e302f23d3c25d8819105e36ac4ec9224832b3dac7aa8f631e7212d41a78f6d02ae07ec3178179003e3dcc3258f6f0b5a0e140ca82e91e463d940a28f17100e08446da875b1e8a57ec3fc83db1d75065600f8f730c963dbc2d6856502f20fec7b187f5103a13542188e15120e00d42398195129e165a1ccc4331e450e167aa8f6b1eda18bc00f8b931e450d3e7aa8d8d1b120e141c7801f0c523dbc7b9809d1e46134427f834e870b3d541c2801f071f195c7b943859e060364787862910ca3dba163c3631ecd09163288f7283b33ce47a78571058e23047b8824503b23c3ca87877724f20d8c3c58f6700623a4c78142c7827e083415a41d9841e04fe791813f03b20b1c04e8d8d1b1213440a2846b070a09fa163cf5503b2191c00f813f0b863db47b9855502fe0b1c2b88237047235443fa85cd10fe181a1b8c4ff1e450b1e0bc813e83b304fc7aa8f6903b2007c3188f6d0b863ce416383a9079e08dc20f889f1ecd0b1e7aa8f6903b2007c3188f6d0a9e0b1c7b9413f9eaa3c0c09f819304360dc209fcf551e0604fc1b8c0d91e1d0d7e3718f72827f18f41af85b507da04fa163d5d50dc60b1a1afcf551e06039c7b442459ed20914163cf5501ce3c0c16385c306bd0b1e7aa80e71e063dc47b18f390a960dc42a7863d03ce007c11b8239083e) (ReplayFast.packedGroup 6 0x6d4893802d23b240547be806321f103ae004813f014607b406cd24d0299028e0ab8df703e10276aae864f00cf19040ab405980a2002409f812d07f60c6402c8231047e027405d81550146019c2ac806d014e03c439887350f9e200c0b98b9515762e9409c84d92841019e0518009027e019a051c009027e016411f843d013a03440aa820b21a210cc44c409d801204fc02c823f087a02541a583f9099e369404a8009027e016411f837504aa0274033915310a205340a481ed003e10cc9e8851f04e60cc204ec09d012a0d2c004813f00b208fc21e83f90726007c096837506e60fec18c85390ab21574194806d09ca029c051852d050e481c36988d3221a408c89a82c12405028e5d98b9901d605ca04ec0950696002409f8059047e10f41fc801f00a20dd4102809d0ab21574272852d23ae476c31091d8813b0254004813f00b208fc21e820500ce0cac0eb82ea80cf54f41c3814c80b301648e18229001207c40ab8df7012a09548a980090c1e055c2ac85c703e21774028813f025a02541b983fb063228ccacf806709d613a406c40679bee025412a8f8b10a237dc22380470ab202541a582550012028c1bb91d504fa115c2be83aa80b300240f881571bee111c2ac8051027e04b404a83750696095402c8067030a23d414895dd1f16454c14b88fd0cfe1dbc47c4067812a0dd40048255027e01440ab855903e237dc02c806701a210f432b8009027e025412a815703e215646fb837500a2016410e806701a210f430f816120d2431482881a32111019e0b0889880b307c404c81570bba089c5ff806702364c74519916523ae476c6da90f880a30b24004813f01fe01440ab81f10ab219041b38df70386027421e8e5b02ea13a41c089be80a303fc02c82c9001202541ba8373047e083c10481b5005b437c7a991492002444401680510875075e11f81550b3d016602c80ff8592434436b86ff001204fc04a825510660ae426686cb03ae055c0f8822b044e426402382b701fe00ba0ebc2c90572133c266883321a21b5c37f8009027e04b404a834b047e10f484c83f900da034c06883e904b606fe14681478ee6231202cc2c921a2002409f809510660ae436581c302ae08fc107843d04be016419685350592002409f88330386055c11f852d012a0dcc219820f0572133c36686d70dfe00240a4814b020e051c07e80a7037e41a479990511fee018c3a541c38ab22b5a0dfc2090f3615640ab41b5906614b20aac20101a604fc21e412d812a0dd41b98009025a20c40dc86630a3d04b60968095069608140fe8209040e08fc0aa412d812a0dd41b98009025a002404a825506e60d2c1ba8d7b096a065614d827282ab055421e83f9031b133c05b4155801204fe0bc83c900d904b65d58e9b1c4e06fc6c1411da18a35347994115888e54f40a640f98686053206cc78f0a46135427a87ff0f9e0e241da8b9f09622e8a04ac009012a036407c8115019e17940db4115801207ec0a68559116503e611f809481cf020c21940d9812a002411f82fc812b025400481c902f20f2447040ad9b8e368c06b8de8812b02b42ac80cf0792025419a40ad815a1574468814d019f011c27940c9808e05e419940ad801202b40bc88e0815b47ac1998097808e0256025814c80d3087c187404d98ba1c4400f404586ee007a004c00914de15840268335047a0b6408c8045012a4094aec842902920fec08c91530d26229c14884ff287e03240bf85c303d2033c0568069012d032603b814d03d202bc06a8097819256e204ac045001229bc2b0804d066a08f48a9826b114e046440f817f04ca025404b8025091e074c154814c812f14048a9869302fe59440628611047e199c2e183be812b01142b0804d001229bc19a823d0a02454c34988a70232207c16c836b012e02540f4943e812f194491040958a020c5c03b829102fe0254249838b27260c2400f800f06920c5408e81d710f208a204ac26b052205fc24885731fb61c940bf81e306a101160048a6f0ac2013419a823d22a61a4c40f829105b205fc04a8045287e170c0f483e9015e04b40e9856b012e02b429980cf0cd23f6a056d24f0af20c5204bc00914de15840268335047a025416c817f22a60114a1f83e903a602bc2b5812d03d2170c08c869304d6207c74995d9012e05ac037853305461b94067409782fe0af204ac00905d629ba022c27504d64ab201dd5f30d45002600486a304d21e82004c045001205e42d3400980121b2401d80c50b3500ee0bc803a808b00241e5842f00771a8c0a58269052a10ca004c04d0ac21ad419b40019ec600040048f71001a07ac0ee81e91eda3d3c78186d3058a4a949d14033800200340f48f0303d63db40ee8f4f0b5e00247b88f630da602444148f670a8600cc2ea83a914de09a4b0b4033800200340f58f6d03ba3d3c0f48f0301221122014c001001a07ac7b681dd1e9e00247b88f630c3e0afa006c001047e3d8c0048f711e72152c000801f001a3db436980291ede16b431086231ed63da40198f4f03be3c0c01885d90eca4b2c2ea83a911762f1c714837500960bcc0e44033803e00347b680291ede188c7b486211ed600247b88f630da63ce40e1806d1d26095c7b34029801a3db40048f711ec61b4c0008203041e3d3c7878361005100360048f711e72152c00081e103da))) (q (ReplayFast.packedGroup 6 0xbb43d287a9266a008c5028a8d282a291a011c079026a040c3518c4f161e243468640218f0e1e543f987ad0f661d9c1938c5b093a1ef200cc00f040e005c11f801f0032107c2568421081a07f404b8009004215dc2bf8dcd00450086007820503fa0ad41038017047e007c00c841f095a10842068181012e00246e680210046154c04a4023804a209c28f88ad06262e72010c41f030200240e9800b04ba096c2ac8027015e01b200cc019294a00640bc800f002e00640038021040a060404b8023109a08f408a80948047003c00c81fd03da08fc2a9855d246a031406c4021801e07f41028207047e007c118801700fa01ec0bc80b71066133c1fa8ed514362874a208a268033002400781fd00da08141038097047e053400c869d00410066004806d0ab206041e185df0dae0ad407e86b300321e6a010c559109a111c36b9098801f005c004800f0042008c02080cb1061008e010800f001217740118029035200b413984b4805b008400780230012177401481ab010100a62948017005a00243c288310a26383424180290b02070409b40298d5609ca011c021001e0024014851304e60024010800f005220c400b802d0bba011c225806903e20144116805d004501460048021001e144c4188785002e0f9c016809d109a0cd4028406980120084007851310621e1400b83e7005a0f3c6fb81e7066a089c028c23d06da0a5a023c31502ba524c8e14029802e00841f3802d001217740c0831500521234354922b1b66227444440298012005c007802100520a4400f802d0bba060418a844b07ce011c190806b0e22031417c83810dc6022433e82930969011e295801e8053005c01083e70bd600b44268335047a00242ee818100a20c52010c00f002e00b400485dd0042011c04d95cb109a0cd422380690052060418a80f9021e122c49e83a71bda07546ed8156821f111c14881a081f3117433c867304e609e2014c5a106d60dbc00485dd1b3a0c1c6ea87d302ae0c540c581d50052124c29986730dd100a609882730e1600a2034c047002e00b404d83352b9601a204dc00901361c341be409b8012005c016809b0e1a168204dc2a500d30024010800f0aee0d2428f8306808f008400780170012011c02080cb03f60c1c328851e8043002400b800f0136139c01680f90aee15d42b98021021e1c842b781d5003e0df42cd82f903f608dc17b80690259008607c800f002e00b4004811b02560d243288021066904ae004800f01f2046c0629413025504b60e78228825700240e780a28237572c54d40f98012005c007802d0b424c8439080f928222134065830681f3005c016923b06de002404d85a10e42177418a865103f64e9c281869301d70514179409b8a52060c3e980a31baa5042034c0470642076a026c089097100be2558432801f00bc39382e3001e005c016804d01f2011c0bc884c809b002400b802d0082573c19b884d07ce094446585eb009a0314280404d8a5a0132007c02f002e00b400485dd0c1e01a404d8179019e572c044823d07ce2fd40f382291b7e035400782ea813700241b4406981f205e400b802d019e03aca45823d0012177408d809b086650440e781570dc617cc328806904ed03e600b800903f603e40f8411b85be09ca07cc1e7042e2222017c0170012032c01780f9001208442f640f98012005c065802f0422028c016810f066a08f40f885dd0c1e03aca4580f9022b15dc10f40f9888e060418a80f9061e19cc0d3822300d503e60c0811b07d206b4095829f1095032e023804103e2084c444402f805e032c00481f10426005c6e6824c8197005c01680cf019603ae0a2809a819705e400b802d29162134067823d030200242ee80cb0aee373410f409d85f20132017c09d05920604004860f0106074435184eb002e00b42ee81cf106602dc0ab80a3045603fc2f984cd0d96057c22c802e813b02740d481be813b060400b802d059202561aa80b6805b15642a983e6802f00b400b84ff013a025421a842f0292214491a80c480df083410c4017812a00b41ba834b06e60954004806f002e06e427381950625005e04e8009036e027400488e1013a0254016843506ea005c0ef80d9803e22b419840178462025412a802d2812027421483fb001217fc106820300da029c00b88b71c5623ba00bc0950696095401684e71f1210bc214806f001202740369209086a485426481452812005c14692550a32522c15a8267028e4642037c095005a1134242809d086a007c1ba834b06e6002406c81fb0fa6228c0ab83e90436085403740d9899a111c04a837301d6036402380af070e077c29083d30a4d03ae2668d7c81b3027404a837300120534036804b0306075423b409d81d600b404e8095085e0362075c02d013a03ac04e8095005a10bc08a843509ce03e484c40eb89fe2ea204ec095005a10bc08a8429086a139c12a80091bee079c0f680af01d60274ad641158ab2111c6fb811481ff522c0a640eb9bee05141e3931d0dc2398204ec447030e3982033cffb1e82035c7dd40598e963ccc06b8ff6805b073c01640518d26454a016c059001204fc033809504aa00b41948051041a055c7c581c280cf08fc0334051888e10f486884e907d6186430d8315056a19ec268402d801204fc02c809d00a202541ba8373014608fc104820d01d6) (q (ReplayFast.packedGroup 6 0x5e400f806d005a051c1ec410f85160be4035810f0b35007e0bc95f5003d000603c8000827f00c4732402589ce52a200fc13f004a00c40bc801e827f134c012c1550ae204fc20f8031004a13a41ce85950c320d14a95820f21a21c741ef402582aa15c4018802500cd055609f841f0e5200c40bc8069001a1bf43a8843300ca166a09fc069006201948d140cb81960032034c5f1006204fc16b88a900d201b40a3c203001904fe2f8803102f200b209dc82706f500c60bc803082730c4c0dc838d040a002c14982b4826f074c1c640478c3e4b9200fc047003d014630f8050809b187c02641338c3e0722098c61f086d04b630f91088257094c00f411b8c3e10f2074c0e9003d045630f8346821f187c1be40e381c6007a086c2e7003d03e6297801e80e7187c03940f38492007a077c37f003d03b630f86ba81d703bc00f40138026007a073c793003d0396156801e81bf314400f40db833a007a06cc61f1cc1035e155801e81a3187c43340cd8c3e0712065c61f2589031630f8bdc8143187c95f409d88ae007a04dc61f28d1025e30f9220812b187c09d40938c3e5992048c61f2c91023e30f903c8113187cb2a407f8df2007a033c61f0c39019630f80c48077187c28f403180d610bc2d1806b0e42007c1538425085e0fec01d80650062019c03f807b13f20224218407f87523d0478481f9039e3d4a033c0bb003e01f42c982371e7a1ce44218f5d0c76080403f40318296019401d806b0e42007c1538425085e005c1fd83a900ce024403e8f091f0617040188363011e5182048c1670d460a14081828d0c4e1dcc34089f90113287419f8a2880cb04f4035403b8d4600ec00b81eb28760774af9403b80d610bc390837d0076064c0a5806b09fe1c8400f888d114500ee08881e500ca0224266803a80cb01ac0a584ff054e0194301813280cb01940f7408980d6139c0a585ef04de13fc27d842f0e42005c38a95332b8501ae351872908660b8c041406980121afa02bc82706f100b601683d880a315cc2d0404791da17ac016c00903f500960bc85df073d003e8688355057100360078097001a080400c8025005a00240bc806d05f2166a016c009005a0cdc2ac817900d900b619780cf287d009600c800f001a080404b80170012009419a83330ab215740e380eb00d9009600c84e7001e0034100820b012e08fc00b8009104e00b431a85012ca201440128467088e015c06a8099008e01b202bc55300ca46f42d04047888e028402340518902074c06a8099014201b426892bd0dbe2fd49a9404789a21b7c730402d801a005c1a28019104e1404068809701020094158800d001e025c11f8ba106ae0a0c47b80c48033005c007823f003e00b420f800d041600641618345031a0fc200cc047002e003c11f801f005a107c2068421001a080400c8097001216f40768b9d0a5a59440dc4047808e003c1ea800c808f003c11f801f005a107c1b5800d0416005c26783f105861ca407386a2805b003c11f80210a5a0034105820110650086007800d0402082c00b8009220a47dc15a9147260e1ddc93c91a304ce47e43c58035006242f481d81451fbd006e882912d036647ba006c0170042003400d8026805307b40a6401b801a0084007823f003e005c20f840d084212b458f8b9d047e007c210840d0e9e34ec230835c801b025c006801b01010076882912d203e1dd48a3401b801a025c00e801b292212ca006c021003200340e7822f05c6005c013c433000500360068021001e08fc00f80170012107c20c840d084212b4682817900da053406681ff0105003601380210032003c11f801f002e00240f681e10052107c20c840d084212b45ce8d050b7a003401680e51f3606c47ce402d9e2a0bec787400d81b6037c00682fb1e1100a600c800f03c208bc0f68027002e00240038fa91f3e008c020807d03620dbc1b58e331c6243a414b802c804f008400c800f047e005c004802703da078401480071cf63ea47cf80230083043404980911f4d00a600f841f0832103421084ad173a34140dc85bd0a59009e0108019001e08fc00f80170012092c0138029081a4362014c00f002e08fc00f80210a3e0492013c097002e009a010c097002e0084013c3f707ea12b41cd847b069a0e9419983350a4215743384021802e497400c8021039e08ba011cffd01ae3ef2010c0210032003c11f801f0462005c00482c903fe008c01487950cd6009c2184029801e07fc0108019002e00240144023801e07fc0108019002e002401180298052440c7fc90d521ba15b402b883b0eee1dac0d28281005b09cc87440298042139c00c8097001e08fc00b80290aa60df41b58321054a001c0d8802c8053002400b800f003200840ff84e7047e007c73d80290b2606cc413836d005b394488d829704e500a600c8017004247b489490172336450c2b6805710761ddc3b581a5050209ca011c00f03fe0b240108019047e007c11880170012008c01489f90532030c39780f11ffa3fe480d8fff182e03ca014c00f03fe0b240108019047e007c11880170012009c01487a507c22b0a014c2c905d9009e14c80c30e5e03c47fe8ff920363ffc60b82dc80472adc50e8b9f188e2e8a010c019001e08fc00f8231002e107c20c840d095a073c11782c924ba0b7c0108023156e2e8c486828c8047) (ReplayFast.packedGroup 6 0x1f9418d87408183007c03f801500f6004c02281af0182168cafd95d70866031c0798e86802b036c06e84d3002604a4219801505190376073807f0946011405f93c310024cd400994c9025221ea06dc59909a6004c06d8433002a0114073853310a6433a06dc2e50106111427840c781ce01142698013086603a2060c07f00f601a62d1800680b717ec219404581ae011402ac01309423a02022c01f00b634a402a804500fe349c5de841700f2178c9778b4080b7015402280131ac10156022807f002601540348d4b1ac6016c0948b3480d3011402a806900fe1e8c3fe92d11dba2efa034c07f002601e426984a101c5015600f9267008a01fc0098285051a01e46388c5725de03bc574404581ba01a41428055008a036c060875902522b8c4678aec818301fc3d188010fe21ff49b584a90242566c06080c681b70a1400980e101be04a406d8ae481c3007c00981291b59037e00f804500260b34a1681290615011600f828500fe03840228169022e3162022c01f00fe12a40708d29278620043f887ff0f9e1ff49c6926f050a03740098417025210cc072814f014e011492380df18d62bac228943508de488a06fc07f050a039440087f10ffa49bc5eb845107722cba02ac07f04e60002022c41701be004c2198003008a0a145928055024e318206fc01f00fe12a469493c310021fc414280df112e24e202ac01f00fe12a469493c310024cd43f887ff24961ff426f82851a62318422181532b363b7c3c080550fed038600f810c81bb01fc08180e101d603e403c80dd00fe4ca4009843300562ae2075c01f020601fc00980eb176234a470a931f016903ae06e80e1820601fc254801301c2039404182c901d631cc23a8bb281d7007c03f80e51a52247c07540e5803e01fc0098bb11a52247c98f8aea81c3007c081807f00264ca40948433061600ac2828ae280d301c4034810301c204a407240e1803e01c4034810301c20436009812910dd03e608180dd01c903be03f80c7082e178c1464069825201a2075c01f00fe0a3462c84170bc501a600f807100fe004c219814f014e01a44378d2925de2c643ab8233158101a600f807f002610cc0a780a700e200ac03487a310021fc499a818908e6275c0b4875704662ae2034c01f00fe004c219802b00e20c2c67c806881cb007c03f801301c24ca418540e1803e01fc6948e1481bf01fc03d933518ca1d7c091813481bb0b94041407f825201fa06bc0130e8e035c13586ee81b7007c0098f3a817f007c26b84d50db501fe009843300fe134c00a843080ff004c219807f0026134c00a8a20813b004c28d801880ff007c009843309a6005403f8417143501fe009843309a60054001807f008a28744fc8697145101fe009843309a6005403f849f0ffa4b444fc8a29144a23cc9cb8a2680ff004c219807f04e615a203fc01308660394760801301c2039c14e81488027007c276801300fe2214220869e80ff007c09584ed00fe027405f800528020e0c08680eb0db502fe04e80bf01d6037c37340bf813a01fc0958d6d2802043204ec0dd09da01fc08f812b01b60e54002840309ba02fc075940109a6027463f82cb077a11943f4833b00e21f340e7805700121cea04ec0dd09da01fc06d8005017e03ac4f9812b0806030c04e800700f22efa05fc0dd002613b403f812b01b6100c00280c3060a203c60682af013a001c03c80be81b7007c03f812b0186218c0758c0d0fd61f9407780db0fea1a84254811f018613847c8879f0e8612f496887ed07ba502a06dc01f10c603ac06d40ef803e01fc06e88630256030c07587c3013a001c06dc0790fe9027600f82a105be236c06e84e701de377c26886cb01b6146416f84d3039e0274112872d1b9903be00982a100ba03540ea860280ff007c009807f0fde03e458b407f81ba004c09f842d095203bc280807f02aa0f92077c12b0026209c25580ee82ab04fc0ac8155002610b47a4828507f905663678013256a0b6a0aac13f002601e4335413f802603ac09f8079158504fe0758013027e04345a2882701ba2d0c09584e102b22cc41a9815482b303ac0098b43256a3d240aac28515d904fe06e801301d62d0c0958403000601ec09f807f09fa2d140be8b3106ca2b0a09fc01f28223e34598859102c504ae00f8013054213b409f878702562c3a09fc2a1027e1f040758d44827f007c15084ed000a1fcc07cc0eb0705037606e813f01d6004c1508b27027e03ac06e84ed02aa001407c40dd803e04fc075801302b22c6c0ac813f01d6004c508828501ba01ec09f815901d6004c5a18aed02423d243e5867f06320c6c7428b3082b3037409f80eb09da055400294011551055600f813f01d6218a09fc01f01ba004c150813f0fde1fcca0085e6827f004c15084ed027e1e1c00287c0827f004c06e813f06820e8c253842d01de12ac1b2866a827f007c06e801309da1f8439c8155027e22120aac7dd0f8a037419e80130746129c03d928d24921abc1f7413f80f6131c28b94b4821f0b7c37f40ef803e1fbc1f784d906360564229867f01de0b6a074c0150c0d02fe0748609051e19aa035c031083501a61428ae48063007c3e3800504f5002e0058db30719007e00f838500d2019200fc06b070a007c018859b083e168c09f800700fa02fc512402d841e003200fc10f0062)))) (q (q (ReplayFast.packedGroup 6 0x5cc08286891c86275c8e7842b02061a9405381bd029e462c05c824f07f9031e0878119018e06ac8fa41938a6605cc094843302fa02c486540138026052c0e784ff00e6064c00a8e992579061698a8e85026608f20c1c6b12061055e2ac819b0019031e0998017018d023e2ab808f088e0282087c27304ce043a04fc55702d502660be81810c12058ca35866a811b439c21488270132027ca0480d50426086c02e911923023d74183808d0ed21d7460f917b06ea05dc8b5409981760fec0ab81f10b8e029c04c807f02bb09044204099904e10a40f8813b002e02647558ead0b060e342469409221d04ee04c805d28120352092c3450275037e0be801520ea453c27f915080bf139c02f82d28117209c2148345043101d635287a90fe206543d2936b01164cd43d3924b0f9e005409084a9126a130c76f8bd7051224c403a8183030a19bc42484b70bf10376164869c804b009406e80df0bf6070c00a8301059a05c409f40df82ba05c416680de81bb0494012815f02c2074406e4125824a00940be81c3087e0314493813e824b00940be8045921a070a012c045004a049a065c11b000500969cb80450195004e0128012808f011c009404d824a004a00fc013003e013207fc01f01fd088e00f93a68443159c0094133803e04cc00941318026007c098412d8026007c096411b8026007c08d421f84e2004a10ec2630025086600f85a4842f007c2334105820a004a039c01f00e6004a076c0ed0025085624d80128423007c437420185e2004a0ffc509002507f6540801283f3007c34f41f5803e499a0f9c7db0025076e00f888683b3007c44241d7803e21d400941d58d86004a06cc013003e03620e9c9a700250746864801282e305c400941c99b7a004a068c0d1002503360668012838b007c4fb41c3803e218a050c013003e02820e0c33f002506fe3c88012837326f400941b7803e49320adc15b002506d61f080128137007c04d80128367510400941af846a004a04bc013003e025a04ac013003e02520d6c01f10d5024e009801f0125024600f8091002506ae00f918e811f007c04780128353004c00f81f48113007c0448012834f595c00941a5a452004a0d1d2770025068677a8012833b392c009419b8026007cb024195a6c6004a0c7cbe30025062e7a88012831353dc00941879a86004a0c2c5890025060e2c28012830308dc009417d8472004a0bcc605002505d62e4801282e71734009416b803e4be40094169803e2c6a0b3c01f0ff5058e00f87f482c3007c53d415f803e346a0aec01f1a4d056600f8ade82ab007c0b44153803e1fba09fc01f162d04be00f8b128257007c53e4127803e2912091c01f18ad045e00f87ea822b007c3f24113803e1f1a086c01f0f850406200801281f3104400940f3882a004a077c419002503ae210801280cf019c00940e98b0e004a073c41f002503962c7801281c7162c00940e1803e1b6a06fc01f1a55037600f8b9481b7007c50d40d7803e179a065c01f14fd031600f8a02813b18e4009406580ca004a01dc03b002501fe31d8012808b007c02280c518ad011600980450472005403f816f00ee0a9c0818083014e0b248a687a90f564cd439a95972b3a03c203fc09d002608e403f8051803e014204ec013003e08e456f8051988e218a022c01f008a005404e8c5300a2128c27b843315be200499a80ca813b004c00f811b013a4e5c68e80d72bae2c6206bc0130a7a05c2065d29d1169027600f80c4808b007c022886280a3007c00982391266314c62b81710592020c0cd4045802600540018239008a014400f801500060274062d3971a4d02760098239188e05bc03fc01f272e2c62028c01f18ae05bc6238ade808b007c00a8003086601142fd8c58808b004c00f8239002a00ec8ba8003086601140c78d1c808b004c00f93d105c202ec44d84092bae342a00ac013003e00542108419008a01443c18d1d003e004c20c84210f8e2e5403f8c531dba0b342f4407f803e004c20c842105aa0154aeb8b1280ab054421940518026011420f83fb104e019428040458026005420f804502de01541a28045002a007c00983fb083e209c2d2816f00aa139c0288057018a032a028c5e10026107c1fd84cb2ca2014421c85510a9e139202ac01f0026103420c87f304721ee2022c05b002b004c00f8421083e10641fd803f05aa04543e387830a162c4c53d84611729004e02a809d002604a421980150cfe011403f80db07dd01fe04e807f01ae135c00981290866011406e81490206237403c865881bb027400a867f002604a421980da81af004c0948433013a005433f804500aa035c38180dba53a2112063c23d08bd0306089814510b502fe08192cd010502760098045025201aa00ac01f017e03040978015008a004c04e87230f8e039c3828191018e09ec2998689076e1a84a1688d705920ecc0b594931fcd031e03f8015008a004c40e8079013a1c8c073870504f614cc5ad40c1802a0114009806a817f00540228013103a01fc0808079013a1c8c073870519f209ea04ec07f013a01ec2cc409d8232007c02280e70026005438287c709ba118c98e8319092a08f40a680a718c602743a7401581ce011403f80bf002a01ec0608e151fe21a62060c0e7002a030402280bf003e01fc03d8013008a06bc48386990242) (q (ReplayFast.packedGroup 6 0x3a406d8103008622e40a584bf06220e5c27f84db22821a140bd92c30181036e0128173029a036c0538e3681b7026400b86cf029a052404484ff0ea9031601281730f9e492c06281c881af009404c84ed01ae001454980d7005601ec253811f02fa0a145ed8a2c81af00ac094817d16620a1435e870f15c5032eabc8098818f026427386cf019612ac06c4067802e1b3c04a80990bfe066c2da85571d0a019c06380cb81960094015817d033a20dc0948d570de62cb2065c025005605f40ce88410f920ce441b92d1013213b409481f3281607e2033c0990852019a063c025005617fc0b9831b02fa067441c87cf24960bd4062c5171b510306012930725ce02a47f24061809e018421d9114817f02648c084ff22e102e604c80b909fe459c1b190e2817345ac1b190e68163345404c40ad8132052c27f80ac815f10cc865406b804a03bc03591f6813302e4012406b80560094077817d22ea05cc8fa81ed1fbe02a40f5910503c2451c2ff85b3039a1ddc93c836300424782013c02501de009a028c0251f9e0ecc8da4043814e00940818145042a0142018c025234245ba015c02b060a00c4012802b032213542c681ff0be900c60128031005613b40ed83050a3a163403b82a702de040c021805101ca01ec0c5874d020e030202ac137116100c6018802b00aa01dc153816f008602bc28e863680ab00c4276802b03b500c6012811b01de00c401d8273234500c6018802b0e2614742784031804a015401880f3019501569b783cd0057009402a802b00d602e42ce406b89da10fc0ec4055805617ec02a84ed03b1015601293970d3a0b242fd86c900d6005401d874709aa216402a8ec1053a1ffc2e389370299015601288590ffa4b4426a84c1097e1e3437886a707f9011601280ef00d100ae02284a10055011601280b1008a00ac0b784e700ca026405f84fb018e3bdc02a8429018a1b9c21687c102f2030c0d992032046073c118924f027601ca02ac025008a019404c802b02de031c05f84fb016223540868054818f00940eb817328d61b9a05fc04500ca02c423f8500813300940228065016200ac077816f017e01540e280990a02478418d88268133026405885a308510266012802b008a05bc06286e70f8202640d940c5804a0114015816f051e0f940e98786817f02442559411211a06b4084818481630094022802b02de02fc03d8065043e031427d8017063602c205fc0c7017e035c21487c102b60b2416881cf056a093c15740d7808a019410f40c7817e00ac0b7842c818b13fc00b8f82817f0094022802b02de0a3c03283e5043e074c27d80170f0e10a40df80b19d4a0152022c02b02de011421686a10cd600940778201030201e442e885f0e6a0ce42574045804a00ac0b7847900aa1274a35860918b64e5c157402b84860094015804500ca02c405c8285110102c6012828f2b5a3e241f283ef037e209a022c02b0162011441380651f110116022802b023614cc0b240b1804a011407c80b10262000a058c045005604b40684045885a00ac0228051004a02e43734045808a009407c813300050116012811f005601140a48103268e1d2439a814b014e20ac08a80ec808b009408f84d9063602fa015c14b004a011401580b100a20314350828f0f0e05e436493970d3a1e841fe82c9048e048499e86f4818b10b43e080dd02b502c601284790056011402a84d900f60c6c058842d023e02fe94e84548163009494e81a080ab009438b828f07dd0116012802b08f201dc081804500a201ec02a81a10e1217da02ac80f0bed0146214803e808b0094015807701060b2408180ef014e11e402287170f82136424e8395036a1f343f183bb081e54d2022c025005601dc04182c9016611e408386a1008a1c243de85370176068a022c4a9005601dc04182c9008a009426c882d036a1f8c9b782730639011603b811101661a0a015c025020e00ac035880b04f6052c2e280b3059214dc05d850b034a1d3a015c02508f2300c01d84d501e656943ff87cf0296029c3368e1f1c36397a012c045004a00ac2fd80e0808b00940b380d7020a054a012c0250057031c022802b050a04a4097815909ae06243fe92d11dba05a2015c04500aa00aa022c02b02de014409f80c702fa0114142812280a302c4015816f00a202fc1428158817f031c0be81f703850146063817d00a102c6063802b02de04ac06281c3035e036a015d29d050a02fc015850501f6108c0ac402b818e02c407d812f0056057a07dc0b1002a000c07d811a816304a408980c7017e0524081817d03ea055436781c300ca548c7c480b1214604fc41390cb023e01ec3698c6c822712ac0e3810d802e3a9205fc10d02c21b3c0958113017e055408ac0652b5902fe03b80bf03850436086812726de044e06380c5005604aa086c4d7018e06243fe92d11dba070a063c0c70226054c9b08115018e044c0a980770206043437d82c902ce035ca368877266a04d403c81628227059c06b8105822e07f40b140c78226135c08b80d703fe058a04bc19703d6066c04b81a6817304a43678533017210cc84d40b98d9e064c36781290a6605cc03580f3018e02e4216871727f21ff49688285055e4d2c18240b981e6043c26e80b907de04141428740820b1c7c3fe92d126961d3205cc4dd01e61c7c40087f10ffe) (ReplayFast.packedGroup 6 0xce0058bbc8063002c545402f8016283a016c00b154d00a60058a9c804f0bb4015402380162cba00fc00b1581004e0058b408023002c592400f80162d12006c1290056000c214853302fa0044012800b0056004c2e380030852003c299800d03d610cc7db814f218a4144055801f1e66016405a820b0a7a42a200fc03d01023734027843b20d1004e0018429001e14cc05780250026005c1d984332165004e2198fb6801f000c214800f025214cc015817d002310cc844400f804a00ac00580030852029c09481e902fa003c3ab8210801f002c0158003085210cc0068071016a14cc108811d144e050c5de400d825200340a58003085210ca006c00b000610a4108802500560d14001858302fa029c21488a50eae13540c48803107a061c26783fb00fe00340ef81e907a210cc828907300c635f4834400d801a000c12c84290a6610ccacf400d8056009400580a7000605f421480bb114a0842001c0110006003c01380650f61000e008800f004e022c00184ad002610e2001c00f0022009c045802b004a003c0778011004e05f42c18003014e02ec0788739108602742ff83452926003402b401181a600ac0128011001e12b400180ef02fa007c8ba901f207607a40f681df220a47d48a3803526ee0824896401fa4ba00ea008c025000603bc00f4003805600940778003002205f48ba800f004612b40a6820d0105008e06980028023000c153803a800705340078027104e0d1400180110046009c00787b1104e0d1402e8033005208640324029801e10e4009806480070094007834501de000c2198029007a012c02b4029804a003c07780030866209c1a280810047046410b401f828a000a007c129001600ac00f817d001e283c1428b4517f62baa00fc00f0bf6009407785a3000e224c03d89f8802721a476d80cd09c9003e015802502fa03bc001800f0026007c0a28009004600c47e14023801e007c0ee802304d21bfa011c04902fe082c01184cf057603f427c401f8026003c1eb801e804708341fa401f8056009400580ef02fa457c8b7800900623f0c0f186c1226d004e00785c3029a0094015817d01de003c0f58e990ab613a405080130d9201240f2817f057603f41ab40138056009400580ef03d605f40f291370012459c001900528d645d437191730a921444134914e801f003c00f8013023206da009c01f0052004a00fc02501de000c00f806d028a004c007800d005a01bc0c6843907e6033c064847b0aba4c7200fc013028e003a009c025001600ac00780ef000605f40a8915f21c6004c015802501de05f42ac802303ce007c7ac870104360032011c02b004a1564077817d09d2028c0f8802f028a172c06c86e322e9003e005802b004a03bc0be800f22be459c12b90e2802707ec8b7814520624c0c403400f804a03bc007801303c207b402180071f3e011c1068205095a3ea4011807d0081011e012802b001603bc0038151049a20cc15a82cf0b76026c1c88bc107fe0a4c73d4043802607840f68033041a0ae4267814d0a624e2a019c5a30959004e01280ef002646d4879900f010a02f40ba805103be029489e4013804a03bca258003002643ec005802501de477c162879d24f2176440380ab207205147eb401380160b143ce879924f24a4c1b18032801f009401580ef0416003c8da90f323620b2c0098f75040e44840d88053033e05da007c00b004a00ac077800304160b143ce879924f24a4c019836323a20b3ca35800e8067009407790fb00663ee434681df10224372019c02501de02a41d992e72202078486e4013a8a61bb2007c00b0d3a35b2005c02501de0094005809902e6073c0078033029a052c3f3806d0026002413482b5041a081410580872a1e1df40238025013205cc186805509fe48149019189008644d202ac30d23e647c48c3912b008715242d9866f102900ce005800f0462073c05381e900aa017c03080130066010a030c0250016003c11880a700aa017c0f481cf02e64134838803386c6072c019405f804a05cc04c91df23ce13fc8574055804a05cc18c800d05ea17fc3e788390339011e8ef84ff23cd010e012809902e6443427f910080670094005800f04624c1ca87815d0339004e012809902e6452c27f9144801f0094015809902e605f4af2400b80561b3c0098089035217740b58539013e026c007800b013205f48b390e322da0d6c8b980b30072176403080d10ec6501c0a292a103060c8a009c025001e002c36780950132004c11880330bfe066c023819d0a9e049441c80c5018d00ce00586cf00ca01aa009c1cf0d9e01cc2da802b01321b3c0be801300d5003e3678156801700ac021805502fa019c00b86cf039e002c0a681a9011202c405f81bb0171002e0158099039e015427f817d00ce005c367809509ce0514142800b0a9e096400780a11d56082c056400b8132209c3678095001609cc04c86cf0122025427386ad011e44ec8d780971d7e174c88f827921e2017c60b803280ab0264413842900ce005c3678107039e052c0a481a9011205b40a0809b00aa00ac3678099029602240d48149039e041c0be8129018236fc07b80fd01aa037c83e906b20860bbc7f540c181321b3c04481e702da36fc1f44043825a00ac01280670132005c06580d709320c6c0be8173039e031441c807f01c6))) (q (ReplayFast.packedGroup 5 0x17c36480090592013c00a80270f4a130c3f4807b000635142d8808118bd002634e8000800f0004027803b00b6001a002c001000a04a43648a110b6200140948009140a018c4fe4009800a04a450880010d9202dc16480050252283402780731412000c07284a500b10016002815108660014027803b000f422400087df0605000e2148002800b00049cb84ed000a054452781f9010a2892000c00909da0034012800101ce01ec003801700d1001e008800100f6002407380130b46001c27f8f8300ae003a009c011000201ec00484ab09ce3b4c06c81450002039c2d1800709fe01fa008c00100f6002410e8017002255e400740118002168c030400f801a00242768023000a010a006c04f001200049b0816f00ee020c16480d1025a17dc0288067007900260008133001201ec02240098052000409980030062014c000883f0ffa4e3402e80408003006421f800d0002004402a8015001e004c03e801e800300b40068001006a00ac00f4001805a0004038804f002a01ac06182dd039e0b24976808680030074016801f004200640278015000201e40878007002e13fc00480a701ea1ccc99a8221026a3e0c01b8f968013008400c801500f2001c27f80170036002441384e700fe368c0f081390a9e0282010c01d005a007c010814a803f0064276801f000a00ca016c01909da009601780050059008600d81ed014e006401f80170012013c00a80791cde3cb478d8f2701ea043c3998f31266a465c09a401d887e006200dc065001200644138501002e3e24027801522d6439c04681ef028a29e400d95eb021e457200dc0390f761e2a004c01b00ca0024027915c8037073c4564009863e006c04981e90012022200dc01903d2024c004813d0115006629980210096011c006811b0092009400d8329003242f48d1806d028a043c07f401b8236006c00c806d04460824026401b8236006c00cc2030031006e0368223009a006c107801c8043012c00680250ab2066c010404b801a046c0128047009244148f091bf06c61d84321804a809307a4049800900dd011e0068025009e046c2999174804b03ac02480468017002c03a802480571184015408b83320092044d4f10049021e0058390810b138c0154081921a00aa03fd299004901f60ea802a80e705c4015406f92de0092035c1c10055019e340802a80c706e40154037801600da030ce890049017e1478024800b0014012405d831e009202cd2610055015e18d802480ab0e54012405389aa0092028c00b115d013e0be802a8097002c162404982020092023c00b1a71010e0058d548083002c555403d8016252201ac00b1a8d) (q (ReplayFast.packedGroup 1 0x3c00380050002005402780090592009c261807b00061e9400686c90016004416f8aec80230b240da82df15c1003e59181b5168500360008007000a) (ReplayFast.packedGroup 0 0x408580070d1e001c002800d00120b240278015004e1e94261807b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38733 : (runProg 6 (evenMask 217) (s38733,get4 s38733 0) p38733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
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
  intro h8 h16 h22 h28 h29 h64 h76 h78 h84 h87 h90 h93 h110 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R Z7106 u64 64),(R u1 Z3 1)⟩,⟨(R u87 Z1177 87),(R Z4928 u76 76),(R Z7848 u64 64),(R u87 Z1177 87)⟩,⟨Z2052,(R (R Z5485 u22 22) u124 124),Z2052,Z2052⟩,⟨Z2790,Z6218,Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4054 u76 76),(R Z7338 u16 16),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1360,(R (R Z5035 u76 76) u127 127),Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R Z5707 u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2947,Z6440,Z2947,Z2947⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4310 u84 84) u127 127),Z7475,(R Z455 u77 77)⟩,⟨(R Z1672 u94 94),Z5278,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2482 u110 110),(R Z5816 u127 127),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6719,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4586 u127 127),(R Z7686 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1881,(R (R Z5381 u84 84) u127 127),Z1881,Z1881⟩,⟨Z2626,Z5980,Z2626,Z2626⟩,⟨Z3546,Z6867,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,Z7165,(R u65 Z28 65)⟩,⟨(R u87 Z1193 87),(R (R Z4947 u76 76) u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2069 8),(R (R Z5502 u22 22) u127 127),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2841,Z6296,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z233 65),(R Z4096 u76 76),(R (R Z7366 u16 16) u94 94),(R u65 Z233 65)⟩,⟨Z1400,(R (R Z5051 u76 76) u124 124),Z1400,Z1400⟩,⟨(R u43 Z2248 43),Z5768,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3005 43),Z6480,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4356 u22 22),(R Z7533 u94 94),(R u43 Z522 43)⟩,⟨Z1754,Z5294,Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R Z5832 u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3335,(R Z6767 u16 16),Z3335,Z3335⟩⟩,⟨⟨(R Z958 u23 23),Z4616,(R Z7757 u28 28),(R Z958 u23 23)⟩,⟨(R u109 Z1925 109),(R Z5401 u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6024,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3604,Z6889,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R Z7293 u16 16),(R u65 Z65 65)⟩,⟨(R u87 Z1236 87),(R Z4992 u76 76),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2101 u72 72),Z5673,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2869,Z6350,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z307 8),Z4220,(R Z7389 u16 16),(R u8 Z307 8)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z5206 u84 84),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2310 45),Z5784,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3117 45),(R (R Z6568 u28 28) u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z631 45),Z4500,(R Z7617 u64 64),(R u45 Z631 45)⟩,⟨(R u43 Z1802 43),(R Z5310 u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2526 49),(R Z5849 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3418,(R Z6792 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z1008,Z4652,(R Z7787 u94 94),Z1008⟩,⟨Z1973,(R (R Z5417 u84 84) u127 127),Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z6084,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3652,(R Z6972 u28 28),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R Z7315 u16 16),(R u65 Z117 65)⟩,⟨(R u93 Z1299 93),(R (R Z5018 u76 76) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2204 u110 110),Z5691,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2885,Z6402,Z2885,Z2885⟩⟩,⟨⟨(R u8 Z363 8),(R Z4267 u84 84),(R Z7424 u28 28),(R u8 Z363 8)⟩,⟨(R u93 Z1610 93),Z5251,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5800,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3189,(R Z6670 u64 64),Z3189,Z3189⟩⟩,⟨⟨Z758,Z4560,(R Z7656 u94 94),Z758⟩,⟨Z1858,(R Z5355 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z5866 u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3493,Z6833,Z3493,Z3493⟩⟩,⟨⟨Z1125,(R Z4700 u124 124),(R Z7822 u64 64),Z1125⟩,⟨Z2017,(R Z5469 u22 22),Z2017,Z2017⟩,⟨Z2771,Z6148,Z2771,Z2771⟩,⟨Z3688,(R Z7030 u64 64),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R Z7131 u28 28),(R u1 Z8 1)⟩,⟨(R u87 Z1181 87),(R Z4932 u76 76),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2057,(R Z5489 u22 22),Z2057,Z2057⟩,⟨Z2804,(R Z6238 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4062 u22 22) u76 76),(R (R Z7342 u16 16) u64 64),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1383 u28 28),(R (R Z5039 u76 76) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2236 107),Z5756,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2958,(R Z6448 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4332 u22 22),Z7480,(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1677 u94 94),(R Z5282 u124 124),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2486,(R Z5820 u124 124),Z2486,Z2486⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6730 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z899,Z4594,(R Z7729 u64 64),Z899⟩,⟨Z1885,(R Z5386 u84 84),Z1885,Z1885⟩,⟨Z2639,(R Z5990 u28 28),Z2639,Z2639⟩,⟨Z3555,Z6871,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z35,Z3816,(R Z7176 u16 16),Z35⟩,⟨(R u87 Z1197 87),(R (R (R Z4951 u76 76) u84 84) u127 127),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2080,(R (R Z5506 u22 22) u124 124),Z2080,Z2080⟩,⟨Z2847,Z6304,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z251 8),(R Z4106 u76 76),(R (R Z7376 u16 16) u64 64),(R u8 Z251 8)⟩,⟨Z1409,(R (R (R Z5055 u76 76) u124 124) u127 127),Z1409,Z1409⟩,⟨(R u43 Z2252 43),Z5772,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3041 107),Z6488,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4364 u22 22),Z7552,(R u107 Z551 107)⟩,⟨Z1771,Z5298,Z1771,Z1771⟩,⟨(R u113 Z2514 113),(R (R Z5836 u124 124) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,(R Z6773 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u87 Z980 87),Z4628,(R Z7763 u28 28),(R u87 Z980 87)⟩,⟨Z1943,(R (R Z5405 u84 84) u124 124),Z1943,Z1943⟩,⟨(R (R Z2680 u84 84) u124 124),Z6036,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3616,Z6898,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3842,(R Z7301 u16 16),(R u65 Z69 65)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z4996 u76 76),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5677 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2873,(R Z6366 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z341,Z4234,(R Z7393 u16 16),Z341⟩,⟨Z1572,(R Z5213 u22 22),Z1572,Z1572⟩,⟨(R u109 Z2320 109),(R Z5788 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6582 u94 94),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z4506,(R Z7626 u64 64),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨(R u107 Z1819 107),(R (R Z5317 u22 22) u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),Z5853,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3436,Z6801,Z3436,Z3436⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z4668,(R Z7792 u94 94),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1981,(R Z5447 u22 22),Z1981,Z1981⟩,⟨Z2737,(R Z6100 u64 64),Z2737,Z2737⟩,⟨Z3658,(R Z6995 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R (R Z7319 u16 16) u64 64),(R u65 Z127 65)⟩,⟨(R u90 Z1341 90),(R Z5022 u76 76),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2214 43),(R Z5695 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2890,(R Z6414 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u8 Z372 8),(R Z4280 u84 84),(R Z7447 u28 28),(R u8 Z372 8)⟩,⟨Z1627,(R Z5255 u124 124),Z1627,Z1627⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5804 u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3209 u94 94) u110 110),Z6680,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z775,Z4568,Z7668,Z775⟩,⟨Z1863,(R Z5359 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R (R Z5870 u124 124) u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3500,(R Z6842 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z1133,(R Z4708 u127 127),(R Z7832 u64 64),Z1133⟩,⟨Z2022,(R Z5473 u22 22),Z2022,Z2022⟩,⟨Z2775,(R Z6166 u64 64),Z2775,Z2775⟩,⟨Z3713,(R Z7053 u16 16),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R Z7141 u94 94),(R u65 Z19 65)⟩,⟨(R u87 Z1185 87),(R (R Z4936 u76 76) u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2061,(R Z5494 u22 22),Z2061,Z2061⟩,⟨(R u87 Z2817 87),(R Z6248 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4074 u76 76),(R (R Z7354 u16 16) u28 28),(R u1 Z200 1)⟩,⟨Z1387,(R Z5043 u76 76),Z1387,Z1387⟩,⟨(R u107 Z2240 107),(R Z5760 u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2972 u26 26),(R Z6460 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4342 u22 22),(R Z7500 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5286,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2495 49),Z5824,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3319,Z6740,Z3319,Z3319⟩⟩,⟨⟨(R Z907 u26 26),Z4608,(R (R Z7747 u28 28) u64 64),(R Z907 u26 26)⟩,⟨Z1889,(R Z5390 u84 84),Z1889,Z1889⟩,⟨Z2646,Z6000,Z2646,Z2646⟩,⟨Z3561,Z6875,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7232,(R u1 Z41 1)⟩,⟨Z1201,(R (R Z4958 u22 22) u76 76),Z1201,Z1201⟩,⟨Z2087,Z5664,Z2087,Z2087⟩,⟨Z2856,Z6326,Z2856,Z2856⟩⟩,⟨⟨(R u78 Z282 78),(R Z4116 u76 76),(R Z7380 u16 16),(R u78 Z282 78)⟩,⟨(R u93 Z1503 93),(R Z5198 u84 84),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2299 45),(R Z5776 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3073 u64 64),Z6524,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4476,Z7558,(R u107 Z558 107)⟩,⟨Z1778,(R Z5302 u127 127),Z1778,Z1778⟩,⟨(R u113 Z2518 113),Z5841,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,(R Z6777 u16 16),Z3393,Z3393⟩⟩,⟨⟨Z992,(R Z4637 u124 124),(R Z7770 u94 94),Z992⟩,⟨Z1959,(R (R Z5409 u84 84) u124 124),Z1959,Z1959⟩,⟨(R u49 Z2693 49),Z6050,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3620,(R (R Z6922 u16 16) u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3849,(R (R Z7306 u16 16) u64 64),(R u1 Z89 1)⟩,⟨(R u90 Z1283 90),(R Z5000 u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2175,Z5681,Z2175,Z2175⟩,⟨Z2877,Z6378,Z2877,Z2877⟩⟩,⟨⟨(R u87 Z345 87),(R Z4244 u124 124),Z7399,(R u87 Z345 87)⟩,⟨Z1591,(R Z5217 u22 22),Z1591,Z1591⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5792,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3167,(R Z6594 u94 94),Z3167,Z3167⟩⟩,⟨⟨Z724,(R Z4510 u127 127),(R Z7642 u64 64),Z724⟩,⟨Z1840,(R (R Z5321 u22 22) u84 84),Z1840,Z1840⟩,⟨(R u113 Z2550 113),Z5858,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,Z6812,Z3462,Z3462⟩⟩,⟨⟨(R u87 Z1071 87),(R Z4682 u124 124),Z7797,(R u87 Z1071 87)⟩,⟨(R Z1990 u110 110),(R (R Z5451 u22 22) u124 124),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2757 u22 22),Z6116,(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3674,(R Z7005 u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R Z7328 u16 16),Z141⟩,⟨(R u90 Z1348 90),(R (R Z5026 u76 76) u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2223 43),(R Z5699 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2916,Z6424,Z2916,Z2916⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4292 u84 84),(R (R Z7452 u28 28) u64 64),(R (R u8 Z377 8) u16 16)⟩,⟨Z1657,Z5269,Z1657,Z1657⟩,⟨(R Z2457 u16 16),(R Z5808 u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3234 u64 64),Z6692,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z813,Z4574,Z7675,Z813⟩,⟨Z1870,(R Z5373 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2602 113),Z5960,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,(R Z6846 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z1142 u94 94),(R Z4724 u124 124),Z7837,(R Z1142 u94 94)⟩,⟨Z2043,(R Z5477 u22 22),Z2043,Z2043⟩,⟨Z2780,Z6186,Z2780,Z2780⟩,⟨Z3722,(R Z7061 u16 16),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,Z7159,(R u65 Z24 65)⟩,⟨(R u87 Z1189 87),(R (R Z4943 u76 76) u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u8 Z2065 8),(R (R Z5498 u22 22) u127 127),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2829 87),(R (R Z6289 u16 16) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4083 u76 76),(R (R Z7360 u16 16) u28 28),(R u65 Z221 65)⟩,⟨Z1393,(R Z5047 u76 76),Z1393,Z1393⟩,⟨(R u43 Z2244 43),Z5764,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2992 90),Z6470,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4349 u22 22),(R Z7511 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1731,Z5290,Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z5828,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3324,Z6758,Z3324,Z3324⟩⟩,⟨⟨(R u90 Z929 90),(R Z4612 u124 124),(R (R Z7753 u28 28) u64 64),(R u90 Z929 90)⟩,⟨(R u45 Z1899 45),(R Z5395 u84 84),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2651,Z6010,Z2651,Z2651⟩,⟨Z3598,(R Z6885 u16 16),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,Z7272,(R u1 Z45 1)⟩,⟨(R u8 Z1221 8),(R (R Z4962 u22 22) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2097 u72 72),Z5668,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2865 u64 64),Z6336,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4196 u22 22),(R Z7385 u16 16),(R Z296 u72 72)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),(R Z5202 u84 84),(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨(R u45 Z2306 45),(R Z5780 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6554 u28 28),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4492,(R Z7577 u64 64),(R (R Z588 u16 16) u28 28)⟩,⟨Z1782,(R Z5306 u127 127),Z1782,Z1782⟩,⟨Z2522,Z5845,Z2522,Z2522⟩,⟨Z3399,(R Z6783 u28 28),Z3399,Z3399⟩⟩,⟨⟨Z999,Z4642,(R Z7782 u94 94),Z999⟩,⟨Z1966,(R Z5413 u84 84),Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z6068 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3639,Z6940,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R (R Z7310 u16 16) u28 28),(R u1 Z101 1)⟩,⟨(R u90 Z1290 90),(R Z5014 u76 76),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2195,Z5685,Z2195,Z2195⟩,⟨Z2881,Z6388,Z2881,Z2881⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4254 u22 22) u84 84),Z7408,(R u8 Z356 8)⟩,⟨(R u87 Z1603 87),(R (R Z5221 u22 22) u127 127),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2334 45),Z5796,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3181 u64 64),Z6638,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4554,(R Z7648 u28 28),(R Z747 u16 16)⟩,⟨Z1849,(R (R Z5325 u22 22) u84 84),Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z5862 u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3467,Z6823,Z3467,Z3467⟩⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),(R Z4692 u127 127),(R Z7814 u64 64),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R Z1995 u110 110),(R Z5465 u22 22),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2762,(R Z6134 u94 94),Z2762,Z2762⟩,⟨Z3680,(R Z7021 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3884,(R (R Z7334 u16 16) u94 94),(R u8 Z158 8)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5030 u76 76),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2227 107),Z5703,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),Z6432,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4302 u84 84) u124 124),(R Z7467 u64 64),(R u1 Z414 1)⟩,⟨Z1668,Z5273,Z1668,Z1668⟩,⟨Z2478,Z5812,Z2478,Z2478⟩,⟨Z3304,(R Z6700 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4580 u124 124),Z7679,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,(R Z5377 u84 84),Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z5970,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3522,(R (R Z6855 u64 64) u94 94),Z3522,Z3522⟩⟩,⟨⟨(R Z1146 u94 94),(R (R Z4921 u76 76) u84 84),(R Z7842 u64 64),(R Z1146 u94 94)⟩,⟨Z2048,(R Z5481 u22 22),Z2048,Z2048⟩,⟨Z2784,Z6210,Z2784,Z2784⟩,⟨Z3738,Z7076,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R Z7108 u28 28),(R u1 Z4 1)⟩,⟨(R u87 Z1178 87),(R Z4929 u76 76),(R Z7850 u64 64),(R u87 Z1178 87)⟩,⟨(R u8 Z2053 8),(R Z5486 u22 22),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2793,Z6220,Z2793,Z2793⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4056 u76 76),(R Z7339 u16 16),(R (R Z189 u72 72) u76 76)⟩,⟨Z1371,(R Z5036 u76 76),Z1371,Z1371⟩,⟨(R u107 Z2233 107),Z5753,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2949,Z6442,Z2949,Z2949⟩⟩,⟨⟨Z459,(R (R Z4312 u84 84) u127 127),Z7476,Z459⟩,⟨(R Z1673 u94 94),Z5279,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2483 u110 110),Z5817,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6721 u28 28),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4587 u127 127),(R Z7687 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,(R Z5382 u84 84),Z1882,Z1882⟩,⟨Z2628,Z5982,Z2628,Z2628⟩,⟨Z3547,(R Z6868 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R Z7169 u64 64),(R u65 Z30 65)⟩,⟨(R u87 Z1194 87),(R (R Z4948 u76 76) u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2076,(R (R Z5503 u22 22) u124 124),Z2076,Z2076⟩,⟨Z2843,Z6298,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z239 65),(R Z4098 u76 76),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u65 Z239 65)⟩,⟨Z1404,(R Z5052 u76 76),Z1404,Z1404⟩,⟨(R u43 Z2249 43),Z5769,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3007 43),Z6482,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4358 u22 22) u124 124),(R Z7535 u94 94),(R u43 Z525 43)⟩,⟨Z1755,(R Z5295 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z5833,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,(R (R Z6769 u16 16) u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z959 u23 23),(R Z4618 u127 127),(R (R Z7758 u28 28) u64 64),(R Z959 u23 23)⟩,⟨(R u109 Z1930 109),(R (R Z5402 u84 84) u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2677 u84 84),(R Z6026 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3613,(R Z6891 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R Z7295 u16 16),(R u65 Z66 65)⟩,⟨Z1242,(R Z4993 u76 76),Z1242,Z1242⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5674,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2870,Z6352,Z2870,Z2870⟩⟩,⟨⟨(R u8 Z309 8),Z4224,(R Z7390 u16 16),(R u8 Z309 8)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R Z5207 u84 84) u127 127),(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨(R u45 Z2311 45),(R Z5785 u127 127),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3119 45),(R Z6574 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4502 u124 124),Z7618,(R u45 Z633 45)⟩,⟨Z1807,(R (R Z5311 u124 124) u127 127),Z1807,Z1807⟩,⟨(R u49 Z2527 49),(R Z5850 u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,Z6794,Z3432,Z3432⟩⟩,⟨⟨Z1042,Z4656,(R Z7788 u94 94),Z1042⟩,⟨Z1975,(R Z5444 u22 22),Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z6092,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3653,Z6976,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R Z7316 u16 16),(R u65 Z118 65)⟩,⟨(R u90 Z1335 90),(R Z5019 u76 76),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2206 u110 110),(R Z5692 u127 127),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2886,Z6404,Z2886,Z2886⟩⟩,⟨⟨(R u8 Z365 8),(R Z4268 u84 84),Z7428,(R u8 Z365 8)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5252,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5801 u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3195,(R Z6672 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z772 u77 77),Z4562,(R (R Z7659 u64 64) u94 94),(R Z772 u77 77)⟩,⟨Z1859,(R Z5356 u84 84),Z1859,Z1859⟩,⟨Z2575,(R (R Z5867 u124 124) u127 127),Z2575,Z2575⟩,⟨Z3495,(R (R Z6839 u28 28) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z1127,Z4702,(R Z7826 u64 64),Z1127⟩,⟨Z2018,(R (R Z5470 u22 22) u124 124),Z2018,Z2018⟩,⟨Z2772,Z6152,Z2772,Z2772⟩,⟨Z3707,(R Z7033 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R Z7135 u28 28),(R u1 Z9 1)⟩,⟨(R u87 Z1182 87),(R Z4933 u76 76),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u8 Z2058 8),(R (R Z5491 u22 22) u124 124),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2809 u23 23),(R Z6240 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4063 u22 22) u76 76),(R Z7348 u16 16),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1384 u28 28),(R Z5040 u76 76),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2237 107),Z5757,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2960,(R Z6454 u28 28),Z2960,Z2960⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4334 u22 22),(R Z7482 u64 64),(R (R Z482 u14 14) u26 26)⟩,⟨Z1678,Z5283,Z1678,Z1678⟩,⟨(R u49 Z2490 49),Z5821,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3316 u124 124),(R Z6732 u16 16),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4598,(R Z7732 u64 64),(R (R Z904 u22 22) u26 26)⟩,⟨Z1886,(R (R Z5387 u84 84) u124 124),Z1886,Z1886⟩,⟨Z2640,(R Z5991 u28 28),Z2640,Z2640⟩,⟨Z3557,Z6872,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R Z7182 u16 16),(R u1 Z37 1)⟩,⟨(R u87 Z1198 87),(R (R Z4954 u22 22) u76 76),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2081,(R (R (R Z5507 u22 22) u124 124) u127 127),Z2081,Z2081⟩,⟨Z2850,(R Z6312 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z260 8),(R Z4108 u76 76),(R Z7377 u16 16),(R u8 Z260 8)⟩,⟨Z1412,(R (R Z5056 u76 76) u127 127),Z1412,Z1412⟩,⟨(R u107 Z2269 107),(R Z5773 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3045 107),(R Z6490 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4365 u22 22) u127 127),Z7553,(R u107 Z554 107)⟩,⟨Z1772,Z5299,Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z5837 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3378,(R Z6774 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u87 Z981 87),Z4630,(R Z7764 u28 28),(R u87 Z981 87)⟩,⟨Z1949,(R Z5406 u84 84),Z1949,Z1949⟩,⟨Z2681,(R Z6040 u16 16),Z2681,Z2681⟩,⟨Z3617,(R Z6900 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3845,(R Z7302 u16 16),(R u65 Z70 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z4997 u76 76),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5678,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2874,(R Z6368 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u87 Z342 87),Z4236,(R (R Z7394 u16 16) u64 64),(R u87 Z342 87)⟩,⟨Z1578,(R Z5214 u22 22),Z1578,Z1578⟩,⟨(R u109 Z2322 109),Z5789,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6586 u94 94),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),Z4507,(R Z7629 u64 64),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨(R u107 Z1827 107),(R (R Z5318 u22 22) u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R Z5854 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3437,Z6803,Z3437,Z3437⟩⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z4672 u127 127),(R (R Z7793 u64 64) u94 94),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1982,(R Z5448 u22 22),Z1982,Z1982⟩,⟨Z2745,Z6102,Z2745,Z2745⟩,⟨Z3660,(R Z6997 u28 28),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R Z7320 u16 16),(R u65 Z128 65)⟩,⟨(R u90 Z1342 90),(R Z5023 u76 76),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2218 43),Z5696,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2891,Z6418,Z2891,Z2891⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4282 u84 84),(R Z7448 u28 28),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5256,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5805,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3210 u94 94) u110 110),Z6682,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R Z776 u77 77),Z4570,(R Z7672 u64 64),(R Z776 u77 77)⟩,⟨Z1864,(R (R Z5360 u84 84) u124 124),Z1864,Z1864⟩,⟨(R u49 Z2586 49),(R Z5871 u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3501,(R Z6843 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z1134,(R Z4712 u124 124),Z7833,Z1134⟩,⟨Z2025,(R Z5474 u22 22),Z2025,Z2025⟩,⟨Z2776,Z6178,Z2776,Z2776⟩,⟨Z3715,(R Z7056 u16 16),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,Z7146,(R u65 Z20 65)⟩,⟨(R u87 Z1186 87),(R (R (R Z4937 u22 22) u76 76) u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u8 Z2062 8),(R Z5495 u22 22),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2819,(R (R Z6254 u16 16) u28 28),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z206 1),(R Z4075 u76 76),(R (R Z7356 u16 16) u28 28),(R u1 Z206 1)⟩,⟨Z1388,(R (R Z5044 u76 76) u124 124),Z1388,Z1388⟩,⟨(R u107 Z2241 107),Z5761,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2982 90),Z6464,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4344 u22 22),(R Z7502 u28 28),(R u78 Z492 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5287,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),(R Z5825 u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3320,Z6742,Z3320,Z3320⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4609 u124 124),(R Z7748 u28 28),(R (R Z908 u22 22) u26 26)⟩,⟨Z1890,(R Z5391 u84 84),Z1890,Z1890⟩,⟨Z2647,Z6002,Z2647,Z2647⟩,⟨Z3572,(R Z6877 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R Z7237 u64 64),(R u1 Z42 1)⟩,⟨(R u8 Z1218 8),(R (R Z4959 u22 22) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2089,Z5665,Z2089,Z2089⟩,⟨Z2859,Z6328,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4118 u76 76) u127 127),(R (R Z7382 u16 16) u64 64),(R u78 Z290 78)⟩,⟨(R u93 Z1510 93),(R Z5199 u84 84),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2300 45),Z5777,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z6534 u28 28) u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4482,(R Z7560 u64 64),(R Z559 u76 76)⟩,⟨Z1779,Z5303,Z1779,Z1779⟩,⟨(R u113 Z2519 113),(R Z5842 u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3394,(R (R Z6778 u16 16) u64 64),Z3394,Z3394⟩⟩,⟨⟨Z993,(R Z4638 u124 124),(R Z7772 u94 94),Z993⟩,⟨Z1962,(R Z5410 u84 84),Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z6052,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3632,(R Z6926 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R Z7307 u16 16),(R u1 Z91 1)⟩,⟨(R u90 Z1284 90),(R (R Z5001 u76 76) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2176,Z5682,Z2176,Z2176⟩,⟨Z2878,Z6380,Z2878,Z2878⟩⟩,⟨⟨(R u87 Z346 87),Z4246,(R Z7401 u28 28),(R u87 Z346 87)⟩,⟨(R u93 Z1599 93),(R Z5218 u22 22),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2330 45),(R Z5793 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3176,Z6608,Z3176,Z3176⟩⟩,⟨⟨Z736,(R Z4511 u127 127),(R Z7644 u28 28),Z736⟩,⟨Z1841,(R (R Z5322 u22 22) u84 84),Z1841,Z1841⟩,⟨(R u113 Z2551 113),(R Z5859 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,(R Z6817 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u87 Z1072 87),(R Z4684 u124 124),Z7805,(R u87 Z1072 87)⟩,⟨(R Z1991 u110 110),(R Z5452 u22 22),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R Z2758 u22 22),Z6118,(R Z2758 u22 22),(R Z2758 u22 22)⟩,⟨Z3675,(R (R Z7008 u64 64) u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3881,(R (R Z7331 u16 16) u64 64),(R u8 Z146 8)⟩,⟨(R u90 Z1349 90),(R Z5027 u76 76),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2224 43),Z5700,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2921 113),Z6426,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4293 u84 84),(R Z7455 u94 94),(R (R u8 Z378 8) u16 16)⟩,⟨Z1658,Z5270,Z1658,Z1658⟩,⟨(R (R Z2458 u16 16) u64 64),Z5809,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),Z6694,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z819 78),Z4575,Z7676,(R u78 Z819 78)⟩,⟨Z1873,(R Z5374 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z5962,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3517,(R (R Z6847 u28 28) u64 64),Z3517,Z3517⟩⟩,⟨⟨(R Z1143 u94 94),(R (R Z4726 u124 124) u127 127),Z7838,(R Z1143 u94 94)⟩,⟨Z2044,(R (R Z5478 u22 22) u124 124),Z2044,Z2044⟩,⟨Z2781,Z6188,Z2781,Z2781⟩,⟨Z3724,(R Z7062 u16 16),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,Z7160,(R u65 Z25 65)⟩,⟨(R u87 Z1190 87),(R (R Z4944 u76 76) u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2066,(R Z5499 u22 22),Z2066,Z2066⟩,⟨(R u87 Z2832 87),(R (R Z6290 u16 16) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4084 u76 76),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u65 Z226 65)⟩,⟨Z1394,(R (R Z5048 u76 76) u124 124),Z1394,Z1394⟩,⟨(R u43 Z2245 43),(R Z5765 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2993 u124 124),Z6474,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4350 u22 22),(R Z7525 u28 28),(R u90 Z505 90)⟩,⟨Z1742,(R Z5291 u127 127),Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R Z5829 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R Z6764 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R Z932 u84 84),Z4613,(R Z7754 u28 28),(R Z932 u84 84)⟩,⟨(R u45 Z1905 45),(R (R Z5396 u84 84) u127 127),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2660,Z6012,Z2660,Z2660⟩,⟨Z3599,Z6886,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R Z7282 u64 64),(R u65 Z62 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R (R Z4963 u22 22) u76 76) u124 124),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R Z2098 u72 72),(R Z5669 u124 124),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2866 u64 64),Z6340,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z300,Z4206,(R Z7386 u16 16),Z300⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),(R Z5203 u84 84),(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,⟨(R u45 Z2307 45),Z5781,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3105,(R Z6560 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R Z589 u28 28),Z4493,(R (R Z7596 u28 28) u64 64),(R Z589 u28 28)⟩,⟨Z1784,(R Z5307 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2523 49),(R Z5846 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3412,Z6787,Z3412,Z3412⟩⟩,⟨⟨Z1001,Z4644,(R Z7783 u94 94),Z1001⟩,⟨Z1967,(R (R Z5414 u84 84) u127 127),Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z6070,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3641,(R Z6945 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R (R Z7311 u16 16) u94 94),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R Z5015 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2201,(R Z5686 u127 127),Z2201,Z2201⟩,⟨Z2882,Z6392,Z2882,Z2882⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4256 u22 22) u84 84),(R Z7410 u64 64),(R u8 Z357 8)⟩,⟨Z1604,Z5248,Z1604,Z1604⟩,⟨(R u45 Z2335 45),Z5797,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3182 u64 64),Z6640,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4555,(R Z7649 u28 28),(R Z748 u16 16)⟩,⟨Z1850,(R (R (R Z5326 u22 22) u84 84) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z5863 u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3488,Z6824,Z3488,Z3488⟩⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),Z4693,(R Z7816 u64 64),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1996,(R Z5466 u22 22),Z1996,Z1996⟩,⟨Z2764,Z6140,Z2764,Z2764⟩,⟨Z3682,Z7023,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3885,(R Z7335 u16 16),(R u8 Z159 8)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5031 u76 76),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2228 107),(R Z5704 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),Z6434,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4304 u84 84) u124 124),Z7468,(R u65 Z434 65)⟩,⟨Z1669,(R Z5274 u124 124),Z1669,Z1669⟩,⟨Z2479,(R Z5813 u127 127),Z2479,Z2479⟩,⟨Z3305,(R Z6708 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4582,(R Z7681 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,(R Z5378 u84 84),Z1877,Z1877⟩,⟨(R u113 Z2614 113),Z5972,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3524,Z6857,Z3524,Z3524⟩⟩,⟨⟨(R Z1147 u94 94),(R (R Z4922 u22 22) u76 76),Z7843,(R Z1147 u94 94)⟩,⟨Z2049,(R Z5482 u22 22),Z2049,Z2049⟩,⟨Z2785,Z6212,Z2785,Z2785⟩,⟨Z3756,(R Z7081 u64 64),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,Z7112,(R u1 Z5 1)⟩,⟨(R u87 Z1179 87),(R Z4930 u76 76),(R Z7851 u64 64),(R u87 Z1179 87)⟩,⟨Z2054,(R (R Z5487 u22 22) u127 127),Z2054,Z2054⟩,⟨Z2795,(R Z6234 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4060 u76 76) u84 84),(R Z7340 u16 16),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1381 u28 28),(R Z5037 u76 76),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2234 107),Z5754,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2952,Z6444,Z2952,Z2952⟩⟩,⟨⟨Z463,(R Z4324 u22 22),(R Z7478 u64 64),Z463⟩,⟨(R Z1674 u94 94),Z5280,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R Z2484 u110 110),Z5818,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6723,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4588 u127 127),(R Z7701 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1883,(R Z5383 u84 84),Z1883,Z1883⟩,⟨Z2633,Z5984,Z2633,Z2633⟩,⟨Z3548,Z6869,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R Z7172 u64 64),(R u65 Z32 65)⟩,⟨(R u87 Z1195 87),(R (R (R Z4949 u76 76) u84 84) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2077,(R Z5504 u22 22),Z2077,Z2077⟩,⟨Z2844,Z6300,Z2844,Z2844⟩⟩,⟨⟨(R Z244 u77 77),(R Z4100 u76 76),(R Z7371 u16 16),(R Z244 u77 77)⟩,⟨Z1407,(R (R Z5053 u76 76) u127 127),Z1407,Z1407⟩,⟨(R u43 Z2250 43),Z5770,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3009 43),Z6484,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4360 u22 22) u124 124),Z7540,(R u43 Z530 43)⟩,⟨Z1756,Z5296,Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z5834 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,(R (R Z6770 u16 16) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R Z962 u23 23),(R Z4620 u127 127),(R Z7759 u28 28),(R Z962 u23 23)⟩,⟨(R u109 Z1931 109),(R Z5403 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6028 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3614,Z6893,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R (R Z7297 u16 16) u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4994 u76 76),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5675,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2871,Z6356,Z2871,Z2871⟩⟩,⟨⟨(R Z326 u23 23),Z4228,(R (R Z7391 u16 16) u64 64),(R Z326 u23 23)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z5210 u22 22),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2312 45),(R Z5786 u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3137 109),(R Z6578 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4504 u124 124),Z7619,(R u78 Z708 78)⟩,⟨(R u107 Z1815 107),(R Z5312 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R (R Z5851 u124 124) u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,(R Z6796 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z4662 u124 124),(R (R Z7790 u64 64) u94 94),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1976,(R Z5445 u22 22),Z1976,Z1976⟩,⟨Z2731,Z6096,Z2731,Z2731⟩,⟨Z3654,(R Z6981 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R Z7317 u16 16),(R u65 Z125 65)⟩,⟨(R u90 Z1336 90),(R (R Z5020 u76 76) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2212 43),Z5693,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2888,Z6406,Z2888,Z2888⟩⟩,⟨⟨(R u8 Z366 8),(R Z4274 u84 84),Z7429,(R u8 Z366 8)⟩,⟨(R u87 Z1615 87),Z5253,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5802,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3207 u94 94) u110 110),Z6674,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R Z773 u77 77),Z4564,(R Z7666 u64 64),(R Z773 u77 77)⟩,⟨Z1861,(R Z5357 u84 84),Z1861,Z1861⟩,⟨(R u49 Z2576 49),(R Z5868 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R Z6840 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z1128,Z4704,Z7828,Z1128⟩,⟨Z2020,(R Z5471 u22 22),Z2020,Z2020⟩,⟨Z2773,Z6156,Z2773,Z2773⟩,⟨Z3708,(R Z7035 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R (R Z7136 u28 28) u64 64),(R u1 Z12 1)⟩,⟨(R u87 Z1183 87),(R (R Z4934 u76 76) u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u8 Z2059 8),(R Z5492 u22 22),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2810 u23 23),(R Z6242 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z194,(R (R Z4064 u22 22) u76 76),(R (R Z7352 u16 16) u64 64),Z194⟩,⟨(R Z1385 u28 28),(R (R Z5041 u76 76) u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2238 107),(R Z5758 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2968 u26 26),(R Z6456 u28 28),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4336 u22 22),(R Z7485 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5284 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),(R Z5822 u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3317,Z6736,Z3317,Z3317⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4600,(R (R Z7737 u28 28) u94 94),(R (R Z905 u22 22) u26 26)⟩,⟨Z1887,(R Z5388 u84 84),Z1887,Z1887⟩,⟨Z2642,(R Z5992 u28 28),Z2642,Z2642⟩,⟨Z3559,(R Z6873 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R Z7183 u16 16),(R u1 Z38 1)⟩,⟨(R u87 Z1199 87),(R (R Z4956 u22 22) u76 76),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2083,(R (R Z5508 u22 22) u127 127),Z2083,Z2083⟩,⟨Z2852,(R Z6316 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4112 u76 76) u124 124),(R Z7378 u16 16),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1440 90),(R (R Z5193 u22 22) u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2270 107),Z5774,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6492 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4366 u22 22) u127 127),(R Z7556 u64 64),(R u107 Z556 107)⟩,⟨Z1773,(R Z5300 u124 124),Z1773,Z1773⟩,⟨(R u113 Z2516 113),Z5838,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3388,(R Z6775 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R Z986 u84 84),Z4632,(R (R Z7765 u28 28) u64 64),(R Z986 u84 84)⟩,⟨Z1955,(R (R Z5407 u84 84) u127 127),Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z6044,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3618,(R Z6918 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R Z7303 u16 16),(R u65 Z71 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z4998 u76 76),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5679 u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2875,Z6372,Z2875,Z2875⟩⟩,⟨⟨(R u87 Z343 87),Z4238,(R (R Z7396 u16 16) u64 64),(R u87 Z343 87)⟩,⟨Z1579,(R Z5215 u22 22),Z1579,Z1579⟩,⟨(R u109 Z2323 109),Z5790,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6588 u94 94),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4508,(R Z7632 u64 64),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u107 Z1828 107),(R (R Z5319 u22 22) u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R Z5856 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3439,(R Z6805 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z4676,(R (R Z7795 u64 64) u94 94),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1985,(R Z5449 u22 22),Z1985,Z1985⟩,⟨Z2748,(R Z6108 u16 16),Z2748,Z2748⟩,⟨Z3671,(R (R Z7000 u28 28) u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R Z7326 u16 16),(R u65 Z130 65)⟩,⟨(R u90 Z1343 90),(R Z5024 u76 76),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2221 43),(R Z5697 u127 127),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2892,Z6420,Z2892,Z2892⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4284 u84 84),(R Z7449 u28 28),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5257 u127 127),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2435,(R Z5806 u127 127),Z2435,Z2435⟩,⟨Z3229,Z6684,Z3229,Z3229⟩⟩,⟨⟨(R u78 Z806 78),Z4572,Z7673,(R u78 Z806 78)⟩,⟨Z1866,(R Z5361 u84 84),Z1866,Z1866⟩,⟨(R u49 Z2588 49),(R (R Z5872 u124 124) u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3503,(R Z6844 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z1137,Z4716,Z7834,Z1137⟩,⟨Z2032,(R Z5475 u22 22),Z2032,Z2032⟩,⟨Z2778,Z6182,Z2778,Z2778⟩,⟨Z3716,(R (R Z7058 u16 16) u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R Z7151 u64 64),(R u65 Z22 65)⟩,⟨(R u87 Z1187 87),(R (R Z4940 u76 76) u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2063,(R (R Z5496 u22 22) u124 124),Z2063,Z2063⟩,⟨(R u87 Z2820 87),(R (R Z6256 u16 16) u28 28),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4076 u76 76),(R (R Z7357 u16 16) u28 28),(R u1 Z211 1)⟩,⟨Z1391,(R Z5045 u76 76),Z1391,Z1391⟩,⟨Z2242,Z5762,Z2242,Z2242⟩,⟨(R u90 Z2990 90),Z6466,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4346 u22 22),Z7506,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5288,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z5826,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3322,(R Z6747 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u90 Z926 90),(R Z4610 u124 124),(R Z7750 u28 28),(R u90 Z926 90)⟩,⟨(R u45 Z1892 45),(R Z5392 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2648,Z6006,Z2648,Z2648⟩,⟨Z3575,(R Z6880 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R Z7251 u28 28),(R u1 Z43 1)⟩,⟨Z1219,(R (R Z4960 u22 22) u76 76),Z1219,Z1219⟩,⟨Z2092,Z5666,Z2092,Z2092⟩,⟨(R Z2861 u64 64),Z6330,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4120 u76 76) u127 127),(R Z7383 u16 16),(R u78 Z291 78)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),(R Z5200 u84 84),(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨(R u45 Z2301 45),(R Z5778 u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6542 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4484,(R Z7563 u64 64),(R (R Z586 u16 16) u28 28)⟩,⟨Z1780,(R Z5304 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2520 113),Z5843,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3395,Z6779,Z3395,Z3395⟩⟩,⟨⟨Z995,(R Z4639 u124 124),(R Z7776 u94 94),Z995⟩,⟨Z1964,(R (R Z5411 u84 84) u127 127),Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z6056,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3635,(R Z6927 u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R Z7308 u16 16),(R u1 Z92 1)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5012 u76 76),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2177,Z5683,Z2177,Z2177⟩,⟨Z2879,Z6384,Z2879,Z2879⟩⟩,⟨⟨(R Z348 u72 72),Z4248,Z7405,(R Z348 u72 72)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R (R Z5219 u22 22) u124 124),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 Z2331 45),Z5794,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3178,Z6616,Z3178,Z3178⟩⟩,⟨⟨Z741,(R Z4512 u127 127),(R Z7646 u28 28),Z741⟩,⟨Z1843,(R (R Z5323 u22 22) u84 84),Z1843,Z1843⟩,⟨(R u113 Z2552 113),(R Z5860 u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3464,(R Z6819 u28 28),Z3464,Z3464⟩⟩,⟨⟨(R u93 Z1076 93),Z4688,(R Z7807 u64 64),(R u93 Z1076 93)⟩,⟨(R Z1993 u110 110),(R (R Z5453 u22 22) u127 127),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R Z2759 u22 22),Z6120,(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3677,Z7010,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3882,(R Z7332 u16 16),(R u8 Z152 8)⟩,⟨(R u90 Z1353 90),(R (R Z5028 u76 76) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2225 43),(R Z5701 u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),Z6428,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4294 u84 84),(R Z7457 u94 94),(R (R u8 Z379 8) u16 16)⟩,⟨Z1659,Z5271,Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5810 u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),Z6696,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4576,(R Z7677 u64 64),(R (R Z828 u72 72) u76 76)⟩,⟨Z1874,(R Z5375 u84 84),Z1874,Z1874⟩,⟨(R u113 Z2604 113),Z5964,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3519,(R Z6850 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z1144,(R (R Z4728 u124 124) u127 127),(R Z7839 u64 64),Z1144⟩,⟨Z2046,(R Z5479 u22 22),Z2046,Z2046⟩,⟨Z2782,(R Z6198 u94 94),Z2782,Z2782⟩,⟨Z3733,(R Z7066 u16 16),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,Z7161,(R u65 Z26 65)⟩,⟨(R u87 Z1191 87),(R (R Z4945 u76 76) u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2067 8),(R (R Z5500 u22 22) u124 124),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2834 u127 127),(R (R Z6291 u16 16) u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4088 u76 76),(R (R Z7364 u16 16) u94 94),(R u65 Z227 65)⟩,⟨Z1395,(R Z5049 u76 76),Z1395,Z1395⟩,⟨(R u43 Z2246 43),Z5766,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2999,Z6476,Z2999,Z2999⟩⟩,⟨⟨Z512,(R Z4352 u22 22),(R Z7526 u28 28),Z512⟩,⟨Z1748,Z5292,Z1748,Z1748⟩,⟨(R u113 Z2508 113),Z5830,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3326,(R Z6765 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z936,Z4614,(R Z7755 u28 28),Z936⟩,⟨(R u109 Z1918 109),(R Z5398 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,Z6016,Z2666,Z2666⟩,⟨Z3601,Z6887,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7289 u64 64),(R u65 Z63 65)⟩,⟨(R u87 Z1229 87),(R (R Z4964 u22 22) u76 76),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2099 u72 72),Z5670,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2867,(R Z6346 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z302 8),Z4208,(R (R Z7387 u16 16) u64 64),(R u8 Z302 8)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z5204 u84 84),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 Z2308 45),(R Z5782 u127 127),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3108 45),(R Z6562 u28 28),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4496,(R Z7599 u94 94),(R (R Z590 u16 16) u28 28)⟩,⟨(R u43 Z1789 43),Z5308,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R Z5847 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3415,Z6788,Z3415,Z3415⟩⟩,⟨⟨Z1002,(R Z4646 u127 127),(R Z7784 u94 94),Z1002⟩,⟨Z1968,(R (R Z5415 u84 84) u124 124),Z1968,Z1968⟩,⟨(R u113 Z2718 113),Z6072,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3649,Z6953,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3862,(R Z7313 u16 16),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R Z5016 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2202 u110 110),Z5689,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2883,Z6394,Z2883,Z2883⟩⟩,⟨⟨(R u8 Z359 8),(R Z4265 u84 84),Z7417,(R u8 Z359 8)⟩,⟨(R u87 Z1606 87),Z5249,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2337 45),Z5798,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3185,Z6648,Z3185,Z3185⟩⟩,⟨⟨(R Z749 u16 16),Z4556,(R (R Z7651 u28 28) u64 64),(R Z749 u16 16)⟩,⟨Z1853,(R Z5353 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z5864,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3489,(R Z6828 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z1122,Z4694,(R Z7817 u64 64),Z1122⟩,⟨Z2002,(R Z5467 u22 22),Z2002,Z2002⟩,⟨Z2769,Z6142,Z2769,Z2769⟩,⟨Z3683,Z7024,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3886,(R Z7336 u16 16),(R u8 Z160 8)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5033 u76 76) u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2229 107),(R Z5705 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,Z6436,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R Z4306 u84 84),(R Z7473 u64 64),(R u65 Z440 65)⟩,⟨Z1670,Z5275,Z1670,Z1670⟩,⟨Z2480,(R Z5814 u124 124),Z2480,Z2480⟩,⟨Z3306,Z6713,Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4584,Z7682,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1878,(R (R Z5379 u84 84) u124 124),Z1878,Z1878⟩,⟨(R u113 Z2616 113),Z5976,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3525,(R Z6862 u64 64),Z3525,Z3525⟩⟩,⟨⟨(R u87 Z1175 87),(R Z4925 u76 76),(R Z7845 u64 64),(R u87 Z1175 87)⟩,⟨Z2050,(R Z5483 u22 22),Z2050,Z2050⟩,⟨Z2786,Z6214,Z2786,Z2786⟩,⟨Z3758,Z7089,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7117 u64 64),(R u1 Z7 1)⟩,⟨(R u87 Z1180 87),(R Z4931 u76 76),(R Z7852 u64 64),(R u87 Z1180 87)⟩,⟨(R u8 Z2056 8),(R Z5488 u22 22),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2801,(R Z6236 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4061 u22 22) u76 76),(R Z7341 u16 16),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1382 u28 28),(R Z5038 u76 76),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2235 107),Z5755,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2957,(R Z6446 u64 64),Z2957,Z2957⟩⟩,⟨⟨Z474,(R Z4330 u22 22),Z7479,Z474⟩,⟨(R Z1675 u94 94),Z5281,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R Z2485 u110 110),Z5819,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R Z3314 u127 127),Z6725,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z883,Z4592,Z7719,Z883⟩,⟨Z1884,(R Z5384 u84 84),Z1884,Z1884⟩,⟨Z2634,(R Z5989 u28 28),Z2634,Z2634⟩,⟨Z3553,Z6870,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3814,(R Z7174 u16 16),(R u65 Z34 65)⟩,⟨(R u87 Z1196 87),(R (R Z4950 u76 76) u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2078,(R (R Z5505 u22 22) u127 127),Z2078,Z2078⟩,⟨Z2846,Z6302,Z2846,Z2846⟩⟩,⟨⟨Z247,(R Z4104 u76 76),(R Z7373 u16 16),Z247⟩,⟨Z1408,(R (R Z5054 u76 76) u124 124),Z1408,Z1408⟩,⟨(R u43 Z2251 43),(R Z5771 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3018 43),Z6486,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4362 u22 22),(R Z7545 u64 64),(R u43 Z531 43)⟩,⟨Z1768,(R Z5297 u127 127),Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z5835 u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3372,(R Z6772 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u87 Z979 87),Z4626,(R (R Z7762 u28 28) u64 64),(R u87 Z979 87)⟩,⟨Z1939,(R Z5404 u84 84),Z1939,Z1939⟩,⟨(R (R Z2679 u84 84) u124 124),Z6032,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3615,Z6895,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R Z7300 u16 16),(R u65 Z68 65)⟩,⟨Z1254,(R Z4995 u76 76),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5676,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2872,(R Z6364 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u87 Z340 87),Z4232,(R Z7392 u16 16),(R u87 Z340 87)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5212 u22 22),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2319 109),(R (R Z5787 u124 124) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3139 109),(R Z6580 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z4505,(R Z7622 u64 64),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨(R u107 Z1818 107),(R (R Z5315 u22 22) u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R Z5852 u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,Z6800,Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z4664 u124 124),(R Z7791 u94 94),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1979,(R Z5446 u22 22),Z1979,Z1979⟩,⟨Z2734,(R Z6098 u64 64),Z2734,Z2734⟩,⟨Z3656,(R Z6994 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R Z7318 u16 16),(R u65 Z126 65)⟩,⟨(R u90 Z1337 90),(R Z5021 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2213 43),Z5694,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2889,(R Z6410 u28 28),Z2889,Z2889⟩⟩,⟨⟨(R u8 Z369 8),(R Z4276 u84 84),(R Z7433 u64 64),(R u8 Z369 8)⟩,⟨Z1625,Z5254,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5803,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3208 u94 94) u110 110),Z6676,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R Z774 u77 77),Z4566,Z7667,(R Z774 u77 77)⟩,⟨Z1862,(R Z5358 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2578 49),(R Z5869 u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3498,(R Z6841 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z1131,(R Z4705 u127 127),(R Z7829 u64 64),Z1131⟩,⟨Z2021,(R (R Z5472 u22 22) u127 127),Z2021,Z2021⟩,⟨Z2774,Z6160,Z2774,Z2774⟩,⟨Z3712,(R Z7036 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R Z7139 u94 94),(R u1 Z18 1)⟩,⟨(R u87 Z1184 87),(R Z4935 u76 76),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2060,(R (R Z5493 u22 22) u127 127),Z2060,Z2060⟩,⟨Z2816,(R Z6246 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z195 1),(R Z4073 u76 76),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u1 Z195 1)⟩,⟨Z1386,(R Z5042 u76 76),Z1386,Z1386⟩,⟨(R u107 Z2239 107),Z5759,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2971 u26 26),(R Z6458 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4340 u22 22),(R Z7488 u64 64),(R (R Z485 u14 14) u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5285,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2492 49),Z5823,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3318,(R Z6738 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z906 u22 22),Z4604,(R (R Z7739 u28 28) u94 94),(R Z906 u22 22)⟩,⟨Z1888,(R (R Z5389 u84 84) u127 127),Z1888,Z1888⟩,⟨Z2645,(R Z5996 u94 94),Z2645,Z2645⟩,⟨Z3560,Z6874,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R Z7201 u64 64),(R u1 Z40 1)⟩,⟨(R u87 Z1200 87),(R (R Z4957 u22 22) u76 76),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2086,Z5663,Z2086,Z2086⟩,⟨Z2853,Z6320,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z281 78),(R Z4114 u76 76),(R Z7379 u16 16),(R u78 Z281 78)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5196 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u107 Z2273 107),Z5775,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3054,Z6508,Z3054,Z3054⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4368 u22 22) u127 127),Z7557,(R u107 Z557 107)⟩,⟨Z1774,Z5301,Z1774,Z1774⟩,⟨(R u113 Z2517 113),(R Z5840 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,(R Z6776 u16 16),Z3392,Z3392⟩⟩,⟨⟨Z990,Z4636,(R (R Z7767 u28 28) u64 64),Z990⟩,⟨Z1956,(R Z5408 u84 84),Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z6048,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3619,(R Z6920 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3848,(R Z7304 u16 16),Z88⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (R Z4999 u76 76) u124 124),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2155,Z5680,Z2155,Z2155⟩,⟨Z2876,Z6374,Z2876,Z2876⟩⟩,⟨⟨Z344,Z4240,(R (R Z7397 u16 16) u64 64),Z344⟩,⟨Z1582,(R Z5216 u22 22),Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z5791,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R Z6592 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z4509 u127 127),Z7637,(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1837,(R (R Z5320 u22 22) u84 84),Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R Z5857 u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,(R Z6808 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),Z4680,(R (R Z7796 u64 64) u94 94),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1988,(R Z5450 u22 22),Z1988,Z1988⟩,⟨(R Z2756 u22 22),Z6112,(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3672,(R Z7003 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z139,Z3878,(R Z7327 u16 16),Z139⟩,⟨(R u90 Z1347 90),(R Z5025 u76 76),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2222 43),Z5698,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),Z6422,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u8 Z376 8),(R Z4286 u84 84),(R Z7451 u28 28),(R u8 Z376 8)⟩,⟨Z1656,Z5268,Z1656,Z1656⟩,⟨(R Z2456 u64 64),Z5807,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3232 u64 64),(R Z6688 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z807 78),Z4573,Z7674,(R u78 Z807 78)⟩,⟨Z1867,(R (R Z5362 u84 84) u127 127),Z1867,Z1867⟩,⟨(R u49 Z2591 49),Z5956,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3505,(R Z6845 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z1140,(R Z4720 u127 127),(R Z7836 u64 64),Z1140⟩,⟨Z2035,(R Z5476 u22 22),Z2035,Z2035⟩,⟨Z2779,Z6184,Z2779,Z2779⟩,⟨Z3719,(R Z7060 u16 16),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,Z7158,(R u65 Z23 65)⟩,⟨(R u87 Z1188 87),(R (R Z4942 u76 76) u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u8 Z2064 8),(R Z5497 u22 22),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2823 87),(R Z6272 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4081 u76 76),(R (R Z7358 u16 16) u28 28),(R u1 Z213 1)⟩,⟨Z1392,(R (R Z5046 u76 76) u127 127),Z1392,Z1392⟩,⟨(R u43 Z2243 43),Z5763,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2991 90),Z6468,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4348 u22 22),Z7507,(R u78 Z503 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5289 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),(R Z5827 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3323,(R Z6754 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u90 Z927 90),(R Z4611 u124 124),(R Z7752 u28 28),(R u90 Z927 90)⟩,⟨(R u45 Z1898 45),(R (R Z5394 u84 84) u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2650,Z6008,Z2650,Z2650⟩,⟨Z3578,(R Z6883 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7261 u94 94),(R u1 Z44 1)⟩,⟨(R u8 Z1220 8),(R (R Z4961 u22 22) u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2096,Z5667,Z2096,Z2096⟩,⟨(R Z2864 u64 64),Z6332,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4190 u84 84),(R Z7384 u16 16),(R u78 Z293 78)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),(R Z5201 u84 84),(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,⟨(R u45 Z2303 45),Z5779,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6552 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4488,Z7572,(R Z587 u16 16)⟩,⟨Z1781,Z5305,Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R Z5844 u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3397,Z6781,Z3397,Z3397⟩⟩,⟨⟨Z996,(R Z4640 u124 124),(R Z7778 u94 94),Z996⟩,⟨Z1965,(R (R Z5412 u84 84) u124 124),Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R Z6062 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3637,(R (R Z6931 u16 16) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R Z7309 u16 16),(R u1 Z100 1)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5013 u76 76),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2178,(R Z5684 u124 124),Z2178,Z2178⟩,⟨Z2880,Z6386,Z2880,Z2880⟩⟩,⟨⟨(R u8 Z354 8),(R Z4252 u127 127),Z7406,(R u8 Z354 8)⟩,⟨(R u93 Z1601 93),(R Z5220 u22 22),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2332 45),(R Z5795 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3179 u64 64),Z6620,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4553,(R Z7647 u28 28),(R Z746 u16 16)⟩,⟨Z1847,(R (R (R Z5324 u22 22) u84 84) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R (R Z5861 u124 124) u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,Z6822,Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4690 u127 127),(R Z7811 u64 64),(R u93 Z1077 93)⟩,⟨(R Z1994 u110 110),(R Z5464 u22 22),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2760 u22 22),Z6124,(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3679,Z7016,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3883,(R (R Z7333 u16 16) u28 28),(R u8 Z154 8)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5029 u76 76),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2226 107),(R Z5702 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),Z6430,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R Z4300 u84 84),Z7462,Z406⟩,⟨Z1661,Z5272,Z1661,Z1661⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5811 u124 124),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3237,(R Z6698 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4578 u124 124),Z7678,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,(R Z5376 u84 84),Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R Z5966 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3521,(R Z6852 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R Z1145 u94 94),(R Z4732 u127 127),(R Z7841 u64 64),(R Z1145 u94 94)⟩,⟨Z2047,(R (R Z5480 u22 22) u127 127),Z2047,Z2047⟩,⟨Z2783,Z6208,Z2783,Z2783⟩,⟨Z3735,(R (R Z7067 u16 16) u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R Z7162 u64 64),(R u65 Z27 65)⟩,⟨(R u87 Z1192 87),(R (R Z4946 u76 76) u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u8 Z2068 8),(R Z5501 u22 22),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2840,(R (R Z6292 u16 16) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z232 65),(R Z4092 u76 76),(R (R Z7365 u16 16) u94 94),(R u65 Z232 65)⟩,⟨Z1397,(R (R Z5050 u76 76) u127 127),Z1397,Z1397⟩,⟨(R u43 Z2247 43),(R Z5767 u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3002 43),Z6478,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4354 u22 22),(R (R Z7530 u28 28) u64 64),(R u43 Z519 43)⟩,⟨Z1749,Z5293,Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R Z5831 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R Z6766 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R Z957 u23 23),Z4615,(R Z7756 u28 28),(R Z957 u23 23)⟩,⟨(R u109 Z1924 109),(R (R Z5400 u84 84) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2675 u124 124),Z6020,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3602,Z6888,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7292 u64 64),(R u65 Z64 65)⟩,⟨(R u87 Z1231 87),(R (R (R Z4965 u22 22) u76 76) u127 127),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R Z2100 u72 72),(R Z5671 u127 127),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2868,(R Z6348 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u8 Z305 8),Z4216,(R Z7388 u16 16),(R u8 Z305 8)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R Z5205 u84 84) u124 124),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2309 45),(R Z5783 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3111 45),(R (R Z6566 u28 28) u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4498,(R Z7601 u94 94),(R (R Z591 u16 16) u28 28)⟩,⟨(R u43 Z1801 43),(R Z5309 u127 127),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2525 49),Z5848,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,Z6790,Z3417,Z3417⟩⟩,⟨⟨Z1005,(R Z4648 u127 127),(R (R Z7786 u64 64) u94 94),Z1005⟩,⟨Z1969,(R (R (R Z5416 u84 84) u124 124) u127 127),Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z6076,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3651,Z6965,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R Z7314 u16 16),(R u65 Z116 65)⟩,⟨Z1296,(R Z5017 u76 76),Z1296,Z1296⟩,⟨(R Z2203 u110 110),(R Z5690 u124 124),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2884,(R Z6400 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u8 Z360 8),(R Z4266 u84 84),(R Z7422 u64 64),(R u8 Z360 8)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z5250,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5799 u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3186,Z6664,Z3186,Z3186⟩⟩,⟨⟨Z755,Z4558,(R Z7654 u94 94),Z755⟩,⟨Z1856,(R Z5354 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R Z5865 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3491,(R Z6829 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z1124,Z4696,Z7819,Z1124⟩,⟨Z2006,(R Z5468 u22 22),Z2006,Z2006⟩,⟨Z2770,Z6146,Z2770,Z2770⟩,⟨Z3684,(R Z7026 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z161,Z3966,(R Z7337 u16 16),Z161⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5034 u76 76),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z5706 u124 124) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,Z6438,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R Z4308 u84 84),Z7474,(R u65 Z446 65)⟩,⟨Z1671,(R Z5276 u127 127),Z1671,Z1671⟩,⟨Z2481,(R (R Z5815 u124 124) u127 127),Z2481,Z2481⟩,⟨Z3310,(R Z6715 u16 16),Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4585 u127 127),(R Z7684 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,(R Z5380 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z5978,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3545,Z6863,Z3545,Z3545⟩⟩,⟨⟨(R u87 Z1176 87),(R Z4927 u76 76),(R Z7847 u64 64),(R u87 Z1176 87)⟩,⟨Z2051,(R Z5484 u22 22),Z2051,Z2051⟩,⟨Z2787,Z6216,Z2787,Z2787⟩,⟨Z3759,Z7101,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38733 ok38733)
