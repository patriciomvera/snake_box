import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s31558 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3514795) (lf 1071938082556919828) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 7379481334988652527632) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 8855256902879259574312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 129753177489446) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113809185431691) (lf 734172511369134104) (lf 127551268519962) (lf 113809185431691)) (node (lf 12685058197) (lf 7600878297068635340824) (lf 12685058197) (lf 12685058197)) (node (lf 14027432137) (lf 9298059828740921819182) (lf 14027432137) (lf 14027432137)) (node (lf 16980287669) (lf 8559928836122088685576) (lf 16980287669) (lf 16980287669))) (node (node (lf 100615582834835) (lf 1144006675268616232) (lf 127551268519986) (lf 100615582834835)) (node (lf 12685058221) (lf 6862999529118679597084) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 9298239987019668127816) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 7453124193896525578252) (lf 2105599) (lf 2105599))) (node (node (lf 855771900802154638) (lf 1117002669690388552) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 47834058006599) (lf 6862972508620426952734) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 1157532865769537548) (lf 1056857) (lf 1056857)) (node (lf 3162411) (lf 78068681228302) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4899086345) (lf 3457393) (lf 738672804811276310) (lf 4899086345)) (node (lf 3154436111) (lf 9298059812248247402512) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898132620) (lf 9371873823335123632168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1648379043718479918) (lf 891820489163980868) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 82209907429036952849072140) (lf 1134996726496591896) (lf 8560172045895129923620) (lf 82209907429036952849072140)) (node (lf 12349530262) (lf 7896161310237346398232) (lf 12349530262) (lf 12349530262)) (node (lf 48933972254741) (lf 9372062977818008420398) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798732086666477617206) (lf 675614713446580232) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 84122774184073) (lf 819750800632234030) (lf 1071967769908330570) (lf 84122774184073)) (node (lf 8523341855) (lf 9371783744745506291740) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 9150666037728258162766) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 1062926485121351692) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 1080980469741125716) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 9297978755151535980574) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105553) (lf 1157552657113350158) (lf 2105553) (lf 2105553)) (node (lf 3391803) (lf 882783596853903374) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624254603) (lf 3391869) (lf 8560172038198548529174) (lf 13624254603)) (node (lf 3288719377) (lf 7822122132363240767512) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967695) (lf 6862999537914772619308) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 1157552661139882058) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237139) (lf 1134996726765027356) (lf 129749620244518) (lf 1237139)) (node (lf 12416639129) (lf 7526983236581629083676) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 8855392018564662329398) (lf 1761367) (lf 1761367)) (node (lf 139654890078426) (lf 8560027915313891016712) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 1286173) (lf 954862087988478004) (lf 1286173) (lf 1286173)) (node (lf 401441) (lf 9371873816738053865500) (lf 401441) (lf 401441)) (node (lf 16980353229) (lf 9298276037806919712880) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 76973733101580) (lf 3408153) (lf 3408153))) (node (node (lf 22542605918217) (lf 5829855753602429288464) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 9371846796239801221150) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098088) (lf 1157554856673509398) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457353) (lf 8707745986390446866446) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112711552868493) (lf 756694357259911184) (lf 3355754522) (lf 112711552868493)) (node (lf 16174686377) (lf 6715371531134182948888) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 9371927868729675431980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107185) (lf 6051162634893771505672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136316053) (lf 1134996726899245086) (lf 1071986461069115430) (lf 117110136316053)) (node (lf 12752224443) (lf 9371702679952213475356) (lf 12752224443) (lf 12752224443)) (node (lf 5973401685) (lf 9150566947541339553850) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 74774709944328) (lf 2089087) (lf 2089087))) (node (node (lf 17044242358287) (lf 1135007172595253302) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105521) (lf 6420223629252828135454) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 1157533965012746248) (lf 14967070927) (lf 14967070927)) (node (lf 3440927) (lf 8781713105571002810380) (lf 3440927) (lf 3440927))) (node (node (lf 1044936280432255140) (lf 9297861653864642740240) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 120410416455883) (lf 9150566932148176764958) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 141298250334244) (lf 16040960235) (lf 16040960235)) (node (lf 3424597) (lf 675621310516346900) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 122889) (lf 3178861) (lf 8560172037099036901396) (lf 122889)) (node (lf 130303739076749) (lf 9297942718657935556624) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 7527172394363048755240) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127393965) (lf 17247944742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113810124955787) (lf 783715955561054232) (lf 882795691481808932) (lf 113810124955787)) (node (lf 31339772796967) (lf 9297978751853001097240) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 9371864819434403758126) (lf 14027399313) (lf 14027399313)) (node (lf 16644735156) (lf 666607513386516488) (lf 16644735156) (lf 16644735156))) (node (node (lf 118209782161559) (lf 837764099630121004) (lf 1071964471373447236) (lf 118209782161559)) (node (lf 16980091053) (lf 7896026204447548293148) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 9372081006510169096264) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843072142) (lf 954875282128011340) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 118211393167559) (lf 7895990176750040891422) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 1157554856002420748) (lf 1827037) (lf 1827037)) (node (lf 3309867) (lf 1071934784021938190) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 82466727837718) (lf 40134926016521)) (node (lf 91277957943850287122137102) (lf 8855391997673941401616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 9371900844932887904296) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058063) (lf 1157554859760517188) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114908697059469) (lf 774708756574732316) (lf 8707755005684329529380) (lf 114908697059469)) (node (lf 3825655861) (lf 9150666008041444212760) (lf 3825655861) (lf 3825655861)) (node (lf 1531274456545656852) (lf 8043618184630142189620) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 113643749955258445145505848) (lf 7453160220494521352200) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101715094446217) (lf 927837191689322542) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 9150485866255372320796) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 9298122900026426048596) (lf 8389369941) (lf 8389369941)) (node (lf 3326221) (lf 7231862344203410636812) (lf 3326221) (lf 3326221))) (node (node (lf 160532187643941) (lf 981902377450422358) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135164195684672269221896) (lf 7600896314765679738910) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 1157555955648282638) (lf 1892515) (lf 1892515)) (node (lf 3440961) (lf 1062927584633077774) (lf 3440961) (lf 3440961)))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 8781541974282720559126) (lf 24740957921293)) (node (lf 7583703085) (lf 6198817661073102192664) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491851) (lf 8043618180232095678508) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 141300801126474) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801155093) (lf 783715955963707422) (lf 1062957271447273510) (lf 46732801155093)) (node (lf 16711622837) (lf 8043492070646436053020) (lf 16711622837) (lf 16711622837)) (node (lf 65426780905495) (lf 9150548930943806783542) (lf 65426780905495) (lf 65426780905495)) (node (lf 138554170359994) (lf 882780298319020040) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 33537051025421) (lf 1116991674574110772) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 9298113862040845713436) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 88520216551438) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 1044912086343630860) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241161) (lf 7600743184681767469072) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 9298077834343338311710) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 82472030093334) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195211) (lf 8707754993589701623822) (lf 3195211) (lf 3195211)))) (node (node (node (lf 918828891648401546) (lf 819744752043212816) (lf 7919157274) (lf 918828891648401546)) (node (lf 3959873587) (lf 8855193843688383250456) (lf 3959873587) (lf 3959873587)) (node (lf 7583965263) (lf 9372080991117006307372) (lf 7583965263) (lf 7583965263)) (node (lf 132507057856689) (lf 7305541231908302716936) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954862087250813074) (lf 810740302842593320) (lf 909834881834975282) (lf 954862087250813074)) (node (lf 4094124061) (lf 7600833263271384809500) (lf 4094124061) (lf 4094124061)) (node (lf 5973385289) (lf 8855355999663247949896) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893308837950) (lf 891787500929466376) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52228882915343) (lf 927843788759089210) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412161093) (lf 7600815249972386922526) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 1157554855733985288) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 7305577264003856629774) (lf 3195173) (lf 3195173))) (node (node (lf 8560118009301034107016) (lf 7379409277394614468624) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 129206375243915) (lf 9298239963929923944478) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943819) (lf 1157552658589745188) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 7453160227091591118868) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 188431) (lf 3342701) (lf 891794097999233044) (lf 188431)) (node (lf 1062946280693858444) (lf 9297978747454954586128) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 8855337967672552390696) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930401964) (lf 127554154201138) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 927837190414786698) (lf 900809545872900120) (lf 1071946878649942052) (lf 927837190414786698)) (node (lf 30239992635415) (lf 7896107267041817853976) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150803) (lf 7896161322331974303790) (lf 14430150803) (lf 14430150803)) (node (lf 8121147447) (lf 7231790284410349322248) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870386017198226) (lf 954857689941966892) (lf 8781695123058330501190) (lf 963870386017198226)) (node (lf 4228341807) (lf 9371765730346996776988) (lf 4228341807) (lf 4228341807)) (node (lf 14832853195) (lf 9372026965513663807564) (lf 14832853195) (lf 14832853195)) (node (lf 3318163) (lf 8781316788803793485836) (lf 3318163) (lf 3318163))) (node (node (lf 270361) (lf 1135019267223158860) (lf 270361) (lf 270361)) (node (lf 117661570236615) (lf 6862999530218191224862) (lf 117661570236615) (lf 117661570236615)) (node (lf 1826977) (lf 738678859104550926) (lf 1826977) (lf 1826977)) (node (lf 3359023) (lf 7231862345302922264590) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110512261177481) (lf 3424633) (lf 882787994900512790) (lf 110512261177481)) (node (lf 130854635831471) (lf 9298239956233342550032) (lf 130854635831471) (lf 130854635831471)) (node (lf 61028197523471) (lf 9298239969427482083368) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191861423) (lf 141300398473284) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 114908697043081) (lf 837759151358033948) (lf 8781695104366632828964) (lf 114908697043081)) (node (lf 3825639449) (lf 9372062965723380514840) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 8043618185729653817398) (lf 14832804037) (lf 14832804037)) (node (lf 16711884985) (lf 882780298318921736) (lf 16711884985) (lf 16711884985))) (node (node (lf 7969822190145161560200) (lf 1116988376039227438) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819226783) (lf 8855355975473992138780) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 9372081013107238862932) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 8707601870102859120652) (lf 3457297) (lf 3457297))) (node (node (lf 98967322140834) (lf 1144031964036055126) (lf 98967322140834) (lf 98967322140834)) (node (lf 128106595147973) (lf 9150422816960100646942) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1157552657516003348) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 891790796242960398) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1207006484530069517) (lf 3408255) (lf 1044917584841736214) (lf 1207006484530069517)) (node (lf 11879702701) (lf 7379409281792660979736) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 9371846803936382615596) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722695761) (lf 127554154315880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243039680132513813) (lf 900809546275553310) (lf 1062958370958917670) (lf 1243039680132513813)) (node (lf 9150418326558640242840) (lf 9371657643955939688476) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384967) (lf 9372026953419035902006) (lf 14564384967) (lf 14564384967)) (node (lf 1711438235534458940) (lf 1062924286098194440) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 85837127663781805736280076) (lf 900819991971561526) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 9371909845535072895004) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 725157614459142152) (lf 6376054863) (lf 6376054863)) (node (lf 3326235) (lf 882782500697964556) (lf 3326235) (lf 3326235))) (node (node (lf 89464347826477860678582280) (lf 5829873768000938803216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262138234951729288) (lf 7896161313535881281566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 107762944606234) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342667) (lf 8781559984283183562766) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2080514063) (lf 927831143100301328) (lf 127550328553498) (lf 2080514063)) (node (lf 33538661834789) (lf 7600842268271616311320) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 7896026214343152943150) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107210014896) (lf 8781280757807751200776) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080579607) (lf 918826693899681832) (lf 1044943972181000242) (lf 2080579607)) (node (lf 8389107765) (lf 6862972507520915324956) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 8855365006862502707272) (lf 5973286937) (lf 5973286937)) (node (lf 17114718399) (lf 8707908112678497615880) (lf 17114718399) (lf 17114718399))) (node (node (lf 52231030431759) (lf 1080966176089964602) (lf 52231030431759) (lf 52231030431759)) (node (lf 178126521434181) (lf 8855193846986918133790) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587295) (lf 725157614727577612) (lf 17114587295) (lf 17114587295)) (node (lf 3326245) (lf 6051207674188580175886) (lf 3326245) (lf 3326245))) (node (node (lf 19998916654) (lf 6420223621556246741008) (lf 19998916654) (lf 19998916654)) (node (lf 1053962173263995018) (lf 6715398561528040243240) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 68727060930605) (lf 10804936742) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162463) (lf 738671705299648532) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 581655) (lf 3342703) (lf 82466727739414) (lf 581655)) (node (lf 1433647) (lf 7822320286348798918672) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 7822347321140702724136) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574767) (lf 141303216980018) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9346855575561) (lf 963859940656201752) (lf 909817289648783396) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 7896134288639582126104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14363033746) (lf 9150666020136072118318) (lf 14363033746) (lf 14363033746)) (node (lf 8523800663) (lf 8781316786604770230280) (lf 8523800663) (lf 8523800663))) (node (node (lf 13745439023113) (lf 1116987276527599660) (lf 1071965570885075014) (lf 13745439023113)) (node (lf 4228309023) (lf 8043618171436002656284) (lf 4228309023) (lf 4228309023)) (node (lf 1827035) (lf 7896161339924160348238) (lf 1827035) (lf 1827035)) (node (lf 3482023) (lf 675616917838544908) (lf 3482023) (lf 3482023))) (node (node (lf 1319065) (lf 1117005968225271886) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 7600878300367170224158) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 882794047180668942) (lf 1810593) (lf 1810593)) (node (lf 3359031) (lf 8707601871202370748430) (lf 3359031) (lf 3359031)))) (node (node (node (lf 109962438246537) (lf 3539321) (lf 1062931982679687190) (lf 109962438246537)) (node (lf 130854635823246) (lf 5829873772398985314328) (lf 130854635823246) (lf 130854635823246)) (node (lf 131405666967755) (lf 7600842279266732589100) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 1157554859894734918) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7674638256168252850312) (lf 954852741669879836) (lf 107756703334438) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 6641539521041959993372) (lf 8120639513) (lf 8120639513)) (node (lf 14295802005) (lf 7822347328837284118582) (lf 14295802005) (lf 14295802005)) (node (lf 17114833083) (lf 738665108229881864) (lf 17114833083) (lf 17114833083))) (node (node (lf 50031738740763) (lf 837768497676632116) (lf 50031738740763) (lf 50031738740763)) (node (lf 516129) (lf 7896134290838605381660) (lf 516129) (lf 516129)) (node (lf 14832853149) (lf 9298276023513268551766) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 882782497342275596) (lf 3227925) (lf 3227925))) (node (node (lf 3691372583) (lf 1144046257687216240) (lf 3691372583) (lf 3691372583)) (node (lf 128107668906183) (lf 7896107270340352737310) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 88520752775190) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293509) (lf 1071934784022134798) (lf 3293509) (lf 3293509)))) (node (node (node (lf 95118293049483) (lf 3539327) (lf 90163309215770) (lf 95118293049483)) (node (lf 11879686313) (lf 8855148807692109463576) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 7822347323339725979692) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 130852689199214) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117108525670547) (lf 963859941058854942) (lf 111058593857574) (lf 117108525670547)) (node (lf 4228341811) (lf 7822176177757792567324) (lf 4228341811) (lf 4228341811)) (node (lf 14967038103) (lf 8855355991966666555450) (lf 14967038103) (lf 14967038103)) (node (lf 2072813) (lf 891787497708077064) (lf 2072813) (lf 2072813))) (node (node (lf 990895282853224596) (lf 963870386754863158) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1515697) (lf 9371927859933582409756) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 74775448043528) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 891789699952721932) (lf 3490077) (lf 3490077))) (node (node (lf 128105521160357) (lf 7600761199080276983824) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033081294923) (lf 8855401012569777553438) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465768) (lf 141303216979994) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359055) (lf 1044913186795225102) (lf 3359055) (lf 3359055)))) (node (node (node (lf 43433863553039) (lf 1080953530431176720) (lf 891820483057057818) (lf 43433863553039)) (node (lf 11363464596172608667668) (lf 9297942723055982067736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027448525) (lf 8043618181331607306286) (lf 14027448525) (lf 14027448525)) (node (lf 974899) (lf 6051171642093026263048) (lf 974899) (lf 974899))) (node (node (lf 3691241495) (lf 981877088682983464) (lf 1044946171204288562) (lf 3691241495)) (node (lf 12685107381) (lf 8043564128240474112028) (lf 12685107381) (lf 12685107381)) (node (lf 16711885015) (lf 9298113886230101524552) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 6051171644292049518604) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550798350) (lf 927851485340483656) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13691846853) (lf 7527046288075924013086) (lf 13691846853) (lf 13691846853)) (node (lf 1056863) (lf 141296639623180) (lf 1056863) (lf 1056863)) (node (lf 3424553) (lf 7453160223793056235534) (lf 3424553) (lf 3424553))) (node (node (lf 3020201997) (lf 8855193839290336739344) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 9371729708147047514152) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441600868396) (lf 108862456250406) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3408225) (lf 81367216209940) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1335435) (lf 3539297) (lf 81371779612692) (lf 1335435)) (node (lf 130304007577765) (lf 7600842263873569800208) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 9297978760649094119464) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091597) (lf 141303082745894) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96217938927759) (lf 734173610880778264) (lf 129750291808282) (lf 96217938927759)) (node (lf 12148056213) (lf 7896026202248525037592) (lf 12148056213) (lf 12148056213)) (node (lf 16174948557) (lf 8855355985369596788782) (lf 16174948557) (lf 16174948557)) (node (lf 16913465556) (lf 8707502788712033533960) (lf 16913465556) (lf 16913465556))) (node (node (lf 118207768879251) (lf 783720904101576748) (lf 8560181070686570725444) (lf 118207768879251)) (node (lf 12685058205) (lf 8043591149838238384156) (lf 12685058205) (lf 12685058205)) (node (lf 16711885001) (lf 9372026963314640552008) (lf 16711885001) (lf 16711885001)) (node (lf 2105597) (lf 8707502790911056789516) (lf 2105597) (lf 2105597))) (node (node (lf 999887088878010510) (lf 1135017068199903304) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 5302198343) (lf 7379481342685233922078) (lf 5302198343) (lf 5302198343)) (node (lf 729121) (lf 891801246301208588) (lf 729121) (lf 729121)) (node (lf 3195179) (lf 882783596853805070) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4899151881) (lf 3482023) (lf 738672805616582678) (lf 4899151881)) (node (lf 7449468967) (lf 9371864802941729341456) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 7896161319033439420456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090831) (lf 1157533969039278148) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 82209907429036952849072136) (lf 1144003925751349272) (lf 8707745998485074772004) (lf 82209907429036952849072136)) (node (lf 104465954168982) (lf 8855401009271242670104) (lf 104465954168982) (lf 104465954168982)) (node (lf 51132995510293) (lf 9372080992216517935150) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 675614714251886600) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 837765199141748782) (lf 1062977063327989864) (lf 101715094462613)) (node (lf 12819325111) (lf 7896107269240841109532) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 9298239990318203011150) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 76973733003276) (lf 3244301) (lf 3244301))) (node (node (lf 1315079681447624741) (lf 1117009266760155220) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259986953) (lf 9371765731446508404766) (lf 57729259986953) (lf 57729259986953)) (node (lf 1712289) (lf 1157554856136638478) (lf 1712289) (lf 1712289)) (node (lf 3350935) (lf 891790796242862094) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624270987) (lf 3416479) (lf 8707745990788493377558) (lf 13624270987)) (node (lf 7583703087) (lf 7895909108658213191704) (lf 7583703087) (lf 7583703087)) (node (lf 122609439695047) (lf 7527091331768779194412) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017710) (lf 1157554860163170378) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 1144003926019784732) (lf 130849266090022) (lf 1220629)) (node (lf 16711622839) (lf 7600770212876601507868) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 9298113876334496874550) (lf 48934106488855) (lf 48934106488855)) (node (lf 139654890078394) (lf 8781388844198808289288) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 15944730714125) (lf 963869287243235380) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056817) (lf 7896161312436369653788) (lf 1056817) (lf 1056817)) (node (lf 14832738461) (lf 9372063014101892137072) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 882782497342373900) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241189) (lf 6420151563962208682000) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 8043699237328807100446) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621357445551554600) (lf 1071945232067444758) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490121) (lf 8781532962685419290638) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552966797) (lf 774708755769425936) (lf 107756703236122) (lf 112711552966797)) (node (lf 16174686353) (lf 7600815246673852039192) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 9150666019036560490540) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 630578717172793352) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136348821) (lf 1144003926154002462) (lf 129750291808294) (lf 117110136348821)) (node (lf 1548349) (lf 6420241642551826022428) (lf 1548349) (lf 1548349)) (node (lf 5973401673) (lf 9298140900131284402234) (lf 5973401673) (lf 5973401673)) (node (lf 69826975227999) (lf 8560172030501967134728) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 34636696870935) (lf 1144014371850010678) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105505) (lf 6715371534432717832222) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 909815644542287880) (lf 17114587355) (lf 17114587355)) (node (lf 3490079) (lf 1062926485793112076) (lf 3490079) (lf 3490079))) (node (node (lf 1044931881915941000) (lf 9371648630159615164432) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 129206509478091) (lf 9298140884738121613342) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941739) (lf 891802896977936420) (lf 1941739) (lf 1941739)) (node (lf 3473749) (lf 675621311321653268) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 188425) (lf 3195245) (lf 8781532965983954173972) (lf 188425)) (node (lf 130304812884109) (lf 9371729694952907980816) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 7600959370658021179432) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399416012) (lf 107762944606258) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 113811198828687) (lf 810737553325326360) (lf 909817289648685092) (lf 113811198828687)) (node (lf 31339772796951) (lf 9371765728147973521432) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948497) (lf 7822347324439237607470) (lf 16174948497) (lf 16174948497)) (node (lf 16913170612) (lf 6051198663690790535176) (lf 16913170612) (lf 16913170612))) (node (node (lf 118209782210711) (lf 900814494413422636) (lf 8707773038774536716358) (lf 118209782210711)) (node (lf 16980091037) (lf 8043600157037493141532) (lf 16980091037) (lf 16980091037)) (node (lf 51133398212635) (lf 9150512914241415659596) (lf 51133398212635) (lf 51133398212635)) (node (lf 3219847) (lf 7305577262904345001996) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 981896879892283468) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 8043564129339985739806) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827033) (lf 1071945231396356108) (lf 1827033) (lf 1827033)) (node (lf 3326251) (lf 78073244631054) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926082057) (lf 3342711) (lf 891795194289373206) (lf 40134926082057)) (node (lf 131403519221903) (lf 9298113855443775946768) (lf 131403519221903) (lf 131403519221903)) (node (lf 43435743043599) (lf 8855401018067335692328) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058031) (lf 1157555959272161348) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 97316511015049) (lf 783715955829489692) (lf 891802894092255268) (lf 97316511015049)) (node (lf 3825655849) (lf 9298239960631389061144) (lf 3825655849) (lf 3825655849)) (node (lf 12544200349672429617172) (lf 9371864822732938641460) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 13872528070709319761976) (lf 8559964864919107715080) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 6789122479188201341064) (lf 954858789453594670) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819292335) (lf 9298059818845317169180) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 9371909876321398472788) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 7305649320498383061004) (lf 3375377) (lf 3375377))) (node (node (lf 160532187676709) (lf 1080981569252753494) (lf 160532187676709) (lf 160532187676709)) (node (lf 99135754527527676485877768) (lf 7822257243650597011486) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925283) (lf 141296774594574) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 1071934784022036494) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42333143965709) (lf 3539325) (lf 891795197510860822) (lf 42333143965709)) (node (lf 3288670225) (lf 6420178589958019465240) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 7527172396562072010796) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372022478413690945710) (lf 1157554862176436328) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801187861) (lf 810737553727979550) (lf 1071964470836232230) (lf 46732801187861)) (node (lf 12416524441) (lf 8855148809891132719132) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822150) (lf 9371909859828724056118) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139653681987770) (lf 891787497707978760) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 51129237069837) (lf 1135006073083625524) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 8043744272225569259548) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 88520619204628) (lf 6376087631) (lf 6376087631)) (node (lf 3162395) (lf 1062926485121548300) (lf 3162395) (lf 3162395))) (node (node (lf 26940786647049) (lf 7822104113566684741648) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 9371864810638310735902) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 141297311465494) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244363) (lf 8781541969884674048014) (lf 3244363) (lf 3244363)))) (node (node (node (lf 918828892453707914) (lf 837759150552727568) (lf 107756703334426) (lf 918828892453707914)) (node (lf 1378133375436881971) (lf 9297915701458217795608) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465169) (lf 7379517380278345973806) (lf 5436465169) (lf 5436465169)) (node (lf 132507057660081) (lf 7453115184498247565320) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 954862087519248530) (lf 819747502097350696) (lf 1044942872669356082) (lf 954862087519248530)) (node (lf 8389107771) (lf 7895981168451274506268) (lf 8389107771) (lf 8389107771)) (node (lf 8120901717) (lf 9150503904843137646664) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002892771967038) (lf 8560199052099731406856) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 52231030431771) (lf 954865386523361338) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463857270853) (lf 7822176178857304195102) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 1071945231127920648) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 8781316789903305113614) (lf 3227941) (lf 3227941))) (node (node (lf 3959808045) (lf 7600770206279531741200) (lf 3959808045) (lf 3959808045)) (node (lf 1053962173398221003) (lf 9372026940224896368670) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925323) (lf 1062939679260966945) (lf 1925323) (lf 1925323)) (node (lf 3424599) (lf 8559964871516177481748) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 319503) (lf 3211631) (lf 909808496508747796) (lf 319503)) (node (lf 1062952877965025420) (lf 9371765723749927010320) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323533) (lf 9298059825442386935848) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399170220) (lf 141302814277682) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 927837191354318991) (lf 918823944382414872) (lf 90167872634916) (lf 927837191354318991)) (node (lf 65424633258023) (lf 8855337958876459368472) (lf 65424633258023) (lf 65424633258023)) (node (lf 14698586259) (lf 8855392014166615818286) (lf 14698586259) (lf 14698586259)) (node (lf 69827109511255) (lf 7453151213295266594824) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386419859607) (lf 963864889196724268) (lf 1044943973120802886) (lf 963870386419859607)) (node (lf 4228341791) (lf 7379535384781250838556) (lf 4228341791) (lf 4228341791)) (node (lf 1810651) (lf 9298276018015710412876) (lf 1810651) (lf 1810651)) (node (lf 3350935) (lf 666609718583787532) (lf 3350935) (lf 3350935))) (node (node (lf 270353) (lf 1144026466477916236) (lf 270353) (lf 270353)) (node (lf 126457663258823) (lf 7896017198347805163550) (lf 126457663258823) (lf 126457663258823)) (node (lf 1810649) (lf 88520215805966) (lf 1810649) (lf 1810649)) (node (lf 3277107) (lf 7305649321597894688782) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 891795194289471510) (lf 110512261243017)) (node (lf 130853696299150) (lf 9372026932528314974224) (lf 130853696299150) (lf 130853696299150)) (node (lf 100949364644900102929465358) (lf 9372026945722454507560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485263) (lf 909835987185123398) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114910844559497) (lf 900809546141335580) (lf 1044925281423130660) (lf 114910844559497)) (node (lf 8120639541) (lf 9372080980121890029592) (lf 8120639541) (lf 8120639541)) (node (lf 1810645) (lf 7896107283534492270646) (lf 1810645) (lf 1810645)) (node (lf 1153058409375531192) (lf 1044909887320178696) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 32437673631771) (lf 1135002774548742190) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 9298077833243826683932) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 9150666042126304673878) (lf 14832853205) (lf 14832853205)) (node (lf 3490065) (lf 8781388846397831544844) (lf 3490065) (lf 3490065))) (node (node (lf 98967590576290) (lf 1080983768276009050) (lf 98967590576290) (lf 98967590576290)) (node (lf 110514274869385) (lf 9297996769550045495326) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1157554856539291668) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 909805195020877838) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1207006484530167821) (lf 3441023) (lf 1062931983351250966) (lf 1207006484530167821)) (node (lf 11879702697) (lf 7600770210677578252312) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 8855355984270085161004) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722695729) (lf 141302814392424) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516071190675) (lf 918823944785068062) (lf 1071965570347876390) (lf 99516071190675)) (node (lf 1531963) (lf 6715371533333206204444) (lf 1531963) (lf 1531963)) (node (lf 14564384919) (lf 9372062982216054931510) (lf 14564384919) (lf 14564384919)) (node (lf 1711438235534327868) (lf 1071931485487153160) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 85837127663781805736230924) (lf 918834390481076278) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 8855419025868775440412) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 666607520298729480) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 8560181039900245147660) (lf 3391773) (lf 3391773))) (node (node (lf 89464347826477860678565896) (lf 6198808649475800924176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443769480) (lf 8043735266125826129950) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 141300532297754) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391821) (lf 909805197973864462) (lf 3391821) (lf 3391821)))) (node (node (node (lf 3154255887) (lf 954852740864573456) (lf 129749620244506) (lf 3154255887)) (node (lf 29140480991253) (lf 7822203197156533583896) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965257) (lf 8855256906177794457646) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464107209818288) (lf 630578722541502472) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 30238650343447) (lf 927833893154439208) (lf 1062958370958917682) (lf 30238650343447)) (node (lf 4094009373) (lf 7600842270470639566876) (lf 4094009373) (lf 4094009373)) (node (lf 8120901657) (lf 9298086864632337252424) (lf 8120901657) (lf 8120901657)) (node (lf 17114587327) (lf 8781695088973470040072) (lf 17114587327) (lf 17114587327))) (node (node (lf 86440483642843358226989070) (lf 1135009371618508858) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 178126521466949) (lf 9297915704756752678942) (lf 178126521466949) (lf 178126521466949)) (node (lf 778333) (lf 1157503178955145228) (lf 778333) (lf 778333)) (node (lf 3227943) (lf 675618011981463566) (lf 3227943) (lf 3227943))) (node (node (lf 1417261) (lf 7379454313390888255504) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212746) (lf 7379481348182792060968) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129722466349) (lf 17247387686) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293535) (lf 7231862348601457147924) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 581671) (lf 3375473) (lf 882787994900316182) (lf 581671)) (node (lf 3288719399) (lf 7896107262643771342864) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132676) (lf 7896134297435675148328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 7919255585) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898509) (lf 981874339165716504) (lf 1044925280483164196) (lf 44531361898509)) (node (lf 104465954168982) (lf 8855364980474223640600) (lf 104465954168982) (lf 104465954168982)) (node (lf 14631469202) (lf 9298239972726016966702) (lf 14631469202) (lf 14631469202)) (node (lf 8523800631) (lf 666607519560531976) (lf 8523800631) (lf 8523800631))) (node (node (lf 84628054252200188107210772) (lf 1135001675037114412) (lf 8781695125257353756746) (lf 84628054252200188107210772)) (node (lf 8523341879) (lf 8855274910680699322396) (lf 8523341879) (lf 8523341879)) (node (lf 14967070923) (lf 8855392031758801862734) (lf 14967070923) (lf 14967070923)) (node (lf 3514795) (lf 738667307118837772) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 1135020366734786638) (lf 1319057) (lf 1319057)) (node (lf 44535120453701) (lf 7822239229252087496734) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777873) (lf 891801246435426318) (lf 1777873) (lf 1777873)) (node (lf 3522871) (lf 8781388847497343172622) (lf 3522871) (lf 3522871)))) (node (node (node (lf 109962438312073) (lf 3187075) (lf 1071939182068645910) (lf 109962438312073)) (node (lf 1450033) (lf 6715317487938654404632) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 8043564137036567134252) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452463) (lf 1071965573770756166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7674638256168252833928) (lf 963859940924637212) (lf 108856349179942) (lf 7674638256168252833928)) (node (lf 94300641405253634983526424) (lf 6715326497336932417564) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1745045) (lf 9298086854736732602422) (lf 1745045) (lf 1745045)) (node (lf 16980336827) (lf 738665109035188232) (lf 16980336827) (lf 16980336827))) (node (node (lf 1270064574955225115) (lf 900818892459933748) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 499761) (lf 8043708243428550230044) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 9372081014206750490710) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 1044912086343532556) (lf 3277077) (lf 3277077))) (node (node (lf 1324087980348211239) (lf 1144050655733727352) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502125705) (lf 8043681222930297585694) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642281) (lf 141297310908438) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 78073244827662) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112711552835723) (lf 734170311808974864) (lf 891802890870751258) (lf 112711552835723)) (node (lf 11879686289) (lf 9297870665461944008728) (lf 11879686289) (lf 11879686289)) (node (lf 8781587041621250719886) (lf 9371873825534146887724) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279994892218925104) (lf 141303217045614) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117110136283283) (lf 981874339568369694) (lf 1062977062656868390) (lf 117110136283283)) (node (lf 4228341787) (lf 7895963154052764991516) (lf 4228341787) (lf 4228341787)) (node (lf 14430036119) (lf 9298077849736501100602) (lf 14430036119) (lf 14430036119)) (node (lf 2072797) (lf 909801896485994504) (lf 2072797) (lf 2072797))) (node (node (lf 990895282853224588) (lf 981884785264377910) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515681) (lf 9298239962830412316700) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 882794046778015752) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 8707773006888699510796) (lf 3522845) (lf 3522845))) (node (node (lf 128104447385737) (lf 7822122127965194256400) (lf 128104447385737) (lf 128104447385737)) (node (lf 181424653697099) (lf 9298122870339612098590) (lf 181424653697099) (lf 181424653697099)) (node (lf 1080992019110232232) (lf 10805493786) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457359) (lf 8781713106670514438158) (lf 3457359) (lf 3457359)))) (node (node (node (lf 3154370575) (lf 1116982327450206224) (lf 1062958370958917658) (lf 3154370575)) (node (lf 12416622757) (lf 6715425574329711493144) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 7600959373956556062766) (lf 14027448521) (lf 14027448521)) (node (lf 16980582613) (lf 639585916427550728) (lf 16980582613) (lf 16980582613))) (node (node (lf 5838725143) (lf 1080956280485314600) (lf 1071967769371164722) (lf 5838725143)) (node (lf 12685107373) (lf 8855220867485170778140) (lf 12685107373) (lf 12685107373)) (node (lf 14564384921) (lf 8855401035659521736776) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 639588115450806284) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550765582) (lf 963880282359513160) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14228717765) (lf 8043555122140730982430) (lf 14228717765) (lf 14228717765)) (node (lf 778273) (lf 738667307118895116) (lf 778273) (lf 778273)) (node (lf 3457321) (lf 8781325797102559870990) (lf 3457321) (lf 3457321))) (node (node (lf 7315234853) (lf 6862963493724590800912) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710733) (lf 7379517376979811090472) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639371844329504812) (lf 111061479538726) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3440993) (lf 882786895388786708) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1335443) (lf 3211625) (lf 891794094777843732) (lf 1335443)) (node (lf 130304007577741) (lf 7822203192758487072784) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 9371765736944066543656) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 130852689133606) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113810124972175) (lf 756694357796782104) (lf 130849803452442) (lf 113810124972175)) (node (lf 846777897163456660) (lf 8855256894083166552088) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027432081) (lf 9150503890549486485550) (lf 14027432081) (lf 14027432081)) (node (lf 16913465524) (lf 639585921796259848) (lf 16913465524) (lf 16913465524))) (node (node (lf 100615985504407) (lf 810742501865848876) (lf 891820486278299716) (lf 100615985504407)) (node (lf 16980091061) (lf 7527091322972686172188) (lf 16980091061) (lf 16980091061)) (node (lf 14564270233) (lf 9298276015816687157320) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 8781289767206029213708) (lf 2105593) (lf 2105593))) (node (node (lf 999903581619609750) (lf 1144024267454660680) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 5839069255) (lf 7600842271570151194654) (lf 5839069255) (lf 5839069255)) (node (lf 663585) (lf 1157552656979132428) (lf 663585) (lf 663585)) (node (lf 3244331) (lf 891790796242763790) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 8560027923010472411158) (lf 22541666230281)) (node (lf 7449468943) (lf 7822347307946563190800) (lf 7449468943) (lf 7449468943)) (node (lf 8707854109071898083468) (lf 8855392010868080934952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 1157552660737228868) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82209907429036952849055752) (lf 734173611149213724) (lf 882795694837497892) (lf 82209907429036952849055752)) (node (lf 12752183446) (lf 9298122867041077215256) (lf 12752183446) (lf 12752183446)) (node (lf 12544200349672429617172) (lf 7896026217641687826484) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 13872528070710259417176) (lf 7231799291609604079624) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 119307280507029) (lf 900815593925050414) (lf 1071984262582747240) (lf 119307280507029)) (node (lf 12819325103) (lf 8043681221830785957916) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 9372062995410194464846) (lf 6241869853) (lf 6241869853)) (node (lf 3260685) (lf 738667307253137420) (lf 3260685) (lf 3260685))) (node (node (lf 1315079681447624741) (lf 1135023665269669972) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57730333745221) (lf 7379535385880762466334) (lf 57730333745221) (lf 57730333745221)) (node (lf 9445732885817342951584) (lf 1071934784021995534) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375425) (lf 909805195020779534) (lf 3375425) (lf 3375425)))) (node (node (node (lf 111060205011083) (lf 3441021) (lf 882787998256103446) (lf 111060205011083)) (node (lf 3288703017) (lf 8043483061248158040088) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717255) (lf 9371765739143089799212) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 1071967772794011722) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004497941) (lf 756694358199435294) (lf 7919255590) (lf 29139004497941)) (node (lf 12416622761) (lf 7822131141761518780444) (lf 12416622761) (lf 12416622761)) (node (lf 52232641372183) (lf 9371900852629469298742) (lf 52232641372183) (lf 52232641372183)) (node (lf 139654889947322) (lf 738665113598590984) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 33537051025429) (lf 981883685752750132) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788214909369626001440) (lf 8043735265026314502172) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 9372081028500401651824) (lf 16980353181) (lf 16980353181)) (node (lf 3473689) (lf 891789696731332620) (lf 3473689) (lf 3473689))) (node (node (lf 26940786663433) (lf 6715299469142098378768) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 8855355976573503766558) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803303) (lf 82471291199510) (lf 136905372803303) (lf 136905372803303)) (node (lf 3539273) (lf 882783600209592334) (lf 3539273) (lf 3539273)))) (node (node (node (lf 774704907479523466) (lf 783715955024183312) (lf 108856349081626) (lf 774704907479523466)) (node (lf 32439284441139) (lf 7822176175558769311768) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 9372026947921477763116) (lf 5436465229) (lf 5436465229)) (node (lf 132507191877809) (lf 630578717978099720) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810733705035423890) (lf 774711505823563816) (lf 130849803452454) (lf 810733705035423890)) (node (lf 4094124085) (lf 6862963500321660567580) (lf 4094124085) (lf 4094124085)) (node (lf 8120901719) (lf 9371927876426256826426) (lf 8120901719) (lf 8120901719)) (node (lf 14093889002893308969054) (lf 8707745983091911983112) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 52228882915351) (lf 900822190994817082) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 6862945487022662680606) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 1044923633363648520) (lf 14967070879) (lf 14967070879)) (node (lf 3522847) (lf 1071933685047869452) (lf 3522847) (lf 3522847))) (node (node (lf 1044936279962452104) (lf 6198817656675055681552) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 113813212455051) (lf 9371927861033094037534) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726091) (lf 909817295487451172) (lf 15906726091) (lf 15906726091)) (node (lf 3490133) (lf 7231799298206673846292) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 319497) (lf 3244397) (lf 8560181044298291658772) (lf 319497)) (node (lf 846773498580074636) (lf 7379517363785671557136) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306960629963) (lf 7822320299542938452008) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399415980) (lf 141300532297778) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 783713206245908618) (lf 819744752580083736) (lf 1044925280483065892) (lf 783713206245908618)) (node (lf 34638307680295) (lf 8043618169236979400728) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855378520966094717072) (lf 9150512897748741242926) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 138555109834932) (lf 666607514191822856) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 819742003801809042) (lf 918828892922937388) (lf 909835984299442246) (lf 819742003801809042)) (node (lf 1564735) (lf 8855256896282189807644) (lf 1564735) (lf 1564735)) (node (lf 1558297154291458074) (lf 9298113888429124780108) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3252619) (lf 8559955859918876213260) (lf 3252619) (lf 3252619))) (node (node (lf 270367) (lf 1080976071694614604) (lf 270367) (lf 270367)) (node (lf 127008023060679) (lf 8855220868584682405918) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827025) (lf 725162012908371982) (lf 1827025) (lf 1827025)) (node (lf 3391789) (lf 738668406764765198) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92919001391241) (lf 3375481) (lf 1044917583901671446) (lf 92919001391241)) (node (lf 131404458745999) (lf 9371900831738748370960) (lf 131404458745999) (lf 131404458745999)) (node (lf 61029271330891) (lf 9298122875837170237480) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203907735759) (lf 107760058925089) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697059465) (lf 810737553593761820) (lf 8707773020082839044132) (lf 114908697059465)) (node (lf 3825655833) (lf 9372026936926361485336) (lf 3825655833) (lf 3825655833)) (node (lf 14564368581) (lf 9372026952319524274228) (lf 14564368581) (lf 14564368581)) (node (lf 16712016089) (lf 675614718815289352) (lf 16712016089) (lf 16712016089))) (node (node (lf 7969822190145161576596) (lf 963865988708352046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819292319) (lf 7822338307344378200092) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 9298239993616737894484) (lf 8389369933) (lf 8389369933)) (node (lf 3408145) (lf 7453223273088327909388) (lf 3408145) (lf 3408145))) (node (node (lf 99517413531813) (lf 1117010366271782998) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 8043618172535514284062) (lf 114912455614661) (lf 114912455614661)) (node (lf 15705358498) (lf 88520618459156) (lf 15705358498) (lf 15705358498)) (node (lf 3506497) (lf 78073244729358) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42334217707533) (lf 3359103) (lf 8707773012386257649686) (lf 42334217707533)) (node (lf 7583703081) (lf 6641539518842936737816) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 9150485875051465343020) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 1071984265468428392) (lf 1974385) (lf 1974385))) (node (node (lf 1243022086335823893) (lf 819744752982736926) (lf 107760058925094) (lf 1243022086335823893)) (node (lf 16711622825) (lf 9150296715071022415900) (lf 16711622825) (lf 16711622825)) (node (lf 12617996333166656798742) (lf 9150666024534118629430) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2072701) (lf 909801896485896200) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 1144013272338382900) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564833) (lf 8855401011470265925660) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 630578723279699976) (lf 8523604059) (lf 8523604059)) (node (lf 3277083) (lf 1071933684510507020) (lf 3277083) (lf 3277083))) (node (node (lf 57727112224777) (lf 7895891089861657165840) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 7822347315643144585246) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 10804838426) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260747) (lf 891790799464349710) (lf 3260747) (lf 3260747)))) (node (node (node (lf 918828892453732493) (lf 900809545336029200) (lf 108856349179930) (lf 918828892453732493)) (node (lf 1482805) (lf 7527046284777389129752) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 7600878309163263246382) (lf 5436448841) (lf 5436448841)) (node (lf 132506789224625) (lf 8559919828922833928200) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 954862087519273109) (lf 837761900606865448) (lf 1071964470836232242) (lf 954862087519273109)) (node (lf 4094074925) (lf 8043555121041219354652) (lf 4094074925) (lf 4094074925)) (node (lf 5973385241) (lf 9298077857433082495048) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711701987074490430) (lf 8707773004689676255240) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 34636696838159) (lf 963872585778118714) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857270853) (lf 7895963155152276619294) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587343) (lf 1157555955245629448) (lf 17114587343) (lf 17114587343)) (node (lf 3260709) (lf 666610818095415310) (lf 3260709) (lf 3260709))) (node (node (lf 19998818348) (lf 7822131135164449013776) (lf 19998818348) (lf 19998818348)) (node (lf 981897982156300426) (lf 9298275992726942973982) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941613) (lf 1157554857613033508) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 8781325800401094754324) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 581647) (lf 3285391) (lf 1044916485330108436) (lf 581647)) (node (lf 1062952877763625100) (lf 8043618164838932889616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 9371846801737359360040) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 141303082745906) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354310794) (lf 927831143637172248) (lf 882795691481907236) (lf 927837191354310794)) (node (lf 65424633258007) (lf 9298059816646293913624) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698602643) (lf 9298113871936450363438) (lf 14698602643) (lf 14698602643)) (node (lf 69827109511223) (lf 8559955857719852957704) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386419851410) (lf 981879287706239020) (lf 8781713137456840015942) (lf 963870386419851410)) (node (lf 8523341883) (lf 7527109337371195686940) (lf 8523341883) (lf 8523341883)) (node (lf 14832853195) (lf 9372062994310682837068) (lf 14832853195) (lf 14832853195)) (node (lf 3416479) (lf 675616913275142156) (lf 3416479) (lf 3416479))) (node (node (lf 1319071) (lf 963883580894396494) (lf 1319071) (lf 1319071)) (node (lf 126458200129735) (lf 8043591150937750011934) (lf 126458200129735) (lf 126458200129735)) (node (lf 1810641) (lf 141296773939214) (lf 1810641) (lf 1810641)) (node (lf 3391797) (lf 7453223274187839537166) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92369178460297) (lf 3473785) (lf 909809593067388950) (lf 92369178460297)) (node (lf 1071961176731410574) (lf 9298275985030361579536) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100949364644900102929432590) (lf 9372062974519473537064) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485231) (lf 1044943976006484038) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674566190327676371080) (lf 918823944650850332) (lf 8781713118765142343716) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 6346391615862070296604) (lf 3825541145) (lf 3825541145)) (node (lf 14832803989) (lf 9371846809433940754486) (lf 14832803989) (lf 14832803989)) (node (lf 17114833131) (lf 1062924286098096136) (lf 17114833131) (lf 17114833131))) (node (node (lf 50029859676187) (lf 1144009973803499566) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 9371864809538799108124) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 9298239994716249522262) (lf 14832853197) (lf 14832853197)) (node (lf 3522833) (lf 738667312621846540) (lf 3522833) (lf 3522833))) (node (node (lf 30239724216359) (lf 1117024659922944112) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 9371783745845017919518) (lf 128107132035271) (lf 128107132035271)) (node (lf 130857454854342) (lf 88520752676886) (lf 130857454854342) (lf 130857454854342)) (node (lf 3195205) (lf 1044913185855258638) (lf 3195205) (lf 3195205)))) (node (node (node (lf 95117487743115) (lf 3473791) (lf 1071939182606008342) (lf 95117487743115)) (node (lf 11879702673) (lf 7895918115857467949080) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491791) (lf 9150503889449974857772) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279995991999184944) (lf 1157555961956515948) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 117108257235091) (lf 927831144039825438) (lf 108859570569254) (lf 117108257235091)) (node (lf 33539064487963) (lf 7379454319987958022172) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311441649815) (lf 9372080996614564446262) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025498287898684) (lf 74774709846024) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 846764701413179532) (lf 927841589735833654) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1548449) (lf 9150566931048665137180) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 738678858701897736) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 8707754992490189996044) (lf 3440925) (lf 3440925))) (node (node (lf 97318121808009) (lf 6420169578360718196752) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 8855392005370522796062) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 141302814277658) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457357) (lf 8707908115977032499214) (lf 3457357) (lf 3457357)))) (node (node (node (lf 25840603766799) (lf 963859940119330832) (lf 130849266090010) (lf 25840603766799)) (node (lf 11363464596172608782372) (lf 7895990173451506008088) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436416017) (lf 9371765740242601426990) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464106941382832) (lf 5460875831733246869512) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47830836387863) (lf 954855490918711336) (lf 1071965570347876402) (lf 47830836387863)) (node (lf 8389107757) (lf 7822203199355556839452) (lf 8389107757) (lf 8389107757)) (node (lf 14564384981) (lf 7896161336625625464904) (lf 14564384981) (lf 14564384981)) (node (lf 1153061708313116862) (lf 1044909888260341768) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 86441664234464075638292494) (lf 1144016570873266234) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117111747322053) (lf 6420241643651337650206) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 666609719321985036) (lf 778329) (lf 778329)) (node (lf 3309863) (lf 675618012786769934) (lf 3309863) (lf 3309863))) (node (node (lf 3288703013) (lf 7600815242275805528080) (lf 3288703013) (lf 3288703013)) (node (lf 1679437) (lf 7822203205952626606120) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 107762944606246) (lf 68726792233005) (lf 68726792233005)) (node (lf 3318163) (lf 8560027921910960783380) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1122313) (lf 3408241) (lf 1062931982679490582) (lf 1122313)) (node (lf 3288719375) (lf 8855337954478412857360) (lf 3288719375) (lf 3288719375)) (node (lf 8117504253868195217548) (lf 8855364989270316662824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 10805493810) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44531361898505) (lf 1080953530968047640) (lf 1062939679261081636) (lf 44531361898505)) (node (lf 12752191671) (lf 9298086838244058185752) (lf 12752191671) (lf 12752191671)) (node (lf 14631485586) (lf 9372026949020989390894) (lf 14631485586) (lf 14631485586)) (node (lf 7986667575) (lf 675614712641273864) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210760) (lf 1144008874291871788) (lf 1044946172144058442) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 9150422815860589019164) (lf 4228243487) (lf 4228243487)) (node (lf 1794251) (lf 9298113889528636407886) (lf 1794251) (lf 1794251)) (node (lf 3547567) (lf 76968364294156) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 1144027565989544014) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 8855256897381701435422) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105561) (lf 909815644944941070) (lf 2105561) (lf 2105561)) (node (lf 3227961) (lf 738668412133474318) (lf 3227961) (lf 3227961)))) (node (node (node (lf 900812294652559497) (lf 3219847) (lf 82471291338774) (lf 900812294652559497)) (node (lf 3288719405) (lf 6862891440528599253016) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 8855220876281263800364) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407143362735) (lf 141300532691014) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10134659219) (lf 981874339434151964) (lf 111055640870950) (lf 10134659219)) (node (lf 12416639157) (lf 6862900449926877265948) (lf 12416639157) (lf 12416639157)) (node (lf 14564368533) (lf 9371873831031705026614) (lf 14564368533) (lf 14564368533)) (node (lf 17114554555) (lf 7231862342004387381256) (lf 17114554555) (lf 17114554555))) (node (node (lf 1270064576834273307) (lf 918833290969448500) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 466993) (lf 8855364982673246896156) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 9372026973210245202010) (lf 16980353237) (lf 16980353237)) (node (lf 3326229) (lf 1062926485121449996) (lf 3326229) (lf 3326229))) (node (node (lf 1384489) (lf 1144052854756982908) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 8855337962174994251806) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 909815645481811990) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211591) (lf 7305793436785970806798) (lf 3211591) (lf 3211591)))) (node (node (node (lf 95118293082253) (lf 734172510832263184) (lf 1062939679260966938) (lf 95118293082253)) (node (lf 16174686381) (lf 9371657641756916432920) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297806) (lf 7896161321232462676012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 5460866824533992112136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339658901) (lf 1080953531370700830) (lf 1071984262045827110) (lf 99516339658901)) (node (lf 3959840795) (lf 8043537106642709839900) (lf 3959840795) (lf 3959840795)) (node (lf 999917878962077846) (lf 8043735281518988918842) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2072765) (lf 1044909887320375304) (lf 2072765) (lf 2072765))) (node (node (lf 8117414157133615890572) (lf 1080963977066709046) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105529) (lf 9372026939125384740892) (lf 2105529) (lf 2105529)) (node (lf 105785658223678075989245982) (lf 1157532865501102088) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359007) (lf 8707908114877520871436) (lf 3359007) (lf 3359007))) (node (node (lf 128104984289417) (lf 8043483056850111528976) (lf 128104984289417) (lf 128104984289417)) (node (lf 181425459003467) (lf 9371909846634584522782) (lf 181425459003467) (lf 181425459003467)) (node (lf 1117020816129196200) (lf 17247944730) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375445) (lf 1062927585304739854) (lf 3375445) (lf 3375445)))) (node (node (node (lf 43433863667727) (lf 1134996725959720976) (lf 108859570569242) (lf 43433863667727)) (node (lf 12416622741) (lf 7896017195049270280216) (lf 12416622741) (lf 12416622741)) (node (lf 16174948559) (lf 7822320302841473335342) (lf 16174948559) (lf 16174948559)) (node (lf 16980582581) (lf 639585917232857096) (lf 16980582581) (lf 16980582581))) (node (node (lf 47832447049751) (lf 1116985077504344104) (lf 111058593857586) (lf 47832447049751)) (node (lf 12685107357) (lf 9297942725255005323292) (lf 12685107357) (lf 12685107357)) (node (lf 14564368585) (lf 9298122893429356281928) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 639588116256112652) (lf 1056889) (lf 1056889))) (node (node (lf 105014031999119) (lf 981894680869027912) (lf 105014031999119) (lf 105014031999119)) (node (lf 14228750533) (lf 9371720695450234617886) (lf 14228750533) (lf 14228750533)) (node (lf 761945) (lf 88520081588236) (lf 761945) (lf 761945)) (node (lf 3506473) (lf 675618017350172686) (lf 3506473) (lf 3506473))) (node (node (lf 7315234829) (lf 9371720687753653223440) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 7822239234749645635624) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441399271468) (lf 127554154201126) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3473761) (lf 891794094777745428) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 10872832138) (lf 3309929) (lf 7305793440084505690132) (lf 10872832138)) (node (lf 130304812884133) (lf 8855220860888101011472) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 8043618178033072422952) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057627309) (lf 10805493798) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198713999) (lf 774708756306296856) (lf 90163309232164) (lf 113811198713999)) (node (lf 1499191) (lf 9150404799263056248856) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 9298077843139431333934) (lf 16174948553) (lf 16174948553)) (node (lf 138555109834932) (lf 5534689829625983565832) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 118208171548823) (lf 819749701120606252) (lf 1062957272118689860) (lf 118208171548823)) (node (lf 12684992669) (lf 7600878299267658596380) (lf 12684992669) (lf 12684992669)) (node (lf 16711884953) (lf 9372062992111659581512) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 639588120819515404) (lf 2105585) (lf 2105585))) (node (node (lf 999903581619609742) (lf 927853684363739212) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468220762757857351) (lf 7822203200455068467230) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 1062926485121409036) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260715) (lf 909805195020681230) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 738672810179985430) (lf 40133852274697)) (node (lf 61027123585039) (lf 9298086833846011674640) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 9298113868637915480104) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 1062957275004371012) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 79724190736521) (lf 756694358065217564) (lf 8560181053094384680996) (lf 79724190736521)) (node (lf 1515577) (lf 9371909843336049639448) (lf 1515577) (lf 1515577)) (node (lf 1531274456747122708) (lf 9371765743541136310324) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 13872528070710259286072) (lf 7305586267904576503816) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 119307280507017) (lf 918829992434565166) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325087) (lf 8855337961075482624028) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 9372081009808703979598) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 738667308058443788) (lf 3293453) (lf 3293453))) (node (node (lf 160531650773029) (lf 1144030864524427348) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259970569) (lf 7527109338470707314718) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 1071945231530573838) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 1044913185855160334) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155085) (lf 3473789) (lf 8560181045397803286550) (lf 1155085)) (node (lf 3288702993) (lf 8855139800492854706200) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 7527109346167288709164) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762365821102) (lf 111061479899210) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46731190542357) (lf 774708756708950046) (lf 1044942872669356070) (lf 46731190542357)) (node (lf 12416622745) (lf 7895918118056491204636) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907479) (lf 8855401025763917086774) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144052859522465978) (lf 74770146443272) (lf 1144052859522465978) (lf 1144052859522465978))) (node (node (lf 51129237069845) (lf 1080962877555081268) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564861) (lf 8855392004271011168284) (lf 1564861) (lf 1564861)) (node (lf 9298154428528259072156) (lf 9372081032898448162936) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3490073) (lf 909804095509250060) (lf 3490073) (lf 3490073))) (node (node (lf 31338833174537) (lf 7379382255796850196496) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 9150503881753393463326) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 88520753332246) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162443) (lf 8560181040999756775438) (lf 3162443) (lf 3162443)))) (node (node (node (lf 918820095555379338) (lf 810737552788455440) (lf 129749620146202) (lf 918820095555379338)) (node (lf 3691421747) (lf 7895963151853741735960) (lf 3691421747) (lf 3691421747)) (node (lf 5436465225) (lf 9298276000423524368428) (lf 5436465225) (lf 5436465225)) (node (lf 132507057856721) (lf 7231754255613330292744) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 954848893111279762) (lf 783718705078321192) (lf 891820483057057842) (lf 954848893111279762)) (node (lf 4094124077) (lf 7527046286976412385308) (lf 4094124077) (lf 4094124077)) (node (lf 5973401625) (lf 9372026955618059157562) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893308969022) (lf 8560181037701221892104) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 34636696870927) (lf 918836589504331834) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 7379454321087469649950) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 1157552656710696968) (lf 14967038159) (lf 14967038159)) (node (lf 3178789) (lf 666610813532012558) (lf 3178789) (lf 3178789))) (node (node (lf 1044936280432255112) (lf 6862900443329807499280) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 120410282221707) (lf 9150666011339979096094) (lf 120410282221707) (lf 120410282221707)) (node (lf 1958123) (lf 1044925284308811812) (lf 1958123) (lf 1958123)) (node (lf 3539285) (lf 7305586274501646270484) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 581641) (lf 3309933) (lf 8781541973183208931348) (lf 581641)) (node (lf 1062952877965025444) (lf 7822239221555506102288) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121509793849485) (lf 7896107275837910876200) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080994218401956012) (lf 141300800766002) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 927828394321764490) (lf 837759151089598488) (lf 1062939679260983332) (lf 927828394321764490)) (node (lf 65425170161715) (lf 7822320290746845429784) (lf 65425170161715) (lf 65425170161715)) (node (lf 14698602709) (lf 9298086850338686091310) (lf 14698602709) (lf 14698602709)) (node (lf 8523817079) (lf 666607514997129224) (lf 8523817079) (lf 8523817079))) (node (node (lf 963857191877664914) (lf 927836092177694764) (lf 8707908146763358076998) (lf 963857191877664914)) (node (lf 4228341815) (lf 9297978754052024352796) (lf 4228341815) (lf 4228341815)) (node (lf 1558296054712582170) (lf 9150666036628746534988) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3285391) (lf 8707529812508821061644) (lf 3285391) (lf 3285391))) (node (node (lf 270365) (lf 1117004868713644108) (lf 270365) (lf 270365)) (node (lf 127008023109831) (lf 6715425577628246376478) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105567) (lf 88520215707662) (lf 2105567) (lf 2105567)) (node (lf 3506477) (lf 738668407570071566) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110511187435657) (lf 3408249) (lf 82471291240470) (lf 110511187435657)) (node (lf 104465417232526) (lf 9298122862643030704144) (lf 104465417232526) (lf 104465417232526)) (node (lf 61028197556239) (lf 9371909852132142661672) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735727) (lf 107762945015876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 114910844559503) (lf 819744752848519196) (lf 909817292601770020) (lf 114910844559503)) (node (lf 8120639543) (lf 9298275989428408090648) (lf 8120639543) (lf 8120639543)) (node (lf 1777877) (lf 9372080995515052818484) (lf 1777877) (lf 1777877)) (node (lf 16712016057) (lf 74770146344968) (lf 16712016057) (lf 16712016057))) (node (node (lf 7969822190145161576584) (lf 1080959579020197934) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 8043699236229295472668) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 9372026969911710318676) (lf 6241755165) (lf 6241755165)) (node (lf 3440913) (lf 8560027917512914272268) (lf 3440913) (lf 3440913))) (node (node (lf 94569275629730) (lf 1135024764781297750) (lf 94569275629730) (lf 94569275629730)) (node (lf 119310502125765) (lf 8855274911780210950174) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 1157532866306408468) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 882783596854001678) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 909809596020375574) (lf 42334217805837)) (node (lf 7583703057) (lf 6862900447727854010392) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491847) (lf 9298059827641410191404) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856946281) (lf 127551268519969) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039680132481045) (lf 837759151492251678) (lf 1044943972181000230) (lf 1243039680132481045)) (node (lf 16711622809) (lf 9297870667660967264284) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822102) (lf 9298239977124063477814) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1711438235534458972) (lf 1044909887320277000) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 85837127663781805736280084) (lf 837769597188259894) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105535) (lf 9298122869240100470812) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 1157502079175065608) (lf 6376087583) (lf 6376087583)) (node (lf 3293467) (lf 8707745985290935238668) (lf 3293467) (lf 3293467))) (node (node (lf 89464347790445215167578120) (lf 9297843639466133225488) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8560226109437932765320) (lf 8043708244528061857822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 10804936730) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293515) (lf 8707773007988211138574) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1171471) (lf 918823943845543952) (lf 111055640870938) (lf 1171471)) (node (lf 31339638579237) (lf 7895981166252251250712) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965261) (lf 7822239238048180518958) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107210014928) (lf 8707493781512778776584) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1237015) (lf 900812295390167080) (lf 909835981346619442) (lf 1237015)) (node (lf 4094074909) (lf 9371720694350722990108) (lf 4094074909) (lf 4094074909)) (node (lf 8120901705) (lf 9371864833728054919240) (lf 8120901705) (lf 8120901705)) (node (lf 17114718431) (lf 909801899438981128) (lf 17114718431) (lf 17114718431))) (node (node (lf 52231030431767) (lf 981886984287633466) (lf 52231030431767) (lf 52231030431767)) (node (lf 178125984563269) (lf 8043537107742221467678) (lf 178125984563269) (lf 178125984563269)) (node (lf 14966972575) (lf 141296371941384) (lf 14966972575) (lf 14966972575)) (node (lf 3309861) (lf 675618011176157198) (lf 3309861) (lf 3309861))) (node (node (lf 19998916652) (lf 8043492064049366286352) (lf 19998916652) (lf 19998916652)) (node (lf 1053955576194228362) (lf 9372080983420424912926) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 68727060930637) (lf 1071946882073083940) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539291) (lf 675621315885056020) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 319511) (lf 3309935) (lf 82465922433046) (lf 319511)) (node (lf 8707709976289488437388) (lf 7600959357463881646096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 9371864816135868874792) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 130852689133618) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187857) (lf 954852741401444376) (lf 891802890870865956) (lf 1187857)) (node (lf 65424633159703) (lf 9371864807339775852568) (lf 65424633159703) (lf 65424633159703)) (node (lf 14631485652) (lf 9298122879135705120814) (lf 14631485652) (lf 14631485652)) (node (lf 66528440148023) (lf 8707529810309797806088) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253401) (lf 1080958479508570156) (lf 1062958371630317638) (lf 1253401)) (node (lf 4228309039) (lf 7822257242551085383708) (lf 4228309039) (lf 4228309039)) (node (lf 14967070923) (lf 9372081008709192351820) (lf 14967070923) (lf 14967070923)) (node (lf 3449251) (lf 8559964867118130970636) (lf 3449251) (lf 3449251))) (node (node (lf 1319069) (lf 1080977171206242382) (lf 1319069) (lf 1319069)) (node (lf 126458200178887) (lf 7379517371482252951582) (lf 126458200178887) (lf 126458200178887)) (node (lf 2105565) (lf 88520215904270) (lf 2105565) (lf 2105565)) (node (lf 3424565) (lf 8560027918612425900046) (lf 3424565) (lf 3424565)))) (node (node (node (lf 109961364504713) (lf 3506553) (lf 1044917583901769750) (lf 109961364504713)) (node (lf 1071961176731410574) (lf 9372080975723843518480) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300615) (lf 9372080988917983051816) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407411798191) (lf 1157552660871446598) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7674638256168252850316) (lf 927831143905607708) (lf 1062939679932645412) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 6420178592157042720796) (lf 8120639529) (lf 8120639529)) (node (lf 1745093) (lf 9371864823832450269238) (lf 1745093) (lf 1745093)) (node (lf 17114833115) (lf 74774709747720) (lf 17114833115) (lf 17114833115))) (node (node (lf 50031738724379) (lf 819754099167117364) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 7822347314543632957468) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 9372026971011221946454) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 76969169698828) (lf 3178773) (lf 3178773))) (node (node (lf 3154452519) (lf 1135039058432458864) (lf 3154452519) (lf 3154452519)) (node (lf 114912455614601) (lf 7600959365160463040542) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 141297310810134) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 1062927584633176078) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112709673787531) (lf 3506559) (lf 90162503909402) (lf 112709673787531)) (node (lf 16174686383) (lf 8043492068447412797464) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297862) (lf 9371864818334892130348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991998988336) (lf 141303082827884) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 99516339626131) (lf 954852741804097566) (lf 1071967769371164710) (lf 99516339626131)) (node (lf 4094124059) (lf 7600815248872875294748) (lf 4094124059) (lf 4094124059)) (node (lf 14967038151) (lf 8043699252721969889338) (lf 14967038151) (lf 14967038151)) (node (lf 14020102025498287898684) (lf 882780298319118344) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 990879889489035404) (lf 954863187500105782) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 2105533) (lf 9298140883638609985564) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 88519813152776) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 8781541968785162420236) (lf 3473693) (lf 3473693))) (node (node (lf 101716168319113) (lf 6862891436130552741904) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 9298113863140357341214) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465800) (lf 141303082745882) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490125) (lf 8781695092272004923406) (lf 3490125) (lf 3490125)))) (node (node (node (lf 43432789811215) (lf 981874338628845584) (lf 7919255578) (lf 43432789811215)) (node (lf 11363464596172608782356) (lf 8855220865286147522584) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 7583965201) (lf 7527109347266800336942) (lf 7583965201) (lf 7583965201)) (node (lf 9445818463007429755056) (lf 5534662808028219293704) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 47832447000599) (lf 963862690173468712) (lf 108859570569266) (lf 47832447000599)) (node (lf 8389107741) (lf 7895990175650529263644) (lf 8389107741) (lf 8389107741)) (node (lf 14564384969) (lf 8855392028460266979400) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 1071931486024613896) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550798358) (lf 918844286085726280) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 116561924391109) (lf 6862963501421172195358) (lf 116561924391109) (lf 116561924391109)) (node (lf 778321) (lf 1157507577001721868) (lf 778321) (lf 778321)) (node (lf 3408169) (lf 7305586271203111387150) (lf 3408169) (lf 3408169))) (node (node (lf 4094009381) (lf 7895963147455695224848) (lf 4094009381) (lf 4094009381)) (node (lf 59928551710789) (lf 9297942731852075089960) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441600868428) (lf 141300398063654) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3375457) (lf 8707601874500905631764) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1677860873) (lf 3441009) (lf 82471291142166) (lf 1677860873)) (node (lf 4228243495) (lf 9150485859658302554128) (lf 4228243495) (lf 4228243495)) (node (lf 8707800064226900869260) (lf 9298086847040151207976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648386740367253582) (lf 17247944754) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 82209907356971112272592904) (lf 1116982327987077144) (lf 90167872733220) (lf 82209907356971112272592904)) (node (lf 104465954168982) (lf 9371873814539030609944) (lf 104465954168982) (lf 104465954168982)) (node (lf 1744981) (lf 9298276001523035996206) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 6051207670890045292552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84628054252200188107194376) (lf 810743601377476654) (lf 8781713139655863271498) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 9297996768450533867548) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 9371900865823608832078) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 76969169600524) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 963886879429279828) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 9150404802561591132190) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777825) (lf 1044923633766301710) (lf 1777825) (lf 1777825)) (node (lf 3359035) (lf 78068681326606) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597722763) (lf 3375485) (lf 7305793441184017317910) (lf 9597722763)) (node (lf 3288719401) (lf 7600761203478323494936) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 9371729710346070769708) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 1044946175029739594) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1220755) (lf 1080953531236483100) (lf 127550328553510) (lf 1220755)) (node (lf 12416639145) (lf 7379409283991684235292) (lf 12416639145) (lf 12416639145)) (node (lf 14295802005) (lf 7896161326730020814902) (lf 14295802005) (lf 14295802005)) (node (lf 15772377275) (lf 7305649318299359805448) (lf 15772377275) (lf 15772377275))) (node (node (lf 1270064576834289691) (lf 927840490224205876) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1056825) (lf 9298086840443081441308) (lf 1056825) (lf 1056825)) (node (lf 14832803997) (lf 9372081016405773746266) (lf 14832803997) (lf 14832803997)) (node (lf 3375385) (lf 1071933684510408716) (lf 3375385) (lf 3375385))) (node (node (lf 26940786663461) (lf 5756068777307456864272) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035269) (lf 9298059819944828796958) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 1157552657650221078) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424585) (lf 7453367389375915655182) (lf 3424585) (lf 3424585)))) (node (node (node (lf 112710479126669) (lf 734173610343907344) (lf 90167872618522) (lf 112710479126669)) (node (lf 11879653521) (lf 6420223625954293252120) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125265038) (lf 9298122878036193493036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107217) (lf 5534653800828964536328) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525703317) (lf 1116982328389730334) (lf 127551268519974) (lf 117108525703317)) (node (lf 11584834534455804051482) (lf 9297915703657241051164) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1777753) (lf 8855419042361449857082) (lf 1777753) (lf 1777753)) (node (lf 16980484285) (lf 1071931485487251464) (lf 16980484285) (lf 16980484285))) (node (node (lf 1302559) (lf 1116992774085738550) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 9372080982320913285148) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 891801246032773128) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 1044912087283597324) (lf 3408159) (lf 3408159))) (node (node (lf 828759099802157192) (lf 8855139796094808195088) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 181425459019851) (lf 8855419026968287068190) (lf 181425459019851) (lf 181425459019851)) (node (lf 1117024664621220008) (lf 90170758316068) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3391829) (lf 1071934784559497230) (lf 3391829) (lf 3391829)))) (node (node (node (lf 96216999387275) (lf 1144003925214478352) (lf 111058593857562) (lf 96216999387275)) (node (lf 12685058213) (lf 7379517368183718068248) (lf 12685058213) (lf 12685058213)) (node (lf 14027448465) (lf 8855337970971087274030) (lf 14027448465) (lf 14027448465)) (node (lf 16711852213) (lf 7453124191697502322696) (lf 16711852213) (lf 16711852213))) (node (node (lf 87421443301523) (lf 1134999476013858856) (lf 1071984262045827122) (lf 87421443301523)) (node (lf 16980091067) (lf 9371729701549977747484) (lf 16980091067) (lf 16980091067)) (node (lf 16711885013) (lf 9150666034429723279432) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 7305550241306580729868) (lf 1056881) (lf 1056881))) (node (node (lf 122608365592719) (lf 1080973872671359048) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 6715398556030482104350) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 882794047046451212) (lf 729169) (lf 729169)) (node (lf 3522857) (lf 738668406630465550) (lf 3522857) (lf 3522857))) (node (node (lf 59926403915789) (lf 6715398548333900709904) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 7896026211044618059816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 141302814277670) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490145) (lf 1044916484390043668) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p31558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c66886f70b42165c2c7865b0caa11bc23484770c2a32dc65e8a13084a029c22f520f849a093c6028031142548360d187010e0e33443818cd506ea32dc2f78d69078e392a905c1a30e021c14669870719a21c0c66a86f70b42165c1b183570186056458886ab1bd2050c41885f10bde1c5c6228cb70e5e10940308a132413093c903c4770149481612784770cb5480e17886d6a3f72c44031815c9bd30bdc29886ab0dae1ee6417836b908621020d1c1a3033e45320d1c36b01861c043838cd103463014126870519a60adc8fd85ed0dee16741b1835d1bd21aac2bf84f30cb62a2c40f81310e2e00743bc81d286d71c043828cd30346301415b870323f6335437b87b906d637a490186aa9b5f16841b183611b5d480e37b87030e0233543828cd323f6068c60282b70f720dac662870719a209342f1860b0bda258c2d0859d0afe1394277865b199632d440f83750e2e16b43bc838d03a600741e64de98e021c1c668824d0e0a334c15b87030bc6182c30691fb0bda1bdc2d0836306c220c441a87170e32207c3bd865b03a611dc00e8a131b5f018405d47b989d614a435584a7236a20ba1b5c1a30e0e1c0c2f1860b0c1a07cc8fd8701198a0dac25d8db086d71c04662870507ea1c0c38385df07320dd41b5871184da1a121b5c36b229236ba1b5c36b0f7645ac0d541a38e0e1c0c2f1860b07ea18340f991fb0e02258c38281bd0d061a142d6849f096e09b40d687710b62068c3848de08347068c3b787110f720dcc6fb801b1c451dc66f48e250ee2068a900c76f22df1fd43dc47718ee245bc1b951fb8bc61c043828cd30e0e334438185b70b7630148fd860ca3ff1e5c8fec83310891d2638e8748a3f71c14381836106ba1a148fcc1ad03c147de29881529bdb0dd434146499b1207e46f646478c92169c32351f58b660e5a8f9c4db072d47c6380856d0b4947be29c815aa34309648d051db8902476a8dcd1b902a547b61a7858f030d47ae2c3917f235e1fda06bc303032e035c0ac51e981c60562426c84d109e20fa8f3c2fd23cb065c0ac51e386f610728f0c34905c1477e03c80771495477617c82e0a3b70dd41e651d9835a0a126c0cd7f1b020d928ebc3750a7610728eac5cd0b5919de3838676a3a7294c03a8a70a3a31e9c1a251cf8c9e18828e6c0fd150131ee129822e976f13dc24c4b83976e01e403b8b82976f2edc03a8c7aa39713ec2808498a36346c41a251c986b2471e1a4822ea38b06b40f451c3833a077a0c1c19503054706148900295631be437e8ab0a37f03bc14f51bd8e3a200a8ddc717106146e62c3875310861fe25f8cc05063e2fc28dbc1970a86018c0ad44a58b0e12943fc91b590861f7a3ffc71b0ffe161a38fc5870fee1c7c42686e8a367016400347d78b1611623c7c52d0bea0804200878f10021f5a8d8c7a5235f213c42651ad90861e528d5c5030d6546a62f18610a34f12fc07351a58eb21c6c42486d2a347096418081ad041946860d681dea33f0664097859d06c946760a982790eaa466e4198796a3330c0412c836482570664095519789020dd41ea51958bc616b28c9c5a70d95464602d8006a31f06540cc8a48a31b0c8c170518b8bce46123c3c4b709351c3e09f874d0e1e1e1c0f8518987b6461e63981ee825f06640974181832a0c9c0c051858b6616b2376c6f90aa61bb28c1c4bb09351e7e427879ea303179c2d6517f8df21bb28bec6ff0cb245ee1a2882110461eaa2fcc6fb0dfe17e28bcc84310391fa642787e8a2ef206c3ecc84f0fb145d63c08809907620228b9cc7307b945c614181b28f171c1c3818701194632742f78c888e271c4c3c5516f8e261eea8afc3df18e607c2384c7090bce457a8b6c4db02291f2e1cc839f06f238c23c2c8290f951c363c281a70e1a1daa8b5c7130ee145a617086c2a2cf06ac8b2c7670f0103460a1813d01a21d2c41d8736a2c7088c0f65161817a001a384c70922bf1c0c380915da2821b0a8adc6791b95456672d84291c79455e0a180d0a2ab1c1c38285a10b3a16c41e685dea2a719e48a8c2911b95453e25b86828ecf20ec3b3514d8e0a1c0c1ae83570d0a4524142514b850a1a12390c83b0e414526382870309761a0a3c9c8150f254516053803f012144e63d9836e98e71e243e7c7f50f9d1c2638187010bc617ac8a086c51c1e14241a783610462169c3848dd71caa088c63983df0f9e1c443c4913905ba3852639c7070e020d741a78427085238e41cb8e5709b63704151829718e6185c63a4dd387ba0dcc3d9c7c70e1720ec3d947099c1e14241a7836104621c14381870b1ba60f743e387090f661a0c24f84b706e638aa6e9c3f507ee38ac63bc4b706f91c2e2cb85a70e0a1c0c2d082230e16006c6e98683096e106c71183f71c1a0b7463b470b8e0a1c0c385914389261a0a385c7050a121c0c3858c87891e1a0a385c2230932451438588130e0616842cb8395072e109c1ef86210f9e1c443c481ed228617c4643914786ea106a8a2c7830f9207b41ee91438e0e1c0c2f985f51935383e72486791c1d45061a7835705c144fe0ff83fb227b050c029513b8b5644da89cd12d1ca944de01f8006a26b0fdc1b951338e0a1c0c34247bd907a1ef2898c8290f0944be26d849ca25b088c0f8512b86c20d3c117512988e609342de8658a24f16842ce83890795) (ReplayFast.packedGroup 6 0xffe380871119561f7c3b887031a2e1c1c68885a106c60d840d681db18ae02ec1ff8a229043208470147118e0a1c0c3884a13851a45f2410c29d052603623efc3570ee20d8438087071a221c0c68b8e4b0be2084c62b47c189ca1aaa3bfc36f2402069a3b8c7030e0e178c305468d8ea6210c3a046558e322082263c36106ae001c21681ad00720154109442d86c20d5c10743ff828207cc2f8804900da362219dc7070e0a176401985d6834735846ae839f1acd05be41a88230f81036e38e877e81b3481c380870719a21c1466980d9196a16e4239870319aa1bdc2cb836306ae1a1406d8c45049217c417a865b103a1c5442086d70a6247a458840db81b61c14381870701b21a142ef920703461c041b0835d06ae46840d6801d042e05bc54580e1050905be02387010e0e33443828cd301b232d42dc84ef08e61bdc15c86ab10621c5c0b781910e5e2c4402e8a13049e02920b7c0470e021c1c668870519a6036465a85b909de1c0c66a86f71bd210b42f78a1300c232da06dd207093e1c043838cd10e0a334c06c8cb50b7213bc0d1870319aa16842cb8e4b0be217bc6228cb701b61094023806100c6284c588842d056e0acc6028ca7035a1dc206dc7010e0e33443818cd503461c1466980d9196a16e472585ef196e17c4622920709de0d741ab84bf01b6011c030806314262c442168685056e476460240db8e021c1c668870519a6036465a85b90e0633540d18e4b0be231141b083570425036638287030d0616840b7801d0b3a131c1e985b701b20d9c380870719a2036c65b846f0e0633542f7852d0dee0ffc02384010fa61f5438a8719103a211c32d833b0dad131e06c81a30e021c1c668870319aa036c65b85ef02de00743828cd306c20d741d88e4b0b76079c60243ff8e02036c65b816f003a16841b1836107fd036638080db196e05bc00e85a106c60d8406c83ff8176482c50940d9898e05bc00e859d0b420f341ff80d8898f05bc00e859d0b420f34380870719a21c0c66a80db196e17bc0d1836306ba36cc0988a8b0232370406084db02210ffe380870719a21c0c66a80db196e17bc0b7801d034616841b18361000200fc8f68dd70172368c5d18a1302c201dc6e08cbd0712045206cc16f003a16742d083d50b6e1c043838cd10e06335406d8cb70bde036206dc16f003a1c1c38285a10b3a036c903837507aa45542ec43e38082001a06dc16f003a068c38087050e0616842ce859706c60d841ae835707fe036c2db83d503d20dd4662868d050636cc0988a8b018e38e206dc1a30b42165c9038375084a068c1ff8e4b0b9a05bc00e870112c616842ce859706c60d741ba91db0836010406c8db302622a2c08c85ad1b820f8c8f940d98e021c14669870319aa258c37b8655000e036c06c8ca716220acc6f443ff82de00740d187010e0e33443818cd50b4216742cb85f1232231146d78a1307fe106c21283d50082011c03185b71622131c662842d0cab05bc00e87010e0a334c4b1859d06c60d742798a8b02620354003442d8e061c0466a82f70a621c1c6688477049e064c3828cd30dee0d8c21644c78e061c0466a82f70a621c1c6688477049e064c3828cd30dee0d8c275842d8d5620bc41887150e2e1d4c39787fb02a202842c3816900de47b45d143ff8e021c1c668870319aa17c4622919102de00743828cd30dee16742cb836306ba0d5c1b38375198a13ac29483ff0b6e1aac41787150fbe12ac06181311516031c8fd43ff8e061c0466a83750e0a1c1c668816f003a17c4622836106ba48340f4416f83461c043828cd30e0e33443818cd50b4216741b0835d0caa16dc2dd8c0502de35a41ea81e90be217bc6228cb7035a0dd4346416f8e021c1c668870519a619542dd8c050b6e068c3818cd50dee483c909803300622a2c509819109e611dc0b78cb70a5a17bc9058047014a1cb439787310e661c5438b87190e361f4c3a187fd104a10041ff811d0b0e195c1b3842d197a449c66584c71cad482e380870719a21c0c66a85ef03460d841ab8d89009a084c622416f8e021c1c668870519a619542dd8c050062284c0198a8b2426483c0d185a10b2e0d8c1ab816f084a0dd49059211188a01240ad8b10a4231c043838cd10e0a334c2dd8c0503461c0c1b08357042e48360d6868ca4171c0c3808cd50e0a068c3838cd106c20d5c6c485f10d1a31140d6821682df1c043838cd108ee1c1466984f30322165c1b18357008e029439787310e2e1c643a187ab0ffa047c08e80c302de38e60ac8b1082df03bc381870119aa1bdc2c78363069e14c417b8587068a05bc0c28ba28cab068c380870519a61c1c668870319aa258c2d085970caa17c42f78c45196e4644903920d08361094020804700c2018c5098b110326093c29882f71c721cb438a875302a2054c90584e51996124400351918e021c1c668870319aa17bc65b85f1188a068c3828cd312c616741b1836106ba0d5c15b82b90566484c6028a8b194e06b4098812f042e02f48c852078e0a1c0c3414e39808e01845098193240d1956380870519a6068c6b492131c960ef41e3870719a2483c32a881f0e2e1de471c921109e62a2c0198c0500360742909c2b7057230140198a8aa423068c6b48e4b077a0f1c380870719a2483c32a881f0e2e20c43828cd30dee1aaa32ac1a30e02)) (q (ReplayFast.packedGroup 6 0x7438087050e0e350c27287f90e5a1c0c6a28531031e1bdc0198d0308ea161c051855500de47b45f54c898e0e1c041ae8357067a092c1238c3318ca06b414287010e0a1c1c6a186f7024232243554cc58e021c1c3888cad105e1e9c3818d4505ee063c06987051a861bdc2d0836306c2041c0848beb01b20abc18c8345198a048407080bb1a5e28cc275824b048e1aac6198c65191316dc6444cc58e021c1c3888cad0ebe063c06987051a8616842ce836306c20d740988cc519a228cc01680b7197a177c0378db11b0a050c0b94cd181a61c1c380824b048e30cc8d18c64998b1c1c380802f006628cc1258c32997b00b40178b1082eb1fe43af87030e021c1c6a28531031e034c3828d430dee16841b183610d2e03640828beb0aaa161c0ba806f013602dc5194cb790461dea346c1910d192a5e3828703229d1ea61a2811d0f521d0e41987428fcb1ea41a2410186c600fc8f640d38e021c1c06989b902021d4e060800682031c1c381870106c60d841a7803f152e08bc8f68c9d17d601d4519805700aa025c30987710fca380a069c7010e0e034c55689b90ea6040454b80070e0e1c14381870106ba0d3c14d868301b203dc2488d36952f00fc3848d9482031d4c380870701a62ab42c7836306ba0d3c037818902011f96383870106c20d3c0378221196d1e6e2db86aa8ea736dc1ae834f053636ec8a980d887ff064408f80a502071d0c419872e82032fac07983fe81ff1c6c3f240d381a61d4c07787070e021c146a186f701fe040c0808beb1a6e03642728697055e0c64353870910720a643ccc71d0f351d4e02387070e0226e41b18357069e001c01f80d523da2d745f587530e061c043838d4505ee14c40c786f7234a05423a9c1330d0f0b846734171909e1e62069c36106ba0d5c1a780d3233d03562cb836306ae45240ac40d38e0e1c044dc8171000e0d8c1ae859d025a1c0c38280d501a61a1a0b8c36306ba167409680c30e021c1c2c7834f007e06245f58171152e2d720b8c18d008e1c0c38087071a8a1c146a186f706ae14c417b8bcb0ea61c543d38cbd18ca05c461982b7048a0d1418c831301b2463467341718e021c143838d43006600b46818a33048e05c265ec7030e021c1c6a28531031a011c5e587530e2a1cb401f801d06c20d3c02a805b1466025c23880a5048232de1178c9c82e31c1c38087031a8a14c423a86f709de063c3fc85870aaa34dc3d3872d05ee16741ae80a5014200740138171155a0d1409782af0212036265ac837195720043a34ca78486196a5e5c2f702a51e2e05f849883471e2c0d18e2307463892588c7070e022c442dc8bca96231c1c3808b111a0532261b0835d2389315e38387030c19311638387050e06175c2d3860c982f1d743fb4c158e8620cc3fd47198e321cc23f7c71d0fdd301640d875d909e1d723c6d1fd0fc11a3608f868d02a509de8ff82768f17068c1d3878a8ee31c1c38187010ee21e346a248219c2a395c1ae834f10412f2e2df8c32836306740d84b359c620fdc7244b118b76305254bc7050e06037c06e868694471c0c38087051a8e1c1c6a285a10b3a0f5468485b9004e359a3efc7050e061c046a386971a751e5607186828f1b17cc63447718e0e1c043b8478b874238da3bbce1f22a238223b8c5ef0bea319204bc097229919261e38378846f48040d442278e3a1cd2100c361012e1c043b887031a2e1c1c6888357042e315c2f8864882db05846d040978e02025c60b87050e0e0d841ae834f02da17642d78231053a322406c81b51c1219e46f9416d8e0a1c0468a87071a22025c60b85bb1c2619e47294097844e011c0cf87010e0a34543818d170e0e344437b809719de11cc2dc816d18ae06b4899416d849217c417a82010cb645e43c64097844e011c0cf87010e06345c3838d11012e00740188a230326093c23b80a50e5a1c543c6816d195606b462b85f105ea08020b6c701012e00cc54b803102da288a04bc227008e067c38287011a2a1c0c68b85a10b3a0d8c1b0835d012e288c05c803f0eee2cd4035853105ee06b465582b30f16030c06282368f17063c8ce477786c6089c38089930b2e0d5c02e878b0365025e113859706c60d5c04b8777035a01b43c5c28302b11dde3808193044e011c0cf87051a2a1c0c68b859d06c60d7465582f1056605b454b8131018609e43cb87170eaa1ddc8fb8b348eef1c1438180df0d0d05b6380859706c60d5c0b680c3018a056459a43ff853e03620b6c7050e02345427982b30e06345c17887071a2211dc1278193044e011c0cf86f70b1e0d8c1a782790f2a1c5439687410f4e028408d834500de03bc0b681891795089e3b8836106ae084c38087051a2a1c1c68882270b7233bc2dd8c1707fe288c3b889930e06345c2cb836306ae315c2f88d8900922cd48b8815c87ff16841b18361006202ea113c7df0e021c44655819f0e0a3454383859706c60d5c141815d166a0ffc60b85df0bb216bc15b87010e06345c1ab859706c6057459a82f70a62063c2ce835d1622288c113801d004a08de0988a96844f1c1c3808d1108ee09343818d170dee0d841a781d30eee1de438a871710821cbc3d4881f0dae028c1a2865900de089c11b878a96231c1c3808d11049a1c1468a86f70b420d8c1b080bb003a00bc0e98a970ef613cc38c88350d55) (ReplayFast.packedGroup 6 0x1c043d340578e061c043828d4706c60d748a4859d02622acc15c81190b6e1bdc27986ab106e20043a387070b1e0d3c68485df0bae16c434291a1188a0a744108cd50ee2345c02b84dd07d1015e38187010e0a351c55984f3057206444de83630b420d84077811d004e28dc05d80570ea504661ab91490b2e0d8c0ac87010e0645243828d47137a026c1b185a10b3a0d841ae8a97029a04c41ea8ab31a12288c2dc81a3146e36c46b3807f0172046401f87531b7d053654b87010e061c446578b5f031e45243828d47137a026c2d0859d06ba0d3c00e8201057213cc0a685b90b76342461b83cb006201fc51b8047049e11dc052873110461d1408e80ef02da001c0808bef01e60a8c66a416d86ba0d5c00091d900c9053638187010e0a351c10084f3057200745af818f229226f437b83630b1e0d3c6d886ab018e20dc69888010e8e0474077814d02da001c24981851baa34fc09a8bee82db1c0c3808101007e2fbc0b68dd4829b1c0c38087051a8e080427982b9003a2d7c0c786f70d5620dc4008747023a03bc41888330ff6452454b8e251b6216842ce858f00fe36141e58e37029a34241cd8587098a0f8e26e8d3a8403007454b87030e022d7c0c791490e0a351c04d86f706c616842ce835d156604b410083cb005e00cc03f8a37186e011c12784770b760adc052873309b6200469d88370f8108061b1835d229216743808703156604b400e8a970e2232bc5af87051a8e26f404d86f70b42165c68484730b7213bc0608683093e080461b824d056e1aac41888351066208c40f877b0cb6074c2f684c718d21dc40ff8d171b0a0f8c20d42019b621c043818ab3137a00b40038a371baa08040208101007e033c7208bef1b421cdc09a807710761f1c1ef47df8e0a1c0c6f647a794661e5e1f48cd48d8f1c0c3808357069e0f9c17086c68f1f02fc003475f8a622f2c34386d68eb3136c08740d98e0e1c0c06c80968e3b0d741ab819d050a44ca38dc3b306f10fa638187010fbe0fa469d4717893e1a0a343c84909d720043ac43e981ee372a03fd14100fd0f961f28b59164204e456843e58d0e2ed409a8ce4840336146ea81431b6101fe100807f0e0a1c0c38086c30b561a0c249800684031c0c38086c482eb0dd4212409d818244ba03fc36106ae0d3c03f821305c21c0c38085e30d85020638e876480ff0f94021859706ae0d8c0ad87070e06168403f85a7010202743094081808616842cb836306c2108404b81750ee202ec0408e431b120e4c1fc83b31c5101fe02191490b2e0d5c1b1815b0e02168462b8421012e05d43b88717010201fc57f809b0e02080472a861b16810f962cb835706c6056c38387030b420d841a780b709d601140ba83e707ca0fa410082350ebe183438d475f8b2e0d5c1b1815b01361c0c380875f16be17c4577475f86c647b42d08361016e026c38187010ebe17c451b8ca31a4e012403c8d728ebf026c3808c5b187e2df4630861b026a376238dc361069e08d42d08363016e1c046c48da31caa08945058aff009230fa0bac7070e06025c309877102e91c5e6eb8d89028636ca38ac5bb056e45ec32d4687826e04cc5f244eb86ae0d3c1b082e1008a1c1c38182130bca182c1f387010d8d080638387010b6619020bac70106c20d5c6c4821302ea278c02789fc82eb012c0268aee81a70ecc01b409b8e021c1c1b180d30b2e0d5c04d8b5d2292057206cc6130ee2362204eca970839026e3cd87010e0e034c2d0859709d634bc04d8201096e107204dc18f0e061c043838d450a620bdc2758d2f013a1a1c0a880d306c20d5c0278c6504261c0438387031a8a14c417b84eb1a5e05d455687051a8613cc15c809b01de1bdc1ae834f0bda1b5c4208715105e1a9c14f80d9052a0a5c6f946878eb21c6c424868682eb02743cd809b01de1c0c38087071a8a0bdc298818f01a61c146a186f70b4216742cb836306c20d741ab812d01c2030c656814f0eaa1d6438b871b0f2e21240ba86d7033e17b410b875e813b026c07787070e0216742c7836306ba0d3c0c28beb026a34f43c7809c89d7026c07787030e021c1c6a282f70a621c146a186f70b3a0d8c1ae84eb0da6211438b87e1094e030c06387a694670d741a7829e8f4f04b4556479b8e061c0428e85eb0d81027604e8aac8f1f1c04383834f0b1e026c0778363030a2fac07a848f1a6d1d7e2108771012d026e04d871510821a1e38187010e0e351417b85310dee1b4a19bc4b7084905d6159827881371c0c38087071a8a0bdc0c780d30e0a350c37b85a10b3a0d8c1b08741105e1c44656809b155a13cc15c811d0236007406380bb1a5e28cc01280271866340c0ba819f035a319402483370f360f5219bc24706ce0dd404b84710f1d05d637b836106ba1e6c0f4409b81360d8c1ae859d013b4524096409b905e034c38087050e0e350c37b85a106c60d846628d3709ca026c51980bb197a0484016802f1866177c15b8d851b621aa40a1817481371c0438287071a86331469b84e50e2232b441787f90ebe1c0c6a28531031e034c37b8c890d0e0cdc15b82af18660364668810502422fac2aa858702f6027404d8d4e8d0f20bc38087070e2232b43828d43198a34dc2728c890f4e1c0c6a282f7031e1bdc1ab834f068a1a9c34b80d9020a2fac189868699a30d8c1ae859d0262))) (q (q (ReplayFast.packedGroup 6 0x12cc2d244c58a9e131225ac0bf096a126a414c399105133be1498ea299cf144c28c85a499cb09f43444cd588fa19ca669c64f0b85334618586c8998b0f1c1bd4cbd8e521eea657c397072a109c1cc913907b532b612a8230994f1c4c0f64ca387660dea646c3ad072532260e081a698d308940f64c5b8b62316a632c00f1d4131863ed87f698b70ec41ca4c5786f60de427a853b0b4931168b281ec987b083c48e4c398582043a61ac22103d9305e0de81ae982b195432c4bef8bce1b2c36486f10dba0d925f5c50701d120be4178be586d61b4a20ac41506f92f2e1fb836e976b07ec4274b8d84da1a22414c8290725213e0e681a690871c9c3c4483d8bce16cc41148338ffe215a414c42707b5208e0ce85ac90430fec1ed48158caa1fda262c18d09891c561268714901b063c8dc48058c3a20823afc18f0ebd200e37d8de883471c040d14801a3be474a3b8c4ed0ee10ea623683a88a1b149c28647318df61cc23fec6fd24051fd637f8ca68f87063c5e547b1858a4662355c6fd0d551aa637e86a88d4b1bf43524151831e05420a7c18f029d054e0c781528dd31be437446eb8df21baa372c6f90dc91b9e37c86e6813f064c04f46a78dfa1a9a368c6fb0da102960c980a48143064c050465b8dfe196a08fc191023d046e0c8811a823b064408e46d38df61b4a367c6fb0d9d1b5637d86d48caf1bfc32b475b8f621d6a3d1c8010f851d8e40087628ea31e8c3a8473d8f461cf2394c7a30e511eae3fa87aa8e9f1fd43a747278fea1c9a3edc8230fb51f5641187d48fd720cc3f547e190661f823dfc8330f7d1f4e42187d28f43210c3d047ed909e1fb23a6c8150e991cee40a873a8ff720a4406472390521c8a3fcc83d1009161e40185868fef1ff42c347f38ff6161a3f8c7f90b0d1eb63fb85868abb1fc42ae47ab8fe615721a2c7ad06891e763d5834485771e7415d4177831a05da0bcc18d02f105ce0c681728147064c051417b831a05ea3b2c4730ec91d1e380874696fb1c148d5436385e20d8a02bc19300ad2d6637f92049643065c8f74b11858a468257fc48123ad02ee0cd80ba816b066c05a40b9833602e205bc19b016d055e0cb815682ab065c0aa415b832e056a0c4c195031106160ca81848ceb1c1c33a46738e0e19ca338c7070ce119be383866e95df1bfc8944131833204c2096c19902591bd638086f48d671c1435941af833a06ba0d9c19d0365061e0ca818687a3066c1e8410983320422572c53901ad2ab618391b68ef320cc3bc47af868a161c8de87ae8f4b1e941a24a37868a1ec43d74a238b66114c1cb4a0b807e029c0344461814e023a22dc0a7011908e6230858d08b508ce119834b047127f633c8e0c8f23213c3c849e393c6396a4fdcd25191a186469048418e02169c381915c8eef21046db8777052a37ca41dc7050e02026c588883b0b7a341a4f1c6791c3121063bb8293052e36ea41dc7050e022c4461a4813907a204a41aca971c6120c61fa83dc9043185c50380771719205e61e861718711fbe572804b13f51f161fd81fd0f4d1f061cf836e8f4f45cc0f747978c3a186c04d477d80ee01e45c5477b9706285a3b8c18f018e0ad408f47658dfe09342de865a8ea718841ed87cf102d1d1e2b186f48e6f04a407443d18916098c05c43cf879e166c1e84735890214d42d246598dfe19620aec19702b91cce12d82128e630bdc36a41a38ae20cd437a410982120b040d147118b12163421046f789ee159c23d85a48daf178432546c78b9e174401c450d86d211b420044c78b0e305c0bd43a989d20da41d444c582ee14343f7876487d3064c025852f02a50f8e0c782f30092054a1b1c6fb0a521b5a19dc0bf230508062c38c150235068e27d812c82b302ac0ea8038829b0adc0e941198b5e1762080c7350f621f1206cc82500ff20043994057849e11dc050402f823216dc8a487030e021c146a386f706c616742cb858f06ba0d5c1a78057003a01fc1de810102ba2d7c0c7802f15660ae427986ab106e20043a3811d01de13741518796805f1c0c38083572292165c1b1810102ba2d7c0c7811900ae01fc1e3801d0b6e1c146a389bd0b4216741ae812d067600bc01985a7146e30dc34182b70182001c06c804b1a2e1b1c8eb40d9813611dc12786f70b42165c1b08357014a1ccc400877d104a074c902819f0bda085c21280d88203046402b807f003a16dc8a487030e021c146a389bd01361bdc1b1859d06c20d741a7804702022acc096802f006628dc61b8193049e11dc15b80a501821ccc0038801007e1df4412822f03a219641118ca28203011c02b801d023216dc38187010e0a351c04d86f703220ae427986ab106220cc3978101241228da080c7030e021c146a384f30572015c00e8191023216dc37b86ab106e20043a3811d01de01fc1de83630b3a163c1a780a703122fbc07a83e280ff046402b91490e061c14383835d06ae177c0ed914a80af45241b185a10b3a0d740988057029a2a5c1e6807f0e021c0c4de80c109b6001c080810e829b015c38187010e0a351c1b1835d229216740988ab3057204642db86f709e61aac41888330ff6064404d859706ae068c0a683891a4e11a4341848f1a7e152c2c381590a4a2d7a0a6c7010e060d8c1ae91490b3a04c40a68ab28347015c2ce85a102db2a5c1e6414d8e06) (ReplayFast.packedGroup 6 0xd3c2ab84690dd621543ed843500de01f40c48bc696ef383c72b80d50e0e1c1468787031a2617c40b689e306c20d5c72082131c1203bc420834f190a329c11a8427007e0e5c216d12708592cbe30b8619194d1dde2ad83210f5d035607787050e0603542169143229910b6381835d069e10b4003829b0eee258255dcac701e6290a51dcabb01ea28ea329cb2f178604cc66b40d581de314467180d516ee0d841ab8e41042616842cb84211cae450467f8653106b1c1c3818ae7178a20d466c4bc58e0e1c0c5e485f1178a04cc5984ae7988e2b9c0998b7899ff1a3c6ee46539c8216842cb84211cae05b470783fb18121c6c3294b7b83fa46225bbcd0519fd2ad655a8b7b026e2dda682ce0902d933fe0b688410b4200fc2c7845d072e0d3c38287030e020d5c341848f05c21b12676c59706ae33ac00380bf23c933ae381870106ae0d3c674c5ab22d1338e077858f069e061266dc0a7006d326672085a10b2e44dc210442d9cae1c1c1ae834f000e10b414d8777120e17c44ae442d9c82001c0ce842c8eaf1c643ab415185ee14c40a884eb10921b4a628c5a10b2e390472b8097189f2a5c20d4097805e025a384c65901b2028a328c3f7194d05b6384865102da37fa50fc219194d05b670788410e0e1c142d0859d0bb2175c50f81db02d9287e7208e030e0e210438285d7073217640de836106ba37840ef81fb078e287c6fb49f796da306c03b89f6989b338c0998b56989720243e34c0986c20d741ab834f18120fec6c083f71813390471483f91b112ca60fd8a1f87ee1dfa4fec1010755278e38287031a2617c462a483ba3761fca04dc7fb0bf500be04d85ef005d20d62f985f119b51f2e01383fe8e3b089465346519c8238543e585b71c821c1c38185a10b3a165c3288a9708360f2c38e85f30bea340238ec7070e0633a42f88cec8ca735dc0058d4e8ca316dc2d0859d0ca22a5c1e546518ca21c143e587030d0a20d441d8e3c8ca31f2c38287030d0a20d441d8e0f0e0e16842c786510e3a194c30a842908ae33c2329c707108225fc2d6865319d20de41fb85e71c551c763e587050e061a1441a8e4106c20d5c32785bb0e3a313c8998c128e3b20ec38287030d0a39041b083570bde194c62591331811194e38287030d06390442085a10b2e106c25f871d1cb616b2328ce410e0e1c14381836106ae33fc6268d050ca2194c10985ef008e33ac03180611652287c29882f70da6211c38c8015014120ee72087070e0a1c0c2d085970d1e33fc68285ef152e106c67548359c821c041b08357107644cc62847cb90821c1c38087cb0bce190c3208219084e44ac70747cb906a1f2c2d0858f08ae278c7078c9922b210a44fe4c999c821c1c3828d210c9e385241acdf31c92395c3e583991c82210438387050b42165c41a8e5322922a5c1fb8c990e3a106c04b8d0f0b5a186472dc5e71cb537ce33c87091be5326638387050e06327c64c85ef0be244a42138ca69ca7210438287030e0208647298395072616b421385e7229e07c41698c870d89453e3c1878910261f3c1ed83f7239e2a5c7154e579c82385672b86791c29382642087070e02179c70486408f971f2c284914d8e061c048a086c4a2731a3c3744e0990821c1c3808361069e114c2f3822f0c8536ae5f287f09adf165c1ab803f02b51f2e2db85b90b7e44e404d8e41108216842cb858f0d1e38247248e3d074635bc2d687cb0bce0fd42108e5b08ae45643a98219044a45146d5514b905a46bc3744e098b72026c3478e49108216dc2dc85bf227216b404d868f0732481c2f38e08a2731c1c1b0835d033a078447d4e099cb644a421383df0fa21c4c381870122721b1416981f10446382289cc841091e0e52899c1ad041d44ae38187010d821b0c28482d322bd44a64208392a24f1c1438184910d053d0e1b7870b0f0139562f085ac994f329c1ed4e5390821c1c3808361069e16ac895823108a61902725c8fb120218644734e43926a185c4974e418e021c0c2f1915c9c730dac3f849fb96b2036402b47978f2e1c1c382870113f52e7654280f51739328632a88548da328dc42586d08f2f1e5c38387050e02326430b8ca0987f178c4114817902e30fa71bc63f0de938c616186b29c4b064c3fb87f30e321d0c051833d023d388e0ab815b060603a270fc53f05fa056a5e4cbc902662cca70cc331030d384e1d7837a9c1b030424c4ded86560b0414e4de9801a005c7534dd788520f6a6eac6d31b970dac8e84dc187ee0dcc1ee849f0a12126a6dfc1db077a349c0d7839304ba33526dbc079014536ce060903a9b630c9c1704daf893e12626d1c5af0b59305e0f98c169b430b843654d95860209441b24d858b660e4a6b9c43522ee19626b4c6810d91359e24186769ac30fec1fb8f429abb0fec1fb8f389a8f14040964d4384ba19ca69fc1db036134f68dd86aa9a6f11f41c94d31a3621baa5e5c3a717951e163c283dc9a5f1914131809083b3076413dc27b036101460fe80509a4f076c1de85da994f329c3e848198e2620621dcc4db23e60e5423d83b89a4b0dcc24f849a87730e5424e83b919cd345e24d849909a2339a68ac43d1919344636486c3065e1d1a684c43d076a0e4a152c95905430a941a482a09063142441846e18d9a1b843604d07896e0dea681c3b50772339c24e849b09ae)) (q (ReplayFast.packedGroup 6 0x13b46a588bd15ba44ac5a9824f0fca1d0c8cd811f04f20074013819f182e2c9245ec02504960e266d4811e85ab065c8a18b57032a2b241898a450b460d7c5aa82b909e622f433b8b5322721ad41c482e705ca0b545768b0315f22b742dd8e109617011c0524af986aa0d7c8994389832e066c4ee8477049e13cc15c86fd031628dc3d2834510721d7403f86ab1a2616e42dd8b2515f2065c0cd89dd032a2b242cf85a30ab215540b48b3b1696028c1c4801d07a52be62c8834d0dea065c56e819b13ba0654564835b0d222c2c8a68af9237e34ca8a6c35b06be18ec41181e0a273065c0cd89dd06be168c5228b55057213cc45e867716a6093c37e819515920c4c0c583e50ab60b5c51b8859227122f60cb8b550dfa0d540ca8ac90626066c4ee88bd0316168c1af85b7106a1aac339883916a6093c51b82e705ca2bb458191490d96169c89985d8a29316441a68e40a2871b3436286cd0b220d3437a85e70d911fce3f991418fd6133a5d8c18b22812c760cd819513ce093c5d74a4f832a065c5d88135163928f60ca8197033228f409a8a4ea2831ffc41b86a6a277015c0a1811a94af04cc2988be2948b06540cb819914ae04cc522512b8b460d7c2e88676a253028c893c7190f39396e29c91e4946b14e451a4e5783f2069a729c2c701c2392628081309c8320d437a410b821615ac0c24e3d807602e264cc063193102ee12d80ba9c6f47d41ae8d849c5f0e5423d83969c57459c0f74e2986020a1270ac30904a20832707c3f108f20fca704c5e30db21b22427c5350841170e1d381cd109e170c3b4c7f90ed1380e314847d0ce937fe108890c978711e42d0849d1786126a6fbc4ad06f537ce2f483f29bc307e48ab81ab1bbb1cec3b64dd98b620ec42ed4dd58b46166420d8ccb8336065c0334cc786b606541a68199053a04325ecc1950332331c5ec80f315452f760ca819919962f740798aa69b7b066c0ca808e9b7707043bf4759832a066406087589b5b066c0ca808c9b531d0c3f24d958ab60c840bc4d8985ee1b4a6c0ce0b0cf238ba6bcc3a7073e357a6bbc209036535be1de8392842b37ec14b8dbc842308441a982149adb00ec01a84f7091208da6a7c24f08ee19626a0c3310ae218bc37a4d39857213cc08e81038206028a699c075063a05ea690c4710a4e1fca68bc2bf04a6079a689c2b90d4d343e0c08327030e13642b2849c840f13f427a83948407081c101816c9a170fdc3a94d0598c619d424580389a071b643614cff8bd211341f7473d8e7a1eea675cceb19fe10bc21890ee99ff43ec21590f499db0cd42b8818699d73ee47d884291f65339e28184ff06f5311e1998c4699c719043258cd984ae19da1aec55f06b9335e32785fa999b0fe41b74c9f8ad6386264cc54302b932160d982c5035d319e0eb81b08ea31d443e84c63890e19d262bd0f1074243aa628c1af060206c2211c47908b9107e2118595083d313e1d0836e988f15b471b4c178baa07a2604c5610ace12725f7c51d09390d7627b835c97db14d420e4be784b20bec0b64bc99b9a050c6d64bc78b4e184430684830ce92f162b58182978713d45bbc567046d2cbe28e83f0955f0fdc1ed4aa9864e15940c24a97807e029c5058067146b0c1c8f24a338c82021c32149e389f21aca420c4bb025920d62f38da28b0715f42c08583062a37523efc30f055247423d8c2b30d4d1e6e12486568f2f141c16781308e6b098c05d470789ee141408847058a0e04b2312c5ff0c4a19ca381c6770ce6171c8c0470183fa014442181ec8def16a42ec4699882e0de22d2c5af0cba191229fc5390a7e126a2d0c5350a76126a017c02f1b2916760178d02877300bc1dc4597805e2fba2c7c02f18ad0d960178d1686c300bc673435d805e1cd21abc02f0ded0d3e01787b0846f00bc2d2416d805e0d9206ad16b034d00be3cd802e812f08dc1b840898b86305c2fd4055888e0fca017c7030e020d5c1a78ce901aa00bc02a816d1c1e001c2c7803f012e302438d837d02da21042ce835d09b647cc25c80890262043a04bc16d10820154003858f0b5a34141b083571c8200fc1098d6f1cae035404b802f1c1e1c1c8f9809d01121afc41a8d791bb207f45978c528b1f05b4704816d108200bc2d0858f08ba47ca06ac0551a0a03546758c98885b23fc47d85f111c903560b685a10b2e390420d88410b1e11743ef839280ab0304017c02f22b636ea017c7050e0603bc06a802f0d3234e421680d50d321c143818ce317da05b41b083571c82395c4f187071a8217cc63382131c120d3c01f80550f2e08d451a8da900ea327a34cc02f1c1e395c4f183f707ea03540b68e4110821c1c382836106ae17bc2fa89b51a66318c1098e090b5a1a6438d8e2b0f2e449c89d469981de03544f18e570b3a0d74097869901de1c1406a870713c6395c2f78ce317ce03cc5198ccc8e3f156c190871e8d331c1c3828703155217bc557402f9cae278c0178699152d2cd619086ea952f278c72b8a971669278e72085a10b2e313c4f147978c2a03542d0858f06c20d3c22e82350f2d278e72b80d50e0e1c1468789e306c20d5c72082130e06344c2f880971c1e05b42d0858f1c122cbc5bb8d0b08ba00fc6768067014e002c6b64b779cae025c5bb831f1c1e035438387051a1e1c0c68985f102da2cbc077837f0b1e) (ReplayFast.packedGroup 6 0x13cc0ba85250316059c1f2854d0ffe20dc3478d1282cf16441a686f502ea03b451e801f149e13cc0ca8197028a2af4292818b042e1ffc41b82b90b460d7c0b3867702d716dc3554167832a05140b58ba90c2a05d40768a3d003e293c2798197157a14940c582170b0e1d2411387ad0fb20ae4467819b13ce167c2d18b1d02ce194c1f48ba5003a0f4c1bf85b3086a01e45c086350b5905ae0ca8145119e05aa1f4c749044e173210bc0ed032a0514467854b175205a40b5c6330c7216b20b3c145032a233c41a401f82ea06540a288cf01da065c0b58167003e153410b4175832a051446781970b460d7c37f86f9175e0f948a4867682cf06540a288cf032e03b451e859f06b613b42788bab174a1f941f281750d66059c58e8195175e05ac0cd89e706be0d342db85d516ca0094052807f104a196430a861904622e020bac1950336279c0cb8abd0b461664023804b02ea2e9a0b3c5a306be059a0b5c1950336279c2d1835f08ee11d45d78ba502cf173c33b401f81da06540cb8145157a14940c587ff0b0e21243a480ed032a065c0a28abd0a4a28f40ca819b13ce065c55e8d89176619ec33e8bab17220ac400f414581da28f40cd81950316065c09a854f13ae05141f286f902d62c6c23b83e902ce293c33d867d162e2c0428f84ed01921fc48da84a682cf16640a286cb0bd6169c0cd819701da04d44eb816b163611dc0ca83e50df2153c51e85a3057213cc2c0850b0b722c4c2bb819701da04d40b58b1b032a05141f2868f02cd142e0c58e3f0d56142c41d45818d46066c0cb89d7163611dc0c585a30b3216dc2eb86ab106e1ffc2bbc5210a3e2c548a38b1687d3051436242d58bce1b2a0b5c19701da04d445881658b460d7c0b14145832e03b409a88b10b460d7c0a28163163505160cb80ed026a22c42cf859106b60d340b28169028a189452741458336065c09a89d715e201d423b86ff0a9e28f40c584f3028a1eb43ae80f11a6505160cb88b10b3e066c0ca85a30a46147c58f8b17106a1ad40a285b30c72024c6cf85b9096e0f2c58941698b220d3437a416581da16441a681650de9059e0768a3d09e60ae40cd8197026a275c23b86ff0a9e2ec20b2c1350c6a18ec0a2c197116216b2076c0ed12de168c1af814519be058e33988350ced05362ad8b34828f20bc3554145833203b4546814d19c213cc15c82d5032e2c640cd8a15032a2eb40c5835506be093c23b8163028e0bbc1798145029232a462483ff004a44cc603416392de0664546819b142a06545d681970642059c0b1831d06320f9469c8c791962452400e80251a2e301a0a3c16508ee093c3d78345028e052c03f8cab00ae058408d4165849e05ac0b48165068a01fc655913a829b0b54076896f03322a340cb819b142a06545d68577029a0ad41588c07195244ac3f28cdf07ca11dc2ad8199151a065c58c8195175a062c33f867d19ba313429584ed1b550b56076896f032a2eb40cb85a306be1bfc37c86fb19be0f9462686b50ce6189c2d6414d81da16042bb814d03322a340cb8b19033628540ca8bad03160d148e88cab06d60fa460380250ee20b5466e43e981da16042bb814d0336285489583e908ee337a2c0c96f032a2eb40cb8321042d15de0cb80ed163206545d682ef05ee32a433e8c4c87d306645468197163206545d6818b068a4744655836b05aa337429584ed018e1ebc0b2811a85ab19ec62685310da505360cd8a150496093c603912b19bd03b60cd819503162914076813305d227bc0a685810afa13b427884f317a62eec5f082d507d215dc51b824b049e2dbc5648bde8aef0654158867f17290fa60ca884b0cf62b7216ac19511b6065c18a82178fca0f920a6c19501da04cc46d819b13de0ba4522819705aa2dbc012824b056a15dc1f283e917be11dc3f28be10b7605340528d3d0e5d053615a824b004a06540cb835506be011c0248143156a047c10b8745033e32dc0a643e9833606544f7818b0b460d7c339862d07d22f3c0498b8b08d61df41888d49225115de52282b50336065409989ef04960094174818b0b460d7c37c8315117a28dc1a2814310b201fc052857708ee1bac5ef86150ce50b560ca80ed0266291416a82b905622f845ca81950266236c3f2867d0d891f962cf859106b60d34312ce410d650b560768133032a236c0cb82d506220c545c583e50c4a1f9431a86c88fcb0d7c1a682308c4b16441a686b52292453437a43e98b460d7c317867285ab03b4099819b032a27bc0cb85a306be0b541238241049e2ad45c58bdf0c4a19cc31786ca85ab03b4099819505aa2e54522819b13de062c1f482e90fca1d0c51b884b14ae1a0400f8bd285ab062c076813307d20ba43f28743148a031416a811e803f031c00f811e94af03b41748133032a295c56ec6d317c52b262d1835f0ba619da329c02708ea173608f814301490fa60ca86ff0dfa2f7c8958be085ab0654076813311b6066c4f78a450b460d7c0138bbb05aa1bfc3818bde85ab03b40ca8133148a066c4f780271776007406288db05d2167c0c581970b46166451b83450fce13ac1f4865305aa2f4c1ba83d5083617344eec5eb0b590b562d185990a56054c023842506ce12aa076ca4506b6066c0ca818b032e0d7c0cc8ac913ba0c4c8a18b5705aa19f433d8b0301da2d1417282b10192)))) (q (q (q (ReplayFast.packedGroup 6 0x19e41d29055002e43921d2c2dd07ee19e406180010c9e362404481f303fa0e9c0d983a5205e3c64756827f0c422be421780a71ef90e9600080171e823b5413f8af9014e0a2e0088fac84d7376c14580050b5a19e4060901f0bce09ac842428b9bb603041fb80050b5a19e416e828b0bce4154327808907320e4c2138621205d0a2e00285ad0cf2005c13585e721c909ae1fb86790c9e02241cc83a50726109c1ed87b30ea61f243e387cd09461fe440487930bee17ec17a81f303d61b4c0d981af108a09b40de91bb04d6170414586a69bff005c8274ddb8cf20304827801721b11886111912d10321882044c36f0f6a1edc3fc87fb0111373e33c8ddb002e373a6fbc3f71ba537ce37e850a9bbb19e48294ddb8182409a5d3cba720b1373e33c90929b7f19e48574da9a12e19e4855416f8d5205bc1d54da38cf23e726c4cb451adf45d42fd4af188262bc26a5c1fb03d91cf61fc873c8f672abc3d991349a9319e48714d3d8cf23f723b4c76919a5349e11b83610966125a414c3f71051348633c90d89a2f19e47d64d138cf23f7a684c6791ed91d6e3ad87e699c3114421f823699bf301c0fd8b1f963e1e0266ed0610cf241a266dc2691c5532f63b78829a2de1f3c414836e996f41b465ac67920f91d461ee8751027d32c61a5820e995307fc1fe8ca582862e4c1b94c9981360dca63cc42f0ea52c7e385836f10121d9c58f4c4d97c62c62624c0172185305e16e912c980f07ec5a24be38b26166c20d8a9697c303048114bdf818240c25e9c0c120712f3e06090369777030481a4bb3818240625d8c0c1017e3f8a5d7c0c1017e3f925d6c0c1017e3faa5d5c0c120352ea616e826a8aef15dc65a811c8e7b455c39e8372974f19e482f4ba583fa014a5cac1fd03dd2e4e65e80529723030478a4b8f8ade06125c5c3fd03fe014a5c0c1c31cad1d263a4884a96ef074406d88268f830ff43e041a58ece06925b7c67922112d9633c8ed496af09cc0d44b5584e62d4e0fd82dd1c552d2e2578496968b0b740f74b3b873e3b0259ad09b0392421a597cfb1164b19e47e6477f806e00d41cc81bd0efd2c7e2fd85bd034d2c767d786791f892c6e7da86791fb1033e6ee80ce9633029c66d868f8d1e00e258bc12b0069026e04d87b6962b09540b64b0380022c0a589c1fb0bf51b861b987b50f6e204c3fd861f0dc217da581c0a7228a023c580c33103091e163c287b6825704ac096850500712be603280690a864792578c419046d2bb612e826300d12b76180820e959b065c0cd80648eef06343bb4ac9835617f43fd876a95832b940354abd864605b2420c40710812ae61a48188956b0fcc7078b7694f732945c780f514f52a3629687fe94fb3e1c7c484291f0929365268b9301e629f252bcf7505ba3dba526c0fd01ee2932527c4291f9d291612a80b8947b082c102816c942b13ec01d4445888a0fcc71b83ee93df14cc29d83f093cf134c24c49d78a3a1f0c5e183f2917b0ef41ca40978742070404b4841881e08da41dc257045d20be3fd87b68eef1be43bb43e98dfe0fa2285c1910a1503b60c980ec903f13ec420471f831a1c7a40ac5b11b7d0ee62d883b88e2b1bf438a45d5861e17520b8c2ab02e11f960c98d208fbf0b943ef4597803e165a3afc2f70ebd194e12786528b9b090c2e645e1833a37fa2bbc4f30aed062e23b818a897f14c46c441e5897e0dea0f1c1e506b2078a1e1c3c31bed16962f085a48f8717ac59747a983fa07b23bec5b11a4d1dc62d98d088e6314c439847578a621f0a085c32d02151cd61838c988e3b16c46b7470589161cd2381c2cf0e091ad60ce917086e30e9c1b8468f859604b2329c477014203640c5463589de16e4354463384a208ba312c2430cb1175617282a90f39173630d86588b0f0d641a9828482e30c7c27380f70d3e06d408e829902e21cfa2c1c591069a16bc37a45818cb234f440f457785721aa22a6c6390de912ae08f84ab236a1d02292c2270145142e27982b90f510fa623b881516b10f9602083f0803f382400f43158bc2368a16ac44d1be5085e1af834d045d062e127865682eb1794020841107e105a63ab80a482cf076c0d740ed856a22f200fc01f01d9059621581458442329a076cddb0cf2373a02bc42f0e39007e02b82d501da007c09c813700ae179c0a28197032a05920a2c197033606544e885b30c7618e455b8093158601e46cd801b1b25015e2c8834d0dea464c0b3819701da007c09c819b032a04dc4e88145159611dc12786ff033228e4452818b00ae2b3c29182eb0da621243ff84ed09e62b14566867f0fca2ae41f282b10b05015e0b3819701da007c09c819b032a04dc4e88145159611dc12786ff033228e4452818b00ae19f43408acd158a16b415c84f30a3e1ad43ff83e5062a0b5c1a240578b320d540b3819701da007c09c819b032a04dc4e881451596093c37f81991472062c2d1835f069a2ae417282b102d20f9436583150bd60d1451b807f10b21bac30c8ab7046a01bc02b80470842084c560804d1569059e0768197032a16441a6854d07ca1bd400f80ed027204dc0ca81970a9a0f942a58ac30c7218cc0b2c8a50b59051600f819501da04e409b8197114a059200fc19b032a168c1af814513ce233c00f847708ea2ebc3818ba4803f06540a280ed147a065c55e801f149e) (ReplayFast.packedGroup 6 0x109c50f8dac8eff066c0ca835f069a08c404681f31bde1dfc61a4def9bde015c6c84c35a352015c6b58e051912459461a51a99b4e35446c98c4584463114644477f83e61dfa8d2d1a11c76015c6cd51a19bca369c6c99199844610a46534de58856015c65382211c0936ee0f98de50efe36ea71fc2e1003d1dfe0cd81990efd36ee6b18de506b60d7c0ef8dfb1b760e641d383a11c7e4664719519f8a8a05728cec25903cd466e1fc8dd2a33316c42ed5193808602528c8c6b313c613fc24c453d8a7a1b028a1c501228546367d28fab08523e8a8c1c4f50a7a08da8bfc349068e0a120c1c32d0222060a650c111030904b616380dd025927f627780290b7e27f405143ab87020eaa2c2c38108690ce62c28341067215ec30b865919421baa8bdc6d90d0945e68b99179000d37ae2d3860a9b0f074406d8838820b0cb40824d7b9af637ac0fc8d86820b0b040825179910e07ac4445173911e001a58ac32b162945c612d820c9af707ec0fe8d7aa2d3233c003516784aa08ba3fec2fd05c1150e02f85428f731ff43dc86aa820b041414f514f8916453a39cc7230e7145761d981e4a2b70c0c0ae51598966126a6b7c31d02f12af615e8abc97d735bc0f64a7b8976126c24c855f17d61372526ca4d14f5450e070812c93df27bc8a151558c96191c2d78676a2a7164c26e4b8f811a2e3c04847998f3221622a1c54302b5454606e91e4a29f098c05b514d8d161a0c281914985921aca8a3c4b70931450e27a8ab4a27f10a4329513b8a6613d42af8236a273468c2ed43058d060c14142506fa0de0dea5f5cbeb0d1144ce1fc83dca25717742eb8261238544a635885070222442608790ff865a0a72857c35d08120d5c1f9507f8ad21b2a837c37d06ba126a82ac561046d40562d482c505921772809c5b10b593fae14181b09fcb16c485943e983260fa238fc6f90e3d275e2f589d68ebf1bec3af45cd88d2173245ec5b111793f7612c830904253f1617d82e09f6b1b643604faf888e0e5a7d6c6d923513e2632e85d69f0b0b143444ac180022b027b6c0131eed3bde30586270d8138de36c860c9c2f09843394e118db2182a2cac595152d2b060ba841104122b046bb4ddb8db238243618bc71b9f0d2c3a34c678cba176a58fc68518ce2c7a669c67919a5362615f829c99bf0cd437a4caf807600dc12f81e0874b127c1d24c4d8db231347044c078db21a2a58fc4ff0d652c4e1fc8f3c9053142470447cd83f2395c8b28b4484d70fe40fc87a6837300148ca4155837207c2044c7cd000202240aa8829002e16c42d990c304d642fa414c7cd02aa02240008679002e16c42d990df04d643923e6c0c102aa16c42d9808900021f346d9826b179d1f362d885b30cf2415413590508bef40bc33c902882ab0554044449184b62b72044c5f70922022400b8bba8c43348485e45f7892242f4044c491017e022433c85f716aa404a2fbc67920fe124604483f70bee188424885b30b62005c0fd80c120762f3c58f8d888c43022424885b10cf20fdc05f862116a6337c13990148bef0fdc04484910b6616c42fb90c3217e193c5899061017e3fe4407881122de1f322fbc679092241a41fb80890b62337c86f449187ee02240fd8829195e1dbc40784910bed06de0d381b703d9033e06781a897971c4c60347cd8e52030406185ed06ce42f481490bf07ee44fc0088bcb06de3cdc7cf8ec707321f326c4c2231a951b8614a86e099a702fc0608fee8bef06ac2fb85fc98a717ac1f94815a2fe05ec040c08110b1188e33c90548113022462986230b6616c4353d0ff0cf24492311cc53018202240028cd30d4e2f8481d9037205200342d686231d451a9e6698c530112001435385ad1b12179c2f6881500163b7a6c4c0050b5a179c87f4cd398a603040028cd30cf216b42f390548efb19e482846238e3a188c3be4cd398a6022400286a70cf216b466985e70bda20540058ef699a720f48924c85a0e219e48404c83a0de19e483f4c5381121a9c30a80c10bda314c6419037102a3a8c00690289907002c00b90bf102a3b1a629c615018217b433c8c53205e414400688151d59314e00580171daa205486f46a79b9e1a9a626c6c118930ca437a4b318a82109213fc27f03651f2634586830f670b244f144458bd211123a9c0050b591b8680f829120d117de36683a584da1a2a0acc39919a502262fb808900021b842d385b3074a385c0ac46e182aa02222fbc0890cf200040aa85a70b660e9472c8158874b0004135c64f0f860fd42d3851d07e6109c1c78497093e1b820acc51d07e6383c1c78443092e12bc6934155800a2772044c08902aa02fc5d880171ff105560448679017e030480180171fdd022613583a50f6617dc2d987c90bee16cc1fb85b70c9e02241cc83a702aa2ecc00b906082ab03041fb80c30bda0d9c6248ea32052088c3a9842f1eea05643e686711722107c641814304622cc41a3815498930fdc06185ed06ce005c76380111f3e056433887cd083e3cdc0a181fd1662314c18381548f9b030462645f7800a16b42fb85e70f9331246d945f787ee32bc24885b70c9e02241cc8393084e0f6c3e388090bf617dc0f986cd190a278c34147b384d61a9e5f08017210d0e961358bbb002e42f2135cdcf1bb609ac1d286218cf2030483484a3802e407a1d2c0c10b66)) (q (ReplayFast.packedGroup 6 0x2e745ec4a598b460d7c33986750b8f16c48ca421783d206540cc82170b8d27fe0f489ff1c09292e0f4819503322f7407e80f714b927fe14b8e588fdf07a40ca819917b203f407b8a58842f07a40ca8199042d1dee0cd819506be0d3411880930ef6364a0cbc1e9032a065c0cc88af110203cc452406d83d2006403647a789260df23c7c84f18ed1dee0f481951bf63734702842f02c208945c24759896e007e2ff801e87cf06743c7406d8016357a00fc3e71b0216642d1806d083a007c01f89ff03d10f9e1aa85990b4601b420e8d81069a0b842cf819b033200dc1f387a70836178c3ac83cb006a1dec61f85b31bb51dee1ad835f03c1171e5c480f314e901b6036877b1496016c03685c71afe382c0cd8195032e0d541a68a5f1ba20b8416e87ef15cd297e03681fd1f5a389a2e3c19b032e171a036c5ff00d9292e02187c2940700440f449eb83d2005c6c940f18b8a1aca036c06d03d2005c6fd406d8336065c02d806d03d2002c00b85a306be35f46ab89eb07f203c40fc81fd1bbe38040ce85e302ce183c8c5867493ff002c0088d5093e3010c67f40f183d206540cc8a6d01e22de24f5c1e9002e00646fc48058442240a3d3c003159908d602d835f069a179c11a803f1599160e05f85828eff2a1c07a8cc88eb3066c61a41e9879a07a231ecbc91af9153631e854d1bf91afe5f989f1004e297a34ccbf7183e01f45b9463d838207246f342158336065410a46379a0e1072300c3f51ba5007e0cd8197159a007c03345ff86aa0d3428e8e3e8b8f016c0364583832e06648d3445987620dea208c6bf0b590f360608cc6874b0e9465980f5172d0e9607b80f3177101ee5438a830d262a2a02dc05b074a01ea02dc05b0002331a1d2c01703d336e433c8dc682cb0a4414b8e1c80f737c433c8e0680b701ec0cd8195011a016c04786370c7a07a203dc16500f638cc00a8d9c842f03dc07e8a4a80f705942c885a308b20d34319807b042e0fd46658d7107f231dc6cc421782ca0d3431985910b46116403d81f3028a14243d38d8f05ba365a03dc07b0856004c6fc407b83e601ec10b8073194d085e10b83f519960f3210bc195032e2bcc03a8ac280f7066c0ca8a0300f627aa02dc05b074a08242c885a302ca115c6de835f069a08c40f9819b032e085c8d284111c7638146d38d8b085608842c14411a34a0d7c1a682310336065c6b184111b2635c4111858395e6012c501441186be0d34118819b032e08945798a03079b012c6be801b1b050e961aa835f0426066c0cb806707ea16442d1816508ae36f40f983a51c7639146f28da6874b085c02b91a11b35085e6fd80131b39059602d883d0eb2059470280171b85085663689ff00ee2dfa0b2c16506be0d3430a8231033606543ac8217011a085210bc759069a164430a82170dea169c0b2835f06aa085401f821305c2340a10bc16506be0d3430a823100b6066c0ca83550eb230fc1098215007e023210acd93002e36320f4c82300b505962d1861500b60d7c3ac81650cea350c2d885ff104505961a685910c2a1bd411285a300de11741af823106b606540cc82a3042a29c45c28c6d01e6371c6da82931b71016e0f9819b032e0d541af820f041a180402d869900ce000c01f85e30b5a07a410b85b302ca0f3210ac35b069a0a8c0cd8195085e2014723821518e9085e2f185ad0b3e168c1e985c70b0507a60cd869906b60d7c0cc83c703d1016e3bf860106be0d541068047041e07cc1ad819b032e06640338003007e178c2d683a500b607a60f0803480b7085c2f6859f0b220d6c0cd85a306be07a41ea8b8d0822116402d8d911aa236746cf8d9b0b8607344f9913f18152e362d1835f0b6619d42c1c6d91bd50f368d48d90874b0d7c1aa820d0c02066c0cb8067007e083c2f180030b5a085c3bf81f31ab60c545c685830a121b6436182d30b620f341d28d63230e0f7a6b1c429085e366a6adc19b032e019c2f18003186b066401b91d500690f367198d9d0b22168c22c859f06be0d341e68d630742016c41a8234971b0d7c1aa820f062a164450fc5e318991dfe300835f06aa0834665803f0ef736640098df48c030f9c1af8355041e083420b86011ab637d41ad819b06be066401b803503c20ef400d8e208c030f9c1af8355041a083c20b800d1be915360e681c91bbd0f9e1b3859106aa168c2cc835f069a007c109820d083a1804304819d07ce0f844ee854d0d810f9e1aa835f003e084c30085990b460d9c20e83e70e2f000428e83f287cf0d541af801f0b32168c1b3841d041a06741aa834d000e0f9c71f445f8056272a0b2c0090026355a02dc19b032a059200fc01f00b60d541a68e3f04120d9c28e8dd4882335e46b283a11c690e962d1859108be0d9c2cf83cd0336065471d8d6b1b4e0e840b2cb8302ca280403e89e882cb066c0ca877a803f007c1fa835506be083c20886071b7505161aa834d1c7d007e2cc85a306ce0f5c20e805b0836181c3048601041207cc1fa834d0efe287c319801f084e05946ef81451b2105960f983db0f8e1d9c38581ab074a0dca00fc59f06b6169432285b30d6605945c681ef05a6007c28487171ba52e363c4878122de1d9c1b981ab093e2e320b2cddf1b2205946f14a1f8b32168c1b383d7083a016c0cd8195011e0fd42d1859906ce0f5c20e805b03e6) (ReplayFast.packedGroup 6 0x20c0868d65034223ac4768d63118935964838909118e358e13280f31abf04cc80c4d5b9ab606844838909121606d4132802b1d8d356e47281eb11d9355e47381a11205355614882931fdd3546475802b12a1350e48783811225340e681895901e62362693c005021a16a41c98379111a22444498897113222544418369070203f481f4d0381ea03dc4664cffa07e411c1d38ea699c322cc45d8381116d331e06480c5117131d635786b1059a0b3c01a803b091231d466384b70795332e29b819d008e08340ae8887009e2202664c0872391331e29b803b006a122458acb15032d32ce29b8197162a0f2a63ac6b10a6e0b3c166803b006a1224638cae7032d31b686686792171316e44281b51111310613990b8986b240c02e88aa97cf0ba417982ef18810b6616c855b17cd0cbe15f832e97cf0b74040c17701021ba25eec5550ab626c25ecc4df0a0e1ec44af40dd833a037414244fd800a302427e8bc98b1616340028bc3842a127227ec01709b216a427e839316f12ee6002849c976f005c7be4ba3897612625cfc587033a45fc1184b9d85820cbe197829c971b134c0c24b89895e12625c2c5370b520e546c28567087a065a5bfc005021e37b408a44fd89fa2de6817801b20952b9e00284990abe126a27ec4fd15cd2c5600285a909ae0e5c578c56109392b9e81785370b52004c0068f7d1d5a0d741db839709ae065a27ec00509fa2eda238c4710a5a028436a872d86d61cb2566c19d003a07040f188e8957b032c06488809577000c2d5840707de11fc0334a3d947a241255ac19d058e0c12543c005000625bc09a9168950706747f88ff31d163fd41d381c911dd29d60ce83cf14e22a0c75e8ebf073e29d2541c19d14e2072484483a714eb26042dd897e94e323ec47e85b911dd29b612c91c294bf067456e820f06121a120c1c183030d275e0ce89d694b3067484c909d07ee4252525cff703fa3c223a7c003033a084417d874e8d0f1a1c0a745e18bda07fc1fd85e0947b244406588a88a2b14541f8474f80ce096c107413d8f121d3c09e480389da0ae440149ff833a09644ff4a03833a27fe17d820c93df0b2c001806b00ce096401691c293d7032408f47b985661ee2302c309033a18144ebc25d041d262623283d90865168612882308a6f00142d08536918306740fd8f2907ee3cb23acc19d0fde3c6a2a3c2dd1e9514de29b87591182144c2a348c18eb214e4460471789d6053a29bc5370e2d2306002849a908322e41b488b48fdf07e40fd8f208f4f2624063889280970124025890c8f1f176c359477f805202923bdc5ab033a0844305825d04191246001819d00ce124403547598a661c5e00291588e0f06740fc90a307f242b22c3c19d0b0d1aa646085f51169170e19391dc877706742d485930b16081c1dd84f909ee13ec26a89191216221c15089070d520d3401b825f1f0a07821ddc5a9040e384c002819d12260e5428183bb0a0a24640f1888711ca1a243ac8707120e1c5c34b80f70b76411475685c3204d1d662d483950a0a001415e910905411c5e28288870a06246448980050e0e241c34b80f720a11aa60ce81e311ca16fc015863d9d9e3bd41498edc8bff0adc2dd86a88b47093c05144b9817e12e400f459f8ac2065a2cec0032315034e08781150a02034a05ec0bd0242043a2a2c545061647922ccc479077e0de22c8c4b7003d163e38681ee879b0f341f8805f01cd007e00f84988b0725dc2d6454d85f205b200fc01f20dd117600f8b1488b3007c2c74445803e460a1e6c01f13dd0ee600f8ab48767007c89d438b803e2af21b2c01f215d0d8600f8af086bf007c693435d803e33821adc01f13ad0d5e00f884086ab007c222434f803e28f2101c01f04050d3600f8d6c85ab007c1ae42a3803e2f0a14fc01f17cd00be00f802e846f007c2ce4235803e0ee210bc01f06c9085600f836083d3007c1ab419b803e47c20ccc01f069d065e00f823682db007c0b6419580860b520b2c061017505160d781b106f20dec303867f0bbd034e160813080f7007c06083b309b60e441ca807b06f602742d08479095a415203dc38b06f101b655d8b08803f17fc00f405b8bd61c5c5f7401f80f607a400f805b140600646cd405b807e016c566401f8eb2051403d859f079a164426e8599003e126403685a306b61acc3d384210db21a0a036c07b003e3314036407b86aa0d3471f82150546034c8c2801f042a01ec24780d30b5a0e341bd40d3803e14742c1834d079a0d6c14f81990336034c0f4835f033a000c0cb91c300b62b3410b863d02ca23aa03dc34d079a0d6c14f8199003e066c069835f00f616b40ce91c3042e0654475407b86be0d6c0cc801f0336034c2d481e700f508562f5801f0b46178c3c7805b0bce0d341e6835b053e07a42c885a3159a00fc11a845d0ef627ac0b2822104290a8e00f8c5b091e11620cac19503d1085e2a68d651aaa070c6ab4195832a03f407b918e832b07a40ca819914ce03cc5b6407b86b60d341e682a3003e16441af86f5046229646ec87ef00f6292c4ff8619042d01ee2cf835b0d660d342c886f503d201ec5ee8c7119922ffc30c85bb1c9901ee2cf835b0d660d342c886f5032a01ec5bf8ba3173e18643498e5880f7167c1ad86b303d2066407a877f00f629842dd8e508fdf07a40ca81990fde))) (q (q (ReplayFast.packedGroup 6 0x142bccc09032d09e61a482a7059e0b0c16482cd0d621abc63a801f0396163423f847b08fa0bb46b28279170a1bd44c289b912c60e262de863c84f31abc63a8349054e0b3c16182c9059a1ac400f81cb08fe11ec1768d65127211e41bc838904e209e44c289631afe18f21c4c19d1d8a3ae459d829312a10bb600f847908fe118c16782ed112509e61a4858d0dea185400f8c4708f611e41bc847d08fe31d435782c3054e35941c482790186147c6be89508713007c23d847f09e235c213ccd65023e1d043a291ad0caa09e41c4895115de25721c4cd650c7a35fc0e1886d124a356418b80ec839714dc0ce88eb110a23a44808191033615b462386f508fe11ec21e847d08f2239c43088ef11f60de418b824109e2009c59d86ff0c7a360c13982710711007e16682c9003e072c47985570aa2152c48088f70f5e23e20e5c01f0592072c49f85570aa2152c4a689430f5e25120e5c349054e0b3c16182c9059a1abc63a801f03961ac429b8549032e0d442bc89690aae226a4b4c93912aa099417089689137007c2a5855105860b3435786b10a6e15240cb82a7059e0b2463a81cb0af2226c6b5851e9137256c4b189590f5f1adc2bdc48f0d1515e60ce802b004a0f5423285570a9615e42448d51130a25f413286bd12c915e6434887f10ee099435e886a88cb25e42448870882f072414990b287ab2cd40e081cd217d072e2bd85790ae60014001819d111a222c44288950aae152c451889b0d7a1adc8b988a104ca0c3c17289390da62cd442581cb146d007e63a86af0d6200140ce82cd05920b0c167835106b21ebc00f888d1116221442d889508d60bb44498465110e083c1068063082e104c07283d50a3e2036014889088cb0b3c00f87af112a216c23582ed11260b3444282c911160b0c4468c750d5e1ac40ce85a9034211943459197072622440148a8317cd119616682cf003e2214164888b0f5e225442d846b05da224c161888d18ea1abc35880050cf603a4232851f9b0224e2232c537005222442408c7088033fc40e48ff485db0b3c16688850592222c161888d0a6e0014001819d06a20d641fa82ed0cf603a444b8ccb0802221c03481a102ba2af47844401833a0dd636c820e85db216c1258193033a0a9c1a8835911421bec178852d05da221c107820d0bda011c36a884710961c6451b80a1062e01bc8e4888885db0fd400185ab033a07cc0d0804d0bea01a43088f30803f1ebc63a86af0d62067416682c905860b3c153835106b2355c23288eb11d223cc430846b003e083447282ed048e0dd4478804d0a3e19ec47f84010bea3cf47a582931ec5147e4748537000a03a447a815d09da032429388a71aea20321bac5370b5212040cb83d507a60dd41cb88f505aa15ac2b484ed11f22314480851f0eed007e166846511e61ebc430846b1aae31d435786b1000a2c2c00f88f09617011c16682c911d231d435786b1000606741a8835907ea01a410786d9080317b41fa85ab0c16100447f44659616355c3d78c750d5e1ac400185ab033a0b24161835106b20d24012886910ce21c465980471ada21bc0348465041e17b4603867b10fa182c200c2f10a5a121c36a83d5108e0d9c3ea84009adb001400fc48107aa0dd400f4cb390ce0674106886303422cd413282e110d52c2e6ab87af000a0b241678b1518ea1abc35882cd05920b0c153835106b232cc33d8b0b11d623a447a8d8101923a3a585c19d12722c2c6c08d8b12ae032474a81c31d152c2e49c8537126e219c49f8d6d128211ac1258ed51d1a13b414a80c7023a22b43a2815d0e322c2a659c537000616ac0ce868b096e32cc240848707de182c107806902ba358c49c8d8d1ada24f47668d5d1da136366c0895310d22584457895d009603142f7875e9ac716ac30588e911fe23c447d88e5114e17bc3838d629b0306746c582931b023b126c5c19d1d7209cc7464939833a24e26abcd071aad35b60ce893711d218f414981c31d89355e2d483930f5e31d4357819d059a0b241618d6d1ae2355c6be88eb10c2009c59d863d1b0609cc6c08e8c9b073b5c1cf8ed89b0309cc1498e9a9aaf067449b88e91aca315e62b8b3b1afe355c7674d7f83863b241cf8eca9afb06746b28c57167609cc74a8d7983863a3259dcebf16763af26b8cc750d5e067416682c905862544477893b1aca35c44b28265127324e475d4d7186a247826b6c00505920b3c58a4d6b800a2c526b2c025005621b23d7c00505920b3c3d78b15897603a23d7cc750d5e1ac400280030b520b3416482c3059e0d441a48b150726341c3d78891111a222c4428c5704ca0b848b94d5b8ad21b0262bcbe718ae24e23d7c6b10d5e06741a883590f5e083c10680611ab5358e062875e9ab714dc2d586d90c16122c33a8197042a1bbc36047af86a20d2417087ae9aaf0a4c77a4c5798ae0e8c1d390e697cf067475d90970746426a541cec505263ae249ccec703863b723d7c6b10d5e31d458a8537033a0b3416482c306a247943d788b3115a229c45788b1115200ac13281a11d751ebe0c886b10d5e31d458a82cd05920b0c16782a717ce2a0c06280c7126e23a449f8939127624144a08245061e13c4233867b12961bec29887ae962b14dc2448b1507a52a0e6838a831aae23a449c893b00563a2416e8e8e9aaf00146ad8d572392) (ReplayFast.packedGroup 6 0xe042a881910df61eb43f484ca85331a7c18d82ad01ee1bb43cc82988ddb1a7c3764b9b88ea1fc25a4c38100ee3f323a4c0f501ee2e6a1b1c38119fd0ac6158874906c52cce0c9818f13b52cb65a48b2d0a5214ac5994b2d96922cb42988d0c9693149c296852f1691327e0418c9e9c0315047004e058dde1acc1ac86749c03180c20d4d8f863a363a6dbc1a118f935e60ce8d6517e10f4e06280c71281072e08b83d30395355613081e09a6335547f14ce38b5616a4671866e8fab119c37c85570fa931f65fc8b3b074e0e8485342b189da0ac2637c23f004a36da5fccebd214207248444bf19d2a35e47454a8f86d2149c25544a59cc239b40e18e6288db11b429384a494e71be46984a658aa2154c6104a2d89d213c453242cf8a0e0b3c3594a1997e20c6c18b8bf88fab149c27487f70faa143222fca2d08be2862516c029004a2a3a507c03d18fa2fd45398c6f170e281401480f31d4e3aac1cf8ea493db28b44f689cb141e0c7c0798d8e8f5f37f43d78ed29bfb07040e18ef28ddb0c6c3764d9f9b3e133a6fdcf5b03f63cb26fcc5530df20c6c34f8e2d23d501ce19086e88043008412080730145336e1338cda9beb13dc27c8f889be315a46f24def8906065a6f6c5eb07d5379e21f83ad072137962f18fb49bc7010c1ad4ddf89ae12c40cb4a3580ce28d40344dd98412104c7d6457b8d7615ea255c4ed095536ee23d8489011d16661ca83930b3236ea6eac53b032d291623f8a449ba331441094dcd860e2c826e3ce730cf239923ebc59b0fad015602180548a671274103c499072e38bc2b08533040e065a3d0c2e504ca1f7c3d082de82370ab407b811a8f1b1b4c3c684a682d3091c29881689b870c9414f438b85f20e2a6dec56108f2065a6ddc56708b11c6e45e8cc50e361c7427a853b0ace16640cb4db980820d6a6dac34706a608ba6d6c3fd03fa17f2672c089226d1ac635884bd19c9313e1fe8c4e948b021c5224da784a6471c0ef4d9f8fd6214a6cec3fd03fe2b226cdc5091a49366682784db2219365e71180e69b2b13ec0734d59815a023a362c51d093515c619a85708a7315148f285390d8929262a98d588f4b154c52442bf84c20afc0b643e385ee1be40c7834b061a1e9451b91af10961bac39886150bda19ca0b4c3e3009205a26c9c213187e083228ac5eb0a2936461b584be9b0f11d4677458588ce1612100c1910a56031c1004b778b76361c2ff47658eca00a42de8b769b1f156c03e861d102925a616581de8b9b173403e831d12d135ce2348d72886b11a430d85cd22ee10d26c6c3190ab205ea602c027055a13c408e459d9aaa30147f043558c16385430743438b3a0d5206ccd4f01b2168a19fce25067e0d0c081c103023d0e960c588251956046c08f80270749362e25d878a9b03155c23387fe98c7063c2988e390e61174e13085d318c512962748369094935f62e78b7c85670acc3554d758b6e1aca6b8c3470de935b635681969ad7180c3394d598d261ba26abc565030d1fbe3f78f1b03fa4172677c0750482028a665c0f3055a0472659c18d08d601dc3f2c559098d1efe1678507025d0ea63f287bf075115c62b8818497ff12040cb4b63890a0592524c69f0dd1195e32b8a4914ce03f45304a4981e603d45ff465796da292407b8b6288df11bc32b45858aa216122d1c4770b4531d64f590a903fa3caa4f5c1fb03f23d52158c2b113d5184e1fa85f506d2184c1bb8f4e976b0be4192816c8ed307343b48bb498e310a4111915e98cf16bc6334c5b8b6647ca604c50308f6065a406cd65101a216a602c295238111462288938959b2b346778eac97cf09341228916966b24a44cb861913392c2e002800322f12b3622882971dc12a0e62d888c949b215c3b18d9492fb18bc1184969980a05ea384c35906924724118806f0c2a1c2249dc035091200ea44dc5a90cc6176a3d7d0dd039a42423a2c07923191abe4468d51004a12244344579844624822b7c95d13f621a228fc5ab0b52198c32242798b5616a433186408397218401a88f3110a23ac0028003021a231404780f300ee39da00fc537000a0b3416786b1003e09e444281cb0af211fc23d83d390c20b0e01388ee83970b341678279110a072c00f8c750d6214dc161851f032e118c23f83d308f613c4477451f910a23ac002856f0ace043468188f70d3e3ab21e9c279059a218416488e9059e221400f8c750b560674153835106b211f423c88fb049e0bb4107820d0c16011c33d83ff019223d2176c8f111f6218400185ab00d22394307804d0be639ba13cc1cb003e31d435786b1000a0b3416482c3059e0a9c1a8835904f20f4c231847f08f611f41768d650e8a2c5428f47459aca24e40ce886912a2257412584f10b7a3b040d08273120e0ffc023820c88a30a541488ed487a714dc00281970ade159c08683d3111a220c44c80fd07110f4e29b81970ace15bc68183890e8200946a8886907a6114405c4741833a1d047554389833a0e2431e87419d3e070c7504389833a0f541c49021082f073481643898382105a13cc537000a067449b888b04f2065c2b78567021a29344a1869f205e409c5668eac84f311fc23d847d1aca24ec1c489468397007c63a86af0d620b3416482c3059e0a9c1a481cb0e8211fc23d847d05da09e46b2893b128e0e2449b47418a6e)) (q (ReplayFast.packedGroup 6 0xf841d2cc0701e20c0436c868305920dec4e082090f160a120c0c6370db21a0c60382c90d66137c2c5914d0f660b3c2f1860b01e20c042f6832903320d3c0b686f504b6185431c8e55007a06e43348b0101860a74894844d03020e9440689d108a2340c44643a591d6218447d8885055a0e924e8c80d0e8118de36c8683180e0b24359859b0b2645343d985e30c1603c46f286ed13a20f8431b49d993b22ff434f8c2893b3299406387ad0d3e29824eac4671475274660386d90d060b2407885e30c161ecc359914d0dda0dec02d89c08ddb1e2c40046e9849e1bb2314c6e918462ff45b580fd0c511ba63d686e910a2215c1b5876313da30b46018b730d32307c07e8d8c8f5b30bc61b8c2118662b8427086fb08d2318a314cc2916d62fd46c78c188953024c254857d0afe18a44ec80c70f5a2752254c09300da12a44e88a7d231a050c7828f0118e23bfa254c4a91532473452944a98952031c68c49d98afe18a40638ac313b201d457949d5956e01dc4ea49d18afe031c31447ad8afe18a403e8079018e2742200cbf10f5a100251dc4e10f3128e603a8fd6944b13a46314a0582be130468180fd111927b629486ce8f331bec29487989383164c2cd841c909b097433a48158ab62052400c30104120a123f8c55b08d91e663f8836b0d9d1dfe0c984e317351dde2c4853518991d5e07e85cc8e930ccc01746ed855606d43b2468d9ada19d2330c5350abe065a315cc7d1afe3b3a2a6cde51c121bcc2a641cb9a06072c4068ea30cf23ab2314c6290c562f3403a8c8a8c5701dc03c8b868c5328944f68a048aff20044e489c100fa270a2becf791ef63dcc6388f7680db01b451d80fd01ee28e22a1cfed1fc23f9c6388fe889d738cc2bf41e789d6065a078c1e701e213040dc84988997373c33a41e78bc61b6430686830b8a079c3648ddb0d85079e07884c10f16079a254c0c70e910f8e26f85030d19079e7d68c070db21a0c2f1860d0a8614d48f386bd05f2171407884c109060b242f682850952162c26f85070a06339c2be86150cc218a42d9862b02da0e2c1938113035e079c28e8499083a2c0c023868d0bee0f8c3ab84cb0dd91d5e5408b07197632e4063875e8997004c33c8f7487c70c3469884cb031a15541f186ed052640d4819842b1ee91bb6825904f08563df21f1c30d07c62cfc5a08a3f15d22bcc37d86ed055a0bd411e91b087c70f8c54e8a9f0e62213437643e3818e0ab468e8d1f1916316411e83e28997132c5298ac3018e2f32265c757158a2b3c5688a39157e14a434f84ca8eaf1d5c5eb80c714b51d5e2a886fb0e62318c41f8467235e1e945e0468d8d1a03f407b8a5314a228e43138a5a8d1b28ec346855501ea1e6453f8a8115121be42338c628d1b2e645cb8ba10c4f154423386fb18c515f62418e2c8953301c36c86830bc618342e2914881e33eb42f186d90c1a120c3418c07059212a42a185350afa065c2b186c305f203c4334457d9f5a178c36c860d09061a0c60384df0d5a141c27c857d06a60c0c17c86750d86189c2d6899f1c42226406388ba8afb301c36c86830bc618342548543059215f4334cc3f050915f636c868309f2140c28386ad09be3eb429a85e30c1a120c60382c90bda376c36191e70afa05b4701838b176a19d419386150d1a34a46958c5d192233d45508b431a3232fc5e882f7047a14c4334468d9c6634ec2bf8b4f16a22c8c5218aeb15ee2ce45848ac705ea08f4334c467055a1dda2bfc18f018e2a445538aa515321be43678d81109115f611d826104ae098c2be8e330afe33f462f8aa5185a28bc5a782b50056012417980c70d1915fe37d86cf108a211c42587e10e32129c2bf8a4315d62b6c57b819105ea0ad451b831f16a115fe0638a9114de2734533804908ea1dfa2becd29166634ac62e8c2319222a845a186fb05ea0ad418f8dcb0e61150e16485e31bca382419482f902da19a433086b30b163132254c5e30db218343418c0705920a0470284df09523794704832902da19a435944eb8a6e16b2254ce0509be301c14080c31f5a178c36c860d09061a0c16485ed0a6a065c2af84a9133e3892254c48309be14d40cb851b0abe15946de857f0afa0b2427484ed1c4e1b3c422884710921f8438c84eb09520d9c20e80470eae38d48a8854314de295454c89cd00ee091c0504e359afa2c8a713c2c91afa33f2702cc070502030c7028fad0bc61b6430684830d06389c29a819709f21e2a719c52b0a522d3a69dc4a717b71f7407f91af10921b3c5ed814d1a7538b633a834b05c1376e2f186d90c1a1af43138dda9c4f301c14085e30db2183434182c91bca3824194816d0cc21bd2702cfad0bc61b6430684830d06301c164858b1c4e37943798e050cd205b2713c58b0bc61b643068683180e0b242af8e211c4b03c42d64e21933e26bc48982f51c3b14a43c64e0b849211cc32d4bf980562fe477181c31d91381e2f5851d07d5343677c81fd1f3133fe163914298d3085424b4ac1808206745608006981b0a0c0754b8f807e029c5c7414583b60f1c0a24b018b5216ac29b837b083e107460386d90b36120c341801f0c1a44e435945998db21b6c21043b187621662545c08f1602024252ec0010b2120661128c691032473a3d6c1c1039a3ffa3ccca8b01fa29721b1cc0d18320d8c61144cb88ce) (ReplayFast.packedGroup 6 0x178c305805b0d5a0ce4100802f02ca0b4c0cc85ad062a1bb42e4901300c615342c68405189a274455680570a1212643c580c100721efc036854280af1b642f1860b0d06016c35683390402301c16480f1060200bc0b28199062a153420289d101261634626850902021bec16985ad0b92404c031818107ea07cc2f6818f05ee1cc442584990f16030471480390406150c02b830d0952071c0e28a368a9b1b642a6805b0d061ab410a454d8db2178c305868300b61ab419c81971bca1bcc2a640579d263a6402b8e748a9b301c078830105c112a600c8ffc82ff063c37d8c631476138c67b4165890a096c0b28061016e065c0b68cc5083a05fc8c94101980e1b6434182c901e200bc2f1805b033216b418a86ed0b92182c35683390402018c0c085ed03ca12a40cb8549020112a62f686d90bc6182c341805b0d5a0ce41008c0701e2018c0c081990b5a172416483150dda00bc0f290130b6e118c2c68c4d13a21af404984351a6a326c6678be91a8a03f434f8d8e886b0934254865b104a1e8c21a83ab8c3601e42a680d91f560a0c0e08f9a83cb33cc65d8c8f144e1ba4691410180b61b6434185e3033216b42e4860b0d5a0ce41008c0701e2018c0c085b703ca34045188d351a5a326c27484670052092c03c83ab0202028a0f2c6d9180e178c34182c900b606642d683150dda1724809860b0d5a0ce410080f100c606042db85ed09520dec0f2454d8c3601e47b544a9944228bc5088a09070206d430d90d283cb09341a088250f46206c3ec846903ca10d664a8c971902138401483aa83cb11a430d80790866194c1eb84a883331b642f1860b0d06016c35683390402301c0788063030216dc18082c90bda16a400181e50bb612040cb854907d200bc2d2843501221bb40cc899b136e21f44b0893300f206d430d8faa886b0674030917087d31b242b186c283330664423865507d221c45ac899687d306644238655155a0fa4126834087d322fc4d588791342063c2358a3a868311a432d419993da1cc455688b880c71ab42db86d90bc6182c18082c90bda172c0cc85ad0cd2468c061804700c20d8403186f30d8600bc1f4875f1156217445b8341117d0fa64cd89b710fa24cc1a0c07913f50ce629b83150eed080623c8dbd033637920c0c6d90d06016c35685b70bc6182c60380f106020b242f6818103ca16b480983150b921bb43bb83410d8637940178aad0cc2157c231848509ba03bc19c8107064e05b411d83e9086a309c61b8c1318062b7c53586f909d20ab460f8557040110d64f6873115b10fa642288470e86195432d8c1114d227e46028c00868316dc2f681a30e9215a40cb84dd08c612140778aad06730ce42b98341103a0dac3678c1f0ab22dca1a0c3410ab227d45ac8c1c86832dc43fa8b6086730ce456b8c0b13ea307460c8c1f0a6213a41f4433986820ce46188bf70b9a2dca1a0cb6b17ea17346124339874a27b43cc883f09d21d745b38bf31a6627ca0f2c6d90bc6182c2d485370bb6120416a8df1032d060602d85b70db21a0c2f185ed030217242d688f311ee23fc47a88fb08d2154451d89ed0682211c32a865a8303060436c8c070bc61a0c164805b18ce1bb42db860b01e217b44e881e508c6121419c8749074a10d460d8b6d181e308c61685590a9910d621a85510aaa2da221ac6291476307c6188c1317ee1a641c084348c532ff45b58bf518321d5c61243a5831a064c4f2433983ca118c02d8c6713a21b6460385e30d060b2437685b70c1603c42f686c3005e2ab450c833914ca18a41d286fb0f5a1a7c5698bfb144a2ff23d6c7ad18510ce660d8c2f181e308c6168c2b0672155c2a6c4e90f31079602d8c670bb627440f2854d0db2178c3058777180e1a0c16486ed0b621ab407885ed032e15242b186c3155a00bc50c8629083a011c03088010126030c4e98c1b0cf233aa4e9c3a50ebe2b8434f8ad2874b30dc34f8c0283cb1b6460385e30d060b2402d8c670dda182c0788cc503ca2d8c1d2454d80b6319c4e886d90bc6182c3bb8c070d060b2437680f11bca382462683290b1a15341a7825b083a33140f283a58f2e195c1d247778bc61dda4e8c6d90bc6068c3618de51c1a2aa2376cd110afb0c8c14e402f864a00ba254c04708390e9607886d90bc6182c2be86c31bca2ab428482d30226060402d85db0b62319c3418c07059217b424c878b0dda000404783a50a8608cc2bf89f70952139c4ec89c68afb044c01e818100b6176c2d88c670db21a0c35685e30c1603c460382c90bda1d2404984970f162ab4284856306c20e942bf89f709ce271c00484c6874b295c2be418180b61b6434186ad0bc6182c60380f10602101420681970a36379470486f305c1016e36c85e30c16301c34182c90d661ecc8a6818100b60e92263ce9d1cbe050c7434103832215443cc8b5b193614ac0638079067d03d629580c70206287467d8d0119e231fc5de86fb063a03d465941038dfe040c5008a1713d211a418e807d143606442a880f5098d040e12682b5004a2e0c23b8102939f39b40a18eb293932a540638cf8938f2b5c56a89d315b22b6c56f855108ce064c3cc49c18aa227524dfc9df018e28a23bfc731018e34b2313c9cd137e27244e38627139d18de2a8836b0efd060636c914d180e1a0c3d982c90d66178c30581810d92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158423e803d037230fc2d686691b260df429b80470d1a065c60486150cba141c27c912903c2039c01d839500ba024c4a888ef12f6224407b83888127040405d8851012623d4507899f12ae225c22f8170820324044b1880d18ad02ee375814d0aa62362049c36b0fa627b42868990807b1714701402f980e03c4003825d0db21a0c164830102da036c1c58327007a00bc24580930b8a0b3c3d991f90f16200401d80ba8127001c60380f104ba1b6434182c9060205b406d838b064e00f4017848b06f60ca46f285e300b6181c2f685ad0cd21b5c6c985370186011c02e868d165a157c04988b3117222ac45b88c3115e22ec420846709d218746fc4093831e1d7c4d28983133626443ea89bc807b1b6434180070b9e4532017c0f1000e181c1bb8c0706021b6434182c904ba05b406d83290bc6016c2f6802f0126040408186d70b661acc16787b323f2164c26f8657007a044c3c583a506c620048f389c7098e1afc0b2817f13ee1a6403c89c113e505fe7bb801b1ee5059660589f5004e298a081c6d90bc6301c07883010d060b24003825d02da016c017810100ad03d62d680f51b25040660380f106021b6434182c9000e09740b680db0652379430385ed0b8a17442088d93074a03d647888f311ea23bc48080470fa9036e2f186d90d860fa437880570d5a171433381e680b70ccc19286c2805f03c40038607180e0c0436c8683059209740b685e30bda016c30a865d0de21b0c6f286d70b5216cc35982cf0f66164c26f81130f16479c59680db08be03d41f1802f17b613ac25340f5801a003c81540db81e2301c18086d90d060b24003825d02da016c378865d0dae1ecc0de82cf007a044c04985b301b639dc00a8ea681b706f434182cf007a024c00880639d0a19e473e405b8db21a0c60382c901e20c04003860700b616a400180050ef60e4c03380dd021a018c27c8ae709b901b66bf8b3a80c7001408681bd0072072c693405b81e2001c60386d90d060b2412e85e30b5a171402bc675008b166c359402f860201b457291b31641001e60380f106021b6434182c90bc617b4305805b0b6e1ab419c820100c606040cc85ad20260c542e486ed000e1b2436183e903461d243a3819702ca0c34231804509ba03bc55681c50202063c06d80c3018e089c2bf805702fe1cc419e82ab108e00bc4e2405783ca296c555805714f1036e29580db03ca03d425387dd0fc61d7432a81c717d2333c6c68077146103d62ba84e9177e34042e68c8081b714ac0c7817f05ee1cc4155878d107e15d4274875d141a2e5c6998c6a808b1b6460385e30d060b2402d81990b5a0c54376860b06721ab400383e9032e1b2423186c30e8e0d2c18680f1060208043a4816506c2068c2e4901300c606042db85ed008a089c141820c808b024c556804503220ad406d817f03ca0d041d580c701ea10d40158a31020634d20bfc6fb05ee1cc4423884b0caa28dc0e3823f0496281a06dc06d038901162bf80db008a092c017884713da1cc452040db83ca296c5558a89154a29e407e80578ab21732022c627139a13844e540078db2301c34182c901e2015c0618007065212a2017c7190caa028c0e380291525001e0038c070db21a0c16480f100ae030c40085e30c160c0402d86ad067208040178165033216b418a86ed0b92018c0c085b71bca089c0228463032e146c8f1404581861cd4164802f060217b40bf824d038e0114413881d00de036c1b581d10afe0ad4142819f03a6117c015802513da28820bfc17f049608fc4df89c2844f00e43cb41d18aca0c9c0c3417f892a05fc19f8afa82ff0aac0da817f169a2cf45ae8a470c3a0a620bfc227108a1de40e8845f018e2a8c5558a9b0aa205fa24aca851982031c5864007980e1b6434182c901e2015c06188010bc6182c180805b0d5a0ce4100802f02ca066418a80ff1bca19842028495000e12a61018e28867f324c0638a76862f0c5c18d8c9c844f1dfc3988aaa808b1bfc2a681c7031e209440e836b0e6207941a089c90756031c2958d811565001e017832701260114003410186821cc441f88470eba19540e38100838b07142548b2b13c22d6c57e86e9161d03fe2b48c4880af016c0cc83150bc6015c07f8de50ad2313207fc0570db21a0c60382c901e20c042f1860b00b61ab419c8201005e05940cc85ad062a1bb42e4901300c606042db85ed0cc2157c35e8aad08c6137424a80ef067e155c0f283410a5603fc08383ab094e1f9c3f182270caa071c5188c9b18de2aaa1d5c4ed09d22a5207fc09301fd0d0667c8d2d198628ac3748c9481ff063c2958563049a0d0441280ff094e13a464083ab1441158e5f48d011462326c6a2831d00ee13a437c87e48aaf03bc2f685310e6220fc42288470eba1f8432a8543038e0404253857509d2287463f8d331779040668d8bd5198204045144543864e3f1219fc0ef0a86041c1938d0f02da01bc11d854d167a2d6c5ae8b2713be2d1c523855709d200a4294833e8a9b196c40d8825103a46bc03f836b0ac627b42a681e48ac7276c22f80a28a9b2d7c587831b0aae185c37545438126071425481e513c22d6c1d58afc89531b3c4f68573168e2cdc57a85cd1589071641f88470eba19540e281c7849a196a0e2cb3d161a2b2c4ef810180ee363202bc6d90d06301c16480f10602) (ReplayFast.packedGroup 6 0x22ec48989af041a017430280350bb20e220e9c23f049a24b44be89aa82d713cc37e8a370a1620e400e816b07110716150826d003e02044b68073038a25620e5c01f010225b403982c1058e25644a181c584ca05e435b868482f325b446c89a9027241dc80c829720c1020646c807306521af44d481c50a9e1ae44d7852302f226b400f829b12b20c648ee894305e20aa404041798396236403983290d7a26a40e2854f0d7226bc29182a112b2340c18c82af1132074c04082e305e20bdc4a180dd1175020637d818d0da620fc425875d146e05e411d806f043a02020e9c6fb031a0b1c165894311ee0bc4369883f10961d7451b8179047e0914037892d0c66244a0e5c8d900e60ca435e89a9038a1ae44d785230542256418c84c4838b04d417082fd1175060635e8bb8810305b46da892c80e701cc33c808081f724d43498930810301cc04080fb030200140878115058215f414e8347069607142d586cb0d86067436c820f039600140878003033a079484e81f90932472c10a8ba303a63d2a0f2c005021e000c0ce81fb03fa3c9c24c91cb042a2e8c0e9caf90162034a0e5c91d0d2624620e2c5ab0d86001433d84988303132408dc01b205103ee04080730236001407d82a1030206e40cc8125093906e6349869712c506664dd869f12bd06061508005206605c450289630d2612644af8cff14f61c0a07dc0050b5606745bf8115021e0b042be829d0d861b2c1a3834b01f6425c0c086d921e6083c0fd8902830342ec29b85ab0b52088c11090f51f62192c22a8441032e049c064c00d1db10206039811b000a16ac2d4808101922dfc08a810f125a0b042be86c30d9625b407d90bb03d6088c489818121e903264d88537000a16ac2d482a112b21a540b889ad072a0e5c092801f0a0635f45be8c090d8219ec1ae89ab117a113c33e899f046604bc4a1892d113203a430c80f301923fb20b8d033052e42ea092c5a9072a140c0e240f9818619ec33f80df135e250c45d82a905e209dc25f4081936201cc00280f90102043c09285010a0e2ad434440f981f205c44d8807302362f74496819906423e7c111814d10ae1d8c0bd80ef052e0a920ccc11b125a14dc002807d00ea265443a847f15e2065a0b8c537000a000c2d580f9012a023423f8197003600642b0902902e21b2a07cc9b100e62dfc040c2a10d362562039c11b000a02040cc8115207a03e4039416189161902039c08120ee046c0408199000a045481e81b917ba258c03988532376256450281611f76072c457813512b61aec07d896121ee14c4261871f08c6472c10a41cb8a6e000c17e915102b60b8449b8349064a2f6422d812e8373256450280050b561b0c4a7849920ee04cc45780df0a89066604080050b560a8408782c10afa1b2c002810f01f643dc00d90c481f716a407d417781fa0b744b64081800a020424c40fb872a14140e2408182362f7400285ab033203ec3618081022a258c4ac807310a646ec4a782d9140a33fc49b867b12be13943d840818b5603ec361811b000a0a840778b7f021e0b0414e867b061a0d1c1a5808102ee0b744ba89230446088440a4177833a424c16e86d921c6083c0fd890881032f740408177136226ec3b084e5228103ee00280fb02e305c408a40fb8332046c150895901f606e20e3c26f04e229ca0dccbdd0542258c03988570ec60c84817817b00de08840bf89208333046c0c68005050e0c6408a8199136203f481782890372072c48e819d204e07ec0fa8dc9038e26f417a86d0839740bc001819d05f63f141a4834b064a083449a81b5044224047be845b2385071e0ce902705fe1b641709053069607ec61e41b98b561b0c4ba82650d0225320ccc19901e603f444c8cff04ce250a0cccbdd00e6215c3b18319205e004c0bd417f864a36d4170411b833a2364471817f11ae066415088cd06361a7c3d288530e8606e40e381cb1106340c27382ad0236047481790270186070413988c511960b1417c82848397238c0bf88d7033206e40e388d90542233418d87a510b21a7c37c8cff1196072c15088cd055206746e2902f204e09c451b821b03ea06fc46488c7118a0b2c6e141cb91b20a84466869f033a0a448498273097616720e3c2d311b20a84466831b0f4a215c34f86f90aa6001470d903d1a06220c28081c721ee130c5f7849d042a41dc87e85090d76118c3a88a8d11c1071e86285370b5238bc27e81968373236447181990542233418d87a510b21a7c0bf88d70df2001400185ab033a1b0c8b481b91a06220c67f88cb05ca0aa41328e1b218a427c51b823b03ea06fc46388c50c0a25a401688dd049e217a0e2c5370b5238bc2cf83968373001400191690542233481e82650d02232a0ccc17f11ae238c46c8553000a16ac0778b7f022a043c46482c1063e15f4361867b11be1a4c2728d9f14910606302864282ff00146d74171987215f20b2c369005d044e33d80ea81032f741908080820717cc2fa89b68203067447d897f122e36dc4a340f7966a390c30e861b137103c67ed8f0507fa3f0a06dc441032d02ee0ce83fd11821294014886281272a1c09b813311b500f637f86fd136900be0ce8c7d005e07340e090c6805f06740368ee2800f17b436c8c070bc61a0c16480f10602001c303825d02da0c3402d80db06523794193838b005e)) (q (ReplayFast.packedGroup 6 0x9dc86290d920d20f6416e870e84ef064c12682ab033a070c0e4909f0b46099e1469126838b06740e2423f88c6099c11f895504ee265a133c2b710d221e434b85bb049a393c86f8a13220108fe231823f0902099c4a8897f04ef1a5c0fa426784960e044fe41f5833a07d211fc19d04ce254c11f898c84cf064c2a884e508c6061413b86b705021a5c4ae826712c10a0627287f3099e14b43f489b7105a17fa13bc19d12b626cc11fc69703eb16ec0e2d0df216606860e080d882e300f423188eb11fa23cc47d886109ca1a5c2a8819302e21204478826711fe061435b88f8830b26242908c6082e323bc5388381222505ae22080030b5616a4048848b0c8905a6220800302d104662c68033066a04620b4c22b015e024208cc0ef030903f64d58875135e353c45d8d9110390206331819d0b5204642eb83c903bd01ce25f85310d0d00ce2d48073010207d42cd8e2f02e205ac019801f05421acc5bc81c50f7e1c0c00e823f0792176c01681dd01fa0ccc623827081fb030c23180030b56067411381a10de2147c0b6847905c61b74140860b0d16037c033821101fa217c47088a502d2231a07ec18d0aaa03f44ae895112a62584271826684e3000c0ce825303be3564117426f84a608c2133c52d0dfe17bc71c86d4848b0914464807910bd091603e807710c908fe245801f033a05bc3638d548343068446488d110be237411f88d50c360e0403c8fca847f09042318005000616ac23c823911a6383c35b86bd11c245a429685ef05d61b5442387190caa028c112846e8343118c00185ab031a155407e892112ba254443486ff09c601d46c3872b0e321f643fb81a112aa11e411c89531c1e14b435b89608343186c2c24181800616ac46688c9036a0604244847b0902217c46a83ef0e89060646e85a911a2176c2de81251f4d05be2458487007100ce133818102d605c42d481f51c5e166c0408073054207140d082cb025e0074019802d02de03f44a88869047e11f45a48954847f25444af819d0b52175c4ae81e10b72094c86f8fd9044224820b7c2010b52233446f88d1055e05bc2eb88dd0b7209c486f416f88c6067423e8d5511aa16dc1c0816e83430a84096824504de00740d088cd11be0abc2728277119206d411f8b7721be23742df848711a109de1578333046608bc317823b11ba16ec5bb8271852244020d0c01d025a03f44af84e5034209c44908333046608bc62386150c5e09544aa895d10d216ec03b80d884e30adc00e858d043208fc13882e301661bd41a58d0512ba16ec5bb82211fb102ce2d585a90de205b433280b30c8a11ec01c4271847e0c7415b86fd031a118c3ce8a370e3220e467785ff10d2122c4ae41a1831a16340ce834906b20d4416391c90dea24dc0d0892084df0a84122812d0b3616340ce812f06920d641a882c723921bd4137818d01fa24844af893703430c7413889070342424c1108f9c84e3118c2d5819d0b52364c10785ed0826197c305895d0d721c54172894e84df067446688c908a206d484981cd21bd099e0c0816b0b5207d4717859b0b1a020403980030b5606746dd822706661bd4220822b0c5e0a8404785d7038a02b424280a9025e078c1bc835506a2083c122826f01fa234446a8267118d09be0ce895512a2241c133c38113d631f2122c8eb01fa23120c0c16b02e207d42c68073000606742d481811b76089c19986f5088218bc04785d7015a41440bb81e314e106060b5817103ea01cc0ce8181066608cc117863f04a60954813902f1efa04b482881c3118a23cc03b8860830306040b58171207a091449182dd203d091681782211ef9089e001808d08fe02520c0c18100e505ae039800502d5080627284e3130105c6039800502d616a40fa8e2f010201cc00282a1093a126435e8201038a1324113867902e241b4466894f026622ba113c0df1cb60d446a342018d3a080210ec5ab08f211f430542018542000c466894f04022554623847f124221a4046807514ad08064668313043a295c03e8200843b23342aa800300de36ec0bd89510ec2138c1c087eb0999080603b892110d20ccc8b341f5800a127424c84af0429079e00182310466095404741cb833a32ba0bcc6b7093905de3a0817902ed07165028d03110505e60e0841682ef06743a0902103924092040c073000a02040b5c115173a043a096c5a90bba121c37b411b833a046c0e481cd1f190496110822521b9046e0ce8f9703823e9a07cc11b01f23e7a08dc221044a430a07cc2231f710206040896d05422564134808102d626b403981790d6e03e4092811b206503e64b689af05d60a844ac88d901e622642838703018605dc07c899f0d1614a409686d311762124099871682ef2364150895905220a540bb906882f30a844ac896d11b226a40bc81e7039505ae1508959010225b446c807302d6071435b89a902f2079e09c86e0838b1a8c34288d90542256407988990d4633fc341416b8d4605ac040896d11b201cc0e586b7038a079c0f28d5f1175079e3518684838b0a844ac896d11b209944a181e5117604cc0e241e5833a0c0c3ca828483970a844ac896d11b226a40bc8139038b405c149901e82d72364040896d06260634039819d0b520d241ac8351054e007c4d681cb113207144a182bd058a256468188f703a605ac17482e705d6) (ReplayFast.packedGroup 6 0x1a415a864f10f2263448b804d11810ad6871801b222d09de2d48e2f0b3604c425c83ce837f00cc04085a901f604140cc81110372093407b811d0dee0cc42d082331c5e123418a8277055e29c40df89bb0c2e26d2157d1130036437a13bc00300ca22dc43889791332265c48780490b723d7a126c5a9020a066408881b91c5e11e423d824d0117022c119424d8b52175c1bc8199049a437c86690d5073e26144bf826f8c322492126c37903320674137824d214a42ac1cf8223124909be2d485d7033244041118935125a24c44978921124a154c157828d229618d2126c5a90bae000c2d5819d038629c416581e104b201a430781d3003631d20e9c91d122e186448141b98b5238bc88c801b21c906660dc81991359044623f81d301ee0444165802c822312242d485d702220f8c35341118b52175c12640fb8b52020471780330b5603ec244848508fe175c1bc8641022224ec0e980f70312093648088fd11ee29c4349912483a70cc46564189833a1ebc0ce8a75216104462c68005033a093412f81e3022207840568ab881f716a4040858d006600142d5819d01f60934088826f006e0f2423d8641023a074c0c4834906960782137c58d0b5606742d481e30bae11ec320811d03a606241a4834b03bd06e60dc89b10d2a2562126c32d1b110476198826e81f716a40408e2f08c6000c2d5893b01f611ec240864107de0ad408e890110c223ec47b88f311e2154c12786930c2e1b9488c912110aa10ac13b411d810224ec07d847b056a1bdc0ce811d137226ac43c889d0d26092c01283ab1d8a070c76a411d810224ec07d847b056a16ac2d4864107321bdc12685bb082e0eac451811d082222521d5c0250755105e43f887508ca1a4c208c61722490ad62d585a90c821bdc4dd89b510f6227c47e8999004a185c10040fb9276020415a80fb07c706fc4da85bd130106fe2dd85bf12fd03ee040893b056a203437b8ef501f6047644c88a30d26227a07dc19d1d823b3c0df85a91c5e3b9c0408ef50c7a118c01983ab136a26b443d895f09920cb414e811d0e12088407d43ab9dea02041d5887f0d2621d21d5cecf1dea18f42318033075626ac4ac832d05420a7407787091a72088449643ab8b5238bc77380810b1a118c01981b909920cb469c806f030d0ad637b890111fa218447b888514e223bc34980271de908060ce8ec31bfa3b4a0e9c003033a16a4048847b0bae074a08ec2b50496028c69c872f135a1d0c100811c853300ac14c40fd833a226444880fd110d0e966a1890a871306740f185ab0c1e012c1b1838108020e241c5c8a9120a031444343898b56000c1f7819d0fde0cf46fd85f307b2265a1c0c8fb0be623921b1cf2105ea151c476404b8316012c45443419f9e3f041fc8f02867f245c48388a91212218c48289150dfe093c187818f026e1e8219ec98b12de26cc2f9854683170cf4024818a867b217402688b48673292c0fc81fb1e1d0c7e0ce8d7a863721a4132886a847308e44cb895d12e2251c1328cea82cb0df4437886d02ca21ca18cc3a10382433a18ac537000a000c23c809104620d4c17dd1e501be12620e6c5ab07ea182c0ce85a906f2176c01c82fb12fe25444c189250bde06d486d8ed1039a423a17dc5ab07ea182c0ce802f05f60c4c43c892f12ba00a40da862a862716f42f7910f07423bc217dc9b710fa258449985bd005206d4767418b809621ba081c10303150bd60ce8f3d1e620704737404f87b22452025c04b009e218a15bc19d04220adc4cd42e59bf610a47b042e390c6009c443402d833a097c01681de85b302941278241125d0b260ce88a919c231d215bc19d135e246c07e898280e70bdc03941798006122c23e80910906121c1bc85ab07de16a47178aed04ba19ac130866d023205bc14482a51216160c4bc817912490a960ce8029005e31f46bf84a50f5e3b9c7788ecf1dd607fc1fe9198853306742df8c7d051f07ec7784289833a23dc47288f301fa23ba143c25704610a0602685f30ca509d60ce82cb03a700dc0f1418b922e17bc48d4179809a01e44608f028233067443a886310e221b407ec38118e9020600281790101027e04f85f312ce12044b2409f85ce093c0c982650baa1f7c32a91ad031607ec13a40818102007c2c68033066a001434282bd058e3282040c58d0066337c30a8335000a0a7408c866303a615c46768ca100de11040b4816d01021b7404f848d07922e8c3cb409f8b6e16a471784630a6e067424085db03be007409080fd155a055c18182fd008e0a0406c809f1356265c4bf872b0fb21612140c5ab0c1a21d4434887910fa21c4435886d10c6219c1c085f104ca43ca07ec0fd050221e442e887d10e221b437f818f0a6212fc2a884e31c710a0606c88bf136e265c4bf8531097e1bec31b423f84a2096428f847b113507d60a884bf0096211c60a887883a716ac2d4847f02e2020c32241198066046467641c58b7e437a0b8c5ab0b5211fc8b386448233166c359811900660cd414e858d19be18542d48e2f08c6057c0ce806f088205a40f0816d05c605ac10c8d41010605c44ac89ad11ee26ac43a82af03a616ec0fa8193050105c601e8171047e257c4da887b0d3a0712140d17d01b20a3c1ea42778e321f6c32a80a108660fec0c541c59332000c2d581c50b7a260424083ef131e))) (q (q (ReplayFast.packedGroup 6 0x13dc0cb84870b521bd432281691c310ade0ce8211003e0c1401682c3020e16ac001853703d215ac27b819709020fbc243831523860adc19a86b302da0efc36e81510d1612ec0ab804b1ac60bd41608dc6856f0674108802d0ad614dc27b81970902121c0f480030b5616a432082b7008a024407b832d00960c2c0ad432d833a0844782818b100a3cfa160c01f033a14dc016856b0586041c18a91c3042216ac00181e909ee065c24083ef090e0cd4359816d077e1b741608150860b00b416181070b56000c29b81e90ad613dc0cb848107de121c0ce832d003e19f4305833900d20c142c3915b050a19fc02582f906fa0c548e18dc702a20d8c160c42d02060b0218ac4f7032e0d341e481e0860b000c016856b0a6e13dc0cb848103d20cb424385ab0cfa182c19c80690586041c2d48305062a1bc43204339833a0ce2196c02d0ad614dc27b81970902121c0dc802d0ad614dc27b8197090207a4001819d065a01a419cc1bf15ba0cc60cc8186865b00b42d5853703d215ac27b8197090e16a41828641066a0cb4341848f23ba35a2196c02d0ad614dc27b81970b5607a42d48487060a19040028681062f1adc24d4315805a14dc00285ab06290c1601682c3020e16ac001853703d20014182809102fa2e7c18acd970512123c6b44305805a0b0c083853703d215ac002819d030e33b41a38349008a056c14282fd8d02039a0a8c19d0422221c44288930592216a019c03302a222b217dc19d080209dc47242c9809a230417a42c3805a15ac29b81e900062a2c15f42c1804a21ba15fcbc500590ade19882308217042c01642b580061214032841e853f16a421f83928513001417082fd05f20392115c19d0b52470c0f182610bad080630281b8805b2f240168537032e00145c441d3833a0c120c9c1930322216a0ccc00304b609440484179800616ac2d4822b1a5d054601983d31115051e2d585a90c8208cc07b900100263daa088c80d10c20b0c44240fd8cf24412062c9491116252c4a08803115902061c088f080f3007c15388b9134a268c298814680672af46638896805b00cc00280030b1a0204016847d0906122c2438079022203141a48351003e275c034824d009603f415f8ca081fb00dc2d48e2f033a04b4144880d09490316016848b090e044401b817900f2120c1bc85ab000611f41f780810b5238bc019819d2386031430286dd00d205b407e824d05120cc46b2804b05ea192c7358e671cd2398c7308e71022707ec1fb9198818b00b40bc848b090e044401b91c300f2120c2d5800308fa02042d48e2f006600140ce86c3008a0c9c3fe8fc504f2019c02582c9174603f415b82891aca054417a8d791cca39840628b5282230444016847d091602040198005033a044c0228279093235545d1816f1c91044e088802d02f201e42458483010200cc00186050dba044c034824c82f3199412b81788227120c24589d70096000c03485ab08fa16a40b6832d0662192c0488671022617440cc8f4100263c1a089c59b000a05bc09681310cfa044a088c079005a121c245848308fa02042d48e2f000606741ac8351003e0b04165820f033204b40348289049a012c79a8f4103863d7a07dc351069233a203cc02d08fa122c04080330cbe1b64022c5ab0d860c9c088402d8b5216340198005033a03ec00f8079091201142ed802d04be077c056818281fb03f444a404581f6007c02241258f5e080484881c9216101e607d801f0b3635d403c41199e22062c51e4111800616ac36186c103a236c40488353046101e601980810b56044403c8e370b561824082c5430d8501e6088848108f20fd4019808101f6041400f85a91c5e000c03c8407023201940f981bf03a616842ed80f7012204920e9c5ab053e0964361830902d904967eb911b222210ac0928ca6837f06741a38cb0823311e42c680330a6e001400181190122061c0c1834705f50466019808101f6041429b8005066208c41a98ba323c901e608884810066020407d8105003e16a42cd8079023a1e3a03cc0330b5238bc04080fb020a044423c8481037e067410881190b1a14dc001809100f20124164815b068e061a03cc0f7123a244c48b890f1216240c2a9824f1a8601e46b941bf833a08440df811d01ee3d5c0c583a4837f067410885a90bb600e41448f2f1cda070479d418b833a0ad2088c033010203ec082801f0b36067408886b3037206fc108824d0096062c0e982b59e6607ec7b041d3833a16a471782110096062c63a8463011603dc23d81d3056a26e44d5887912fe26344ae8317117e1be42a9819309c61e942978832856b17cc4c98619124d074e7b18f3d1e960a4c2bc408b800616ac0ce8233011601bc1f78dfb085221c44cb89870be627ea0c5c91d1226245c483869f1eca074c30b808b121d012e0c5804b121909de0ce8338849b14dc2d5815b0dba0bf436141bf8b1a000c0ce85a900d2019c183820f0696096412881870bb611ec04841b98b563842088c03301f6007c87f4105803e16a42cd85ab0c861904220833108f608bc129878e81f702042d4858d006616ac07d86430c82110470c40fb810200cc2d480fb020a066471780030b56067408881b9049a03dc19882310b4204741ac86f7037e12041f780690c1e09dc1e082b521663d7c88e85e122450ad62d5860f0006) (ReplayFast.packedGroup 6 0x42c016856b0a6e16ac13285c302b6061c361806f023a2e340cb411d808e0dec01b819d03c6044412b828d051223bc516811c851b000c241860500d10a2601b819d03c6044404f83e30bda04b2132c00509361adc3414257833a078c2d489391dba23bc5388d371b0506662d49015225504b60ce8ec11de22d4c759411d833a078c44288eb11fa29c415c812d1d9d03b677d8efd05263c1a04fc037013e20341f1863d0add022e045800500922c542a2408b8092011401b802d0ad614dc2d5819d0d1613d40cb8685003e022c361833519da1bd40b486b303be226a045c537064e0a248f34049808a00dc016856b000601240338065011603b4345802d0a6e16a427a819709061a1400f8a6d0f1d03b60458003009201940338047008a042c016856b033a18141848609037e083c11d825901da111423c833081db16a42ed800501ca00dc0ce80330802221447588fb11de218451682ad08e61f2a045c003009201940338005011619f43048a5f05fa161a045c02d0ad614dc2d585c30d861b24676808b032e0ecc048c4f90d05022e0ce841308f2066456e40498122170c0228037058601240f9810b005a15ac00280030b5616a40c980ed0cfa1a0404585dd06f6039c2c38d670cee012c23e827706c60fbc46087a7116903b6016856b009207cc0c980910b86011401b82c3021616ac36186c9066a33b40768c870a6e13e437a81970c5e05aa076c5a90bb61ecc0454091805a15ac04880ed009207cc0228037021606742d481930116007c0ef85db13c50246016856b0a6e000c2d5811d09ea065c23e848f04ae1a1436e8db10d9633b46a0809084af00b42d580030ad614dc27a819708fa123c002867b0d921b041938d0f0dea18bc048411d800a03940248033000e09da076c02d0ad614dc001834b030e03b412b809108fa065c27a84f90d1103b61a98db1005a15ac1a58187000a039402481f3008a042c29b85ab0326022c27c819702d21bd4361867b006609da024c02d0ad606740248211023a0d2c12e8187033203b4125c4f5000d03b629b819708f206e2024c049008a00dc085802d0ad614dc00289071216218c45482e3055a13c423a819301da0b0c472824b04ca030c6cb83ff09ea012c0cb84830cfe022a132c8e504da242c2d48265018e244433f85dd123216fc4e74265833a3a247478e8b16a63a5a076c8a9000a0674072838b120a3a347478e8b1aa60bbc146826501da163a0c9c02d0a6e16ac36c80071f5a183427a8dee823b011401b802d0ad616ac0ce85a9042204746c98a03068e0d4436f81df0d861b24016917b000e13e437a83b311361aca024c045006e064c085802d0ad606742d4888d1122216c4408049110e08442f6811d11160aa417782ab1b26280c1a886df111e077c450830f110a1bec398824b1b950aae11d825904a209744428a830eca227208ec19d042200b42b5853700060c046d8820d069609442c3825d030e001c70481b9012212f46de40499122216c23a8881006e064c02482b70586221440682ab02390b0e29b8005033a0b1411581df0b0e19fc6cb42b790b62204024824703e6224423a803703260014072888b056e203444282c323860d241a8801f030e36c444f806f111e1bf405087190ba90b0e1a982531b622c2a08ecd4d02390ade0ce82671cc209cc72e42a7833a3ae40fc8e6284cf067475d81f91cc904b614882930aed047617982470092029473182671cc904664af85bf12a1027e01b819d0b52175c0f188eb11de22144308a7111f6009c5ac8ecf1dba20941488cab1809022e01b819d0b52175c0f18211011623bc44288e510c229c44538027009239b2045c19d042216a42eb8037101a24e404583e31de207f44838ec103fa336a045c19d0949011608e8119011600b42b5853709ee065c2438045007a0c1416181070b56000c0f4848107de118c1cc810b033a04b46d886c90d960cd4676806f01220d5470a804b067e1a243f78dfb067a12dc15b8cdf0c2a05e4185837d02da23041538953013e24f2096c00501ca15ac29b84f7032e120424381e9000616ac0ce834706a60d440c383150122470c1aa812d04220bec1c582d105fe1a12168c19d0fde0844025800501ca0e2419e88b5026e259a08ec119011600b416181070a6e16ac08e815b1c3e334208ec537000a388a08cc045060a00b4247868881170c1401682c3020e16ac00185370ad613dc0cb8481090e00140338069060e022c30581190a8a36c4074848f0d950466001802d0ad614dc27b8197090201a40458205090e16ac30585ed00ce0c1c0238045007a0c1416181070326118c0f4810b066a1adc0b682d1030e01bc048811d0c2a04641be8653136a22744cb833913190df60c9887b10b621c4437833989e6152c0c2430b856e194c43883d910dd0ade4cb83d91319046643b86531365022e001802d0ad614dc27b8197090201a4033830703d206740454045800614dc01681e90ad613dc0cb8481090e0674022806700d20c1c0dc808b837e0cc41074045805a14dc2b584f7032e120424381b9003e0c1401682c3020e16ac29b81e90ad613dc0cb8481090e00140ce85a904220adc3208045049a19ec02580e5023203dc8f986b30b6e0b040458c748583243c48b8617123904660ce821102310ade15b834b005a16ac29b81e90ad6)) (q (ReplayFast.packedGroup 6 0x3ec02b83090c0a0394022802d0b5616840b28091007200d40be806705aa3682033c1250b42015c30280fb02ca03941848045012200e401a817d005a14dc2d58067032e157c7e286ca80cf16ac00183ef01ca019c2d080570c0a0c2401c803502fa03dc1cc801d008a0234023802d033a118c1db812901be04240c081b9041e0d6440f80ef030e1cac16c886508ca21a40da8245231904a601c83b708c616ac00183ef00ce03dc1cc8035003a011404680470a6e001424d82e1146a4544094812102da0a6c11d81810472063437f818905b21cac38c91af029a258c4a685d512e906264338465063633aa0c3d1af0eba05344b1899d048a36320bec02d0a6e001400185690d6e065c240806723ca037c24d4165808a000c046802d0a6e07a42b38039032e022c23c816502fa046c1128865005224920bec379000602340ce816907c619ec0be88dd10f226344bf89b91342156c03686f909d20dfc1d4417d8b7a09bc4c2416982d201aa0b2c02d0ace1bd2092c0fb00ae0c2430280e5008a00b429b8005000616ac2d4816501b618cc322864303d21adc0cd803908f2019c24d91e50cf6037c1f18125022205a60098ece81b7023c22a80da82cb015c0a3c6d9037d042e0a686e711be1a5446640fb80ae0c2430280e5008e067443080fb020f09441ba40fb91f611dc1278045118a239c03a80a10e5646bc3ae80fb0d721adc47688f90a9e04e46b740fb9c96053448040e99f4e088c7eb40b39d063f541d38fc080af039402380450a6e000c0ce811d032e02cc2418aed08fa121c033808f060e083c2f6865f0cce08cc02b834904ea341404882e1118a218447388ff11e223b4120807505d611c202bc0b301ca000c29b811d032e120c033830700ae011423e808f033a2bb4107865f0466199c2f6804703ca07846828091118a218447388ff11e223a4120807505e211c2048c003011e08cc04580910236018a02bc537023a065c0ce80e50006120c576820f0cce197c00f8056816714dc08e819701ca011400185ab0b5203a40df80b308f2023c31986450dea3f1436140b381ca047407481bf0006019c05986f50b561ff436140b3808a000c0ce80e5023a03a40338307041e0944046825906b208ec0df8537032e011c01680050b5616a411f86450c8607a421e80b3053a278c26e81e5021a04c406f80fb02ca04940e688d300ea249a07dc8c510c2239c47f88f111f623a403a82f10bde11c2074c5ab06c2182a072c0450a6e000c2d5819d0b52084407286070c12047407d810701d2065c10e808f0c8a016c319410781d2041a07dc0e5033a084430480fb005a042c0a38b63142a041a0a3c10b01ca0674108860901f6047401685370b5605a423c814707c21b0462486c882d3000c022808f046603940ce82110c1203ec303802d0b52176c0b4816b803e278a07dc02d09ee03ea0b4c04900721bdc001808d0122049447388fb0c3623ca0a3c459083904961f1806a823b00b42d5855f1ab5042e0ce821101ca18242d589ff04b20fa43618d710419041e0ce821101ca182429b85ab04b6121450183e9032d03ee01685370b56120416a8d5b032d03a60ce8211049600b2072c19d04220394302825d140616ac364802d091e001a072c19d0372084205bc24511aa21c403a8928816b233c43580751245024612282251251022e0ce812480d7046c74040498b52176c01c819d00920f8c3d790b0809316a42ed8003011a231443088e714e228e2022c0b7008a00b4024806b012214dc2b5914f000a06745e2818719da123c08383470692388c6cb82850066051a035c0b7009202440e88045021600b42b58537000a000c2d580b5032e1224242848b01620de4072806b178a327c0c38ced091e041c1a386c3011614e433e80e881cb0114016856b0a6e02d40cb8485091601240c380e3837206fa05ac02d009202d205bc049008a00b42b5853708fe065c05ac4d31789020e0418196815f065c27d80b7016a097c1a64091809200b42b585ab030e33b419386ca810b0664344408389ea0242024c02d009215ac04183351719020e02280850b5200b402484f7072615ac27d84f909ea020c29b80050b56192c057834d014e038c2eb80f703960d4416280fb0e6e467c01990010036403a071c045015e02ac0168049010a16ac04185a90c96166c27a80070ce502be02280850b56020c2d4864b005a012427b856b0b36116427d84f909ea042c00280030116098c38286750bba066411580e901f615143028d6b00d5022e2d485ab0c960e4c0ce85d701ee022a024c04501060214085802d0ad614dc00285ab032e1224242848b015e02a4056829f02d60de402480f701c6007c126811d02da0c9c0be86c30f7e19f433d80e50066400400b8fec823b00b42d586dd0d861b0417c857a81c706742d485d70117078c0c4890111d623f45388695055d0126022802d0ad614dc0cb808302d6337a022c02d0ad614dc0228049020e13ec0cb808b005a012408382be81170a7c26e4049805a15ac29b85ab0092022c18180e3023a007c27c867d032e170c36183350dea33b40b4816c81c70c0c29b80e323c904760228037033a022c0cc81e302220124136810b000604741a58335000e09340df80691ace095c4758a710c79095e49c83e302590476022803701160664024830304da) (ReplayFast.packedGroup 6 0x1bc430a8005000606740f4862d08fe11e421e806909ba0434165813312d205b409086dd02fa012c0c3827718ea060435e82f90106005477c82731df906060228023005a165c2478180830f241c481805d01d905f629b81568267008c00180690a6e0d4c0ad835304760014022832f021a008c00180690a6e00b42b4819708c6064c0ce804b05c205f425d833b02421adc0f185b70302231c4548909123604cc0fa41818eb2061c2a381810206234a0c3c96512d625cc3098966830304cc354854682fb012c1a982cb000601a40ce8285026207744f18689091e0cfc3ac8093067a229409c88b082f706340c8888281eb14dc00185ab0b52065c0b0817b01e90586220816101b505ee1928c7a81cf00b42d585a90ace039407380c482d313d46ca4153833a05dc22880f307aa227c4488295052207120a3c8d3132629340a64129919624144338947127e24f403b8280824b0ff438041098ace15a432040fb807205bc056817081eb190c23e864a81cf0c9432540e5823a0bfc01340c585c2009a04fc55b02f5021e04382328107232c48288ad128a04d43ac4079844a088c77d4075833a094c0ef834904610186110909080bb231c03a88628077067407d8f9a806713dc2448196804f00b42d5855f20fd008e01685370b560394013806100ba008c27b84890105008e013825b033a008c019809f00f2072c01d8351058a45ec107407981ca009c02e8061004602c4019809f014e00b429b85ab0b5213ec4f781970ace15a408e80790c0a191407b81650d4d027e0b5802c8067039401380230162018402e802d0a6e16ac2d480330bae13e4041c1970abe15a408e86cb0db21d3a019c0e5004e008c058802d0a6e181408e8082804706742d480230066078c536809f06920d4400f82871f12275a019c0e5004e008c5228079015200b429b85a90066176c2ee860509f204740cb4033804616ac01985a1037e1b6402d403381ca009c0118a4500f202a4030837900ba00b429b80050b5616a401988a711de23c40628a330ad2065c27a84f909f6039c47a8165110a031c1b49008818b0394013805d004600cc453818f148a01e4054806104b600b42d585a90c0a19dc31785ed04161b041d980f48067009c5228079045a0394054825b005a16ac01986050cee18bc1a786c1003e0ecc341403381ca009c054805d00c200b429b80050b5606742d48a330ad2065c27a84fb01ce100401981b9092101e6084823280470394013806106f2096c02285ab033a16a401183d10172049404f85db08fe0e4c3228067124a24bc4738c7d0b7a00bc18c816880cf089404588f300fa2312011c0e5004e0174030825b008e01140168537000a000c0ce85a9044e02542b3819709ea13e427d80e70046019c2ee8079080200cc3418201092101e600280e706f2229c47a888511de23c4063836920123a4409483a308a6401a033c00509f613d407384f909be0de40ce81e314da2c44033809f0b6e00cc3028673165a17b4062812900f226043dc8982825304a47fd4079965a2104177815300f21d541b491bb0566263a094c2232015008e02e800501ce01841bc81f3186a249c492892b11120da406380231d210496030837900ba096c2d5819d0b520f4405c847f15760e4c322804900ae2494494918d013e239c2ed806b039201b204fc19d0b52078c536801f0bad015e2d4839301c6015c04283a104463e82042c2231f45015e4bf861b12f101267d5801b1f95009e022802d00ae166c27a84f909f613dc01b8027013e021402440e3844639ea024c003043202340ce81e3109a01240b2822501d1027e0228003004e0864046802d00ae13dc27d803709f213d42d480670bba04440718125013e0592092c2211d01038e016805709f613dc01b8067022213e42d485dd1d9e0594016805709f213d404fc6050d05009e016805709ee13ec01b84f909ea166c02280030b52027c0138067024a177408880e31d9d009e01b85a9004e1774088817d1d9d009e01b819d0b52009a04fc02d00ae13dc27d80370b3613e427a80e5008e01140ce85a9028e027c013c25903c629b458885d7069218143398287126617b443289251256222448f80270561027e2d485dd02fa04a412885a1046619d40df832b00de17b404f417d8b52177408382510cea05961f18a70828f00b402b84f709f600dc27c80450006019c092814701c7038c08383e30c62023c0844147805a015c27b84fb006e019c08884f90b52177476e86791de904a62d485dd022200dc001808d00263a02092c02d00ae13dc27c85a909f600dc03385dd008a000c213808f0212239c122810700d504262d585a90c66016c37886050c81041e49289310b7e239a071c8f311ce18c4538406789ee13e40ce85a903c629b46fa85d706a2275a02bc19d00ae1814184806701c6041c29b85ab033a16a43228643033611e411f81b9041d03ee1118f8c81c700b402b860500ce16a429b80e303d2067418480fb0bb5038e03385b700ae0c243028045000606740478233016e038c07b8f9b1f563ee408481bf041e0d6412c829d1fbe0a4c434895d034223aa084c6d900ad038e02b8605005a14dc2b4819701c6123430481bf0de9038e29b802d00ae15a40cb8605090200b42b480e30de9019e02b8309033a019c07dc25906e9019e02b8147024a)))) (q (q (q (ReplayFast.packedGroup 6 0x3d2c17d8f311e9e3cf4139809680fb16a42ed83790b56067448688f1130e263446985831316264463a831f0dfe2bbc2ac802f0a4620941ce87fe80db000c022805d012a08b429b80db0916065c01380e505c10176018802d0a6e16ac2d4805d032e009c084807100c30c9441d405d80463eb42d580030a6e06742d4805d0c82191437891c91b6a459c14e806900ae241c076815b0095015e02b8d0c80bb000c2d4816f090e122c331839306f201a403e804f00af07e40fd8f02809f0674472890b00d6046c0364049800601a44738903124e0b24432403b8062008c022802d0a6e000c2d585a9043201740418095007601c43228197032605bc243848b0906198c1c9837900d20fbc030403b8006011410c8083012a0174011802d0a6e16ac01d8049032e157c2b483b91bca015c05080f71fa23f6c0fd890f009e2432050c02d00f315a42af8de501ca19cc1a580c480af379429b80050f0e106a024c003008a0864041809500ba00ec01880230b5216340c980490906120424285db072600e404888e511e623ec0fc81810c360d5c7824049800616ac2d483ef00f201a4058848909160e4c1bc8057009101e601d821900f202941bc83c1077e038c111839901d21da47d4408380ba08640188023008a00b429b8005000607a42b381970326089c23f847900d20de4041835b00f1020e29b802d03d211e41bc85a908fa176c23f80390046000c0348045044e159c0c985ab087a10e4030c07d00c20d04059858280c3008c0fd806111ca39fc0e08fa480fb06747c88d0d1f2639e41d0890a80c3008c0fd85e111ca3bec0e08dc680bb08640188023008a00b429b80030b5616a40308071032e01d40f4847f08fa11e444d80690c860114011805d0072086411081eb054e02d408886b9059e1a0c729868480eb16ac2d48645091602da038c5670ad2192a030c225004600b429b80030b5601842b3855f0ad20ee46f284d701b101861108061044a008c0228537032e064c87081fb118e017403e847f121d00c60118045005a14dc00185ab0b5206f40418075043201c42c685490ace157c2b48027012a0ee46f282d31c2e03dc05080b704be02e4018839301b3018411090e121ae434c0fd842b121d028607c803b1fb63eac6d281fb043e086c0f7891d0f02071c0d24071800a000c1ad807080c308940ce806080e3011403a82190a6e065c11380230326020c0168003033a01c40f4847f08f201a41bc807900ba08940c581f903fa42d203cc2190076029403c81f9121a0d041fd83fd1f7d01c6038804500ea086429b8197044e008c0c98083005a000c05083990066120405b80690076029403c861b121e11940268986814b3f6c7e885e106590286038804500ea086429b8197044e008c0c980830b520e4c05280a1030e17cc0ae8219016e01f424288d281430114011808300ea14dc0cb819300e2029410c80a1016e089424289870be6088487040a1808a008c04180750a6e065c0c98071014a086411380a1090a261c2f98fa904463f6a050c083008a01d410c8537032e089c01d8023032601c40528d0704861934231848d10e2107c02380a100fe209406c89790b6e07ec70540d992f2001413a80e90b7246444cc40a58b520e4c10c8227118e242c487807d0c363f447ed8fcb014a121443180d91a0e3f0a06cc3a1073e0362052c379121a0fdc7e14071808a01d410c8537032e089c0118193010600b400185a9014a06240c885d308fa122c1bc8393016e01a401d8071121a243c0788223231901c60c088d5130e01c443841918432089c29b800311ba245c4c6819103d211fc1bc806900e221e20c8c19d0b52265c03e803b03020e4c1da83b703c5062610c82270b52108c2418481090a265c48b8393016e05760c0803a814b0014001835a80eb0014001835b008a01d446480231206020c016815d0b1a15242b3855f0ad224a46f289350642385c49780f7049211a437588550e32195432c85b7014a1e6c2f98926814b06740f1801d01ca04742c68599008e0294432825f03c20d24062415d804601d44818083008a14dc2d481970326089c0ae8489090a122c23f8927125e24a41c985f3030f061c0c49115085e442a0c4c4310856447a0c3c19d03023e620aec2271192240c0ce85a902ba108c2408929016e0e4c0c08f9b1f2a10a47c94181830207ec7e4418183f6293c7ed415d90ca240c001819d00d2249c038837907820efc0f14071809a23040388f0280eb020c0118045005a14dc00185ab033a16a4119825300ea08c41a3834906660c9402d81e1004e1b2c36c81971b760a7c0568037011e33546de85d709ba01a433d867d02420574025818102c3006c099cf3701eb19e47a04083808a00b429b80030b5606742d480830266159c07a81970d86058423f847d08f2190c12991c91b4e07840f48023000601a436e8193005a14dc2d48b85006e175c33d867d09ba04840ae804b02fa00540c0c19d18ea28f4785417d9e0e19e477e41338106011429b8133032e039e0738026826716ac2d486410c9614dc001819d02c209e48e48d54810701140168537000a000c2b486f1065e065c0418253188e08bc1388dbb053e0b2c08684dc810714dc0168569032e16ac0ce85a90106191428f8487091609d46aa4083808a14dc0168569032e089c0118193065e) (ReplayFast.packedGroup 6 0x5b42eb8e170de24552018c537005a007c2cd80450046162c0c984f909ea1a2434186dd004e00a403780af09ee16a41c9826d08b213ec00280030b56067410c8233239209548b3845d176a0a1471e86f1021a1b2c0b481bd06b614240a0805f033a012c018804d0092416c00d9056809b41ec00d9066809700ec0258049002240e2025c19d14b2427c811829712a501266a59165035100ee0089028805300b40228023003e162c0c984f909ea1a2434186cd0dba009c27b85a90726166c22c84fb0a6e001400185ab033a00a42eb85dd202a098470b828502da18540b486f10282192c10c8bb5045a1b2c057835b0a12017c017803b00623e7c0b6822d043200c400d8fb080773e0c7c383f7028d00c616e813d03e100be69e8fb6805309b422c853700520d3416281ca805316a41c98003033a078c014809519b20594017910f0036436a017c19d03c616a41c9803111ca242c488802f18fa0da45644031833a16a41c981fb214e006c8464029833a078c1e8804f02ca3f540fd8f96804f13dc2d483930b16166c22c84fb09f2000c0ce808f006e06640f18111004e02dc0278e8303f639e2013c19d09ee13e40cc81e304da166c012ccd902ca04b476e401f8046011400185ab033a16a4018801f0052009401d83ef1f5a009c245816f090e01a41c98379009631d4024804d0e0e37ec17a842b11e501364c388d300ee21ba024c1fd0091012e463890f00ee218a024c5ab00060fbc0ce8c75118237ec2158986804f008c01d8fad004a00a400f806f008a00b429b85ab0b52065c013806100e202dc131867280770094014801f00de00c4022802d0a6e000c2d585a9090619840cb83b90ad204740138de51c02338c01d83d100c202da01dccc5078e19ec2ee40258052007c037803b0062008c022802d0a6e16ac2d48025032e15a4084823311ce2324494892f01ee24d45f38469029a215432a86590b6e16ec0b58930804b00a400f806f0062008c022802d000616ac0ce85a90b1a064c024861500ea19048e48db50de208bc0b8829d009a12041f78069004a24ec1db83c107920b3c26e805d0242012c2c382e10d1204a4247833f00ae09dc79882731e950096011800300521634024801f00de16ac2d486410de205c4026848100d20fbc022807523920a746da8193006200b4002819d004a1dc426e805d021a012c09882e106c60cec35b8103121a261c63a842b1bf5015e0ce87ef1182024c45a40258b5200a42c68049009a120402b8d150046000c00f806f0b561904378817100d20fbc022807523920a746da81930062316c097815100ba012c6e382e106c602040bb80250d5e03cc42f405d8a6e056a02bcc77079d0136014858d0092007c037804500ea47242d585a90c821bc414e81711b6a008c0c98031005a001400183930bb603ec24684dd02d60d6c683810d056a04c406e80df0d1100a600f806f007600c4011802d0a6e000c0f48567032e064c23f847d08f201a401c80290466239c4818927125e21942f9804d05e900a623c83790b5211f42ed847f0072000c034843d0872015c472890b10c6245c486802f005216f405d8ef080af16a42ed8039000601a40ce8c7500ae16a42ed8039000601a4477886105da006c04c83a31e75015e0ce8c7506f2015c4bb82c910d9015e0ce802f18fa0e841cf81f91cd9007e01d8031004600b429b8003033a16a400f81e90ace065c0c9847f08fa11e403480390bb60de402e843d0882015c027405d8b5211f42ed847f0072017411988e7125e24942de806a80bb11e41bc85a908fa176c23f8039000601a429b843b06ba0174472890b054a218a02ec5a90bb600e40018069033a31d4036805d11f623bc43088f105da0e8c02689fa80bb0de417a870700b901b61bc85a90bb600e400180690102017416485f310f101761bc85ab0b52160c152886e803f00ec0118045005a000c00f805d0092157c2b480271bca01b404a832503cd01b60ce8233120603dc7cd81fb1fb5012601d8031004601140168537000616a40cb81930092120424280390bb6023c048823311cd012600185a9009202540478dbb053e079c05680a90bb60ccc03688e50582022a036c3790b56000c1f7806d11e6265c4c385f30e0e0bd2036c5a90bb60de403688f1131a264c30b808a80db067463a85a90bb601b41c085f3118225fc1fe802e80db067438382e4809316ac00183ef0a6e16a411989031252249c49785f3030e32341c983b70066012202ec01f007600c401180450a6e000c2d5805d032e064c245816f090e120c047837907de08cc024405d803e00b42c68078803f00b429b801f00ba120c0cb856901cd017600f8031008a00b429b80030b5616a40848641032e1bc42408485072603ec2ed80db02d60594740800f1f8d007e30a8031004601140168537000616ac0ce85a907de3eb402e817901b601b40848641032e00cc231829f015a02a41bc85db00fa05ac04186b7003e2434469898b12ce04e43f74083805a16ac64386c8803f16a42ed86150046011400285ab0b2e1b2424d833b003e127c340803d0202025c2f98082812f231c487890b122a24640c6855909de061203ec5a90bb60de40118fad0b56000c1f78045000a1ae435e849b0676127c03e810301062394485891712360c4c01740838046067463a87071b8e)) (q (ReplayFast.packedGroup 6 0x7e050801e81ab000c081404f81be0e52026c04d009e41f400d9068809f013407c80d51906013c5d380ed0cf241c4836907303860e7c594404f81aa320c02780ed0201040e7c091371e3d040600188350cf241b4839811320e901360269069094603de26d80f6809b013406ac67920d5013602680ed009e03e4641867920e241cc0e1808903f6035403040f98cf24182026c003106a03b402680f901f7421433c907481f303e48318025002e406a07cc71d084e320c07c905f20d2420c0fd82230ca103e638e842701f22abc33c87d10e26418400182230026458c6a587ef19ca3dfa07cd067004a005c80e404d809a19e475b800d20d10136830800d1d5d007e0578c77009a007c1cb40a189ae134425b80a10132065a07bc0c101ed037e06f839281ef081c04e40f389b6288a078c51322b1025e1e2809681db000c8ca40e983f238aa073c3f11c1e2cc2067c273019d00de347803681cb11e46ea40e39cde3b941fc8eec81bf13441ae40dd8976365a06dc183021d03661fd81fd034e1dbc2c787270f9e014c09b83dc818b37942b68a1e81770edc0cb404b8bd20fac21c804a80af10ec02b40858086089404240b9818245b205bc003106902d606080d28167193c111805e81630c0410940af896e125a054c4810795029612e85de8067010c5458033072502863e4854118ed027e25b8c7701362ffc1bd409b8962105204cc3ad06ee11e464640978782065a049c3291f89024652e8c7706ca341a046c0030b8d022e2af856707d5021e3ad814e810712dc0034081832e085426c849c80c31f44030407187fa01c203ec3fd01360dba03cc1fd168901de2068405032d01d65c9836e80e33d0c3d4406f8f1214248b78d2480db063c2988daa80d706340c7813a80d30fe465e8e5680cf14fc0ab40618f76370202fc1fd17d501761fd81431749015e2258196809f19e482c4005800a013c84980c1002e409a027c67917c2006484b400580ae0014027805d0bca017c04486792139017e33c909480bb16c43a9400580ae3f9400285ad0bca429404490b680af0074859801d009f19e484d404d875e13441ca404b8892065a024c04b002e0122025c04b1ee6003473b404b802600440048ea0809300440058e7a808f19e4841404583f6206201ec49f000d00c6342868b09fe38c2016c25104aa2be2015c27d0e6d00a6190809e804311d401040278b663452012c0c10469008e2298d84803f14d46de401d8b620ec2001c19d0a6e00b400f858b09ea13e427d84f70d12009c001801d173e161c8bf81d30c6208bc1628cc9202a0594229834d02223b3c00d8ee6803b000c013802d003e13e427a86890046162c0c984f70b3613ec3588025148a08ac088801c804b16a401b81cb010e18c42eb401d84da066411580248007009c016801f09f213d434186dd0d12008c2c5819309ee166c22c84fb09be14dc00280030b56067401489031262222449282b9003a249c20d842507c2011c015828501860f344328475048e1f2a015c925111214dc0ce82c5202a0d3447381070056013a00ec02d003e13dc014892509f6222427a892b09f21a242c5859b08b214dc0ce8369003a074c1629015069a2fe4473401d805a007c27a80291256149c27b892506d213ec44484f912620ae406186b109560074015822b11cd00a6013802d003e13e427a86830dba011427d817b0d12008c2c5819309ee166c22c84df0a6e00140ce85a900520b14142822b018605a400e80370396097c2db85d719aa05b430a862d061a00f402480310646012c48688d3131e264c4b3823d029a1bf402b404b809626144dd804d134d012e37c804b11a2242c4c08965029a08f402bc2b905ce46c2025c04b11be235c026c2b9151d012e37c855b029a11b442989a323760ae4355404982f6220c44888971562228c3f88892807b017c21240318062047c39f8cab235e20dc08586ab137500c615682b912bd00a6022802d003e13ec0bd84f709f2137c2c580230a6e06742d485dd069a00c426a83bb054208f4024803d02ca012c01488c511fa2214475831d05721aac0798839204a07dc51b4029833a008c00f858b0326013c11e802d09ee13ec27c8045011601340158028809f0a3c760404d8542220c0a9888c8097012400f802d09aa13ec2c58537069a13e427a868904da1a0c011819309ee137c02285ab0b52185432186b91616012c0b288ef11fa23ec15c84730b01012e15085a90bba095c0158d5102a62342024c01f005a1354150802309f213dc2d485dd077613ec2c58537069a13d4344826d0326166c22c80030cde19dc1a18263083604440348267054e04b4566811911d500c6016801f09f213dc2d485dd004e008c2c581930b36011400280030062012433b8263011a0d6c3eb4049805a007c27c84f50d0600142d585a9062e190a018c0050006007c2cd858b004e0d6c22b4029805a007c27c803d008a13ec0bd84f50d0613dc26f88d112fe2604448831d0c320ae4355898510721ae451b82e712c9009e016801f09f213d434480230b16064c27b859b08b213ec02285370b5616a41c98027005201bc01880490bba0d341e8804b0c8a019a025c5a90bba240c4988889124a0a644734049806200b40228023003e162c0c984f909ea1a2434186dd004e13dc2cd85ab033a16a4162825f03c2) (ReplayFast.packedGroup 6 0x4340fc814081f7001403790f8818b03e47a4409987f207e404c406f80360014026810100de0304062801d001a005c07d8ea6818b0304062808d002e04b48218b55175d04b60448ddc818b030400b80c4820301bc00b8100820707cc09e4101803604045ef801d0191040606485b1011203b45e940c9818240ca04cc373025a1eea037c01b00de026406480fb00dd03fe5b790ec80df006c03740fd807e0402037c05500de039e2d880f1046e013a037c06f01930324072c00d01cd01be02a814f00dd028636080ff0d9101be03780fd21cd01be02a80e500de053c002804d00aa03e433c80a118ea2d143898061222d028607681031eb202840888273202101be02a806f029f16c41de80f1009d01be072805500de16bc07680f918ea04b403090f2825b45ac38981b680df015407280f921ea3d1411183f903f2051c03781ec81cb053c0a88005025a03920a8c14f000a005c07288bd0cf23662096c00d002e04b20a7c00521d202dc002804d00aa054407c90fb0b6203b41118f4703f2458c00b87890f02053c393916f10120ff40388b8b0bfa0dcc89e84e90293052470e4151800a43ba0a7d10b004a41320a6c1f91689051e0fc913318e6458a0a0c0f91e8d04f61698e0910623eb208bc5e30db238247d68e370d86120c265410b9c1203fc6f2405580aa045c08541398cf2404208bc0c10026045a085c0550182004c085404b9f66001402540558036015209bc4ad01010156006805480c7027426d85190932036c0698e490692355a02ac01300aa018a094c4db1b1501560098055165e004c05e8138819f3dd433c8f7c80ab16440098b1d00aa004c09b80ce807b00f439e40cf965e04a406781398216045e33c8bb68217005c7ba40cf81e2027426d80f70a12146424c80db0b66049c24f81171636042c0408dd303860edc1fa83f7019e0e440428fb6826f01540098b2f0e3a02340128427005e0fdc0fd801714ae462202ac013000a0152098c6791f6504b60128ea8813316c404c40bd813a136c09080bd0a32060a05ec4db017903ee25b8cc481df19e488e40e58cf2443206fd10d0cf243ba048c6791ea1015e2f385b301bd01567d9804b8cf23f4a002c5eb0a3a015c6f18107032a015402581310009015e00d804b0a3a015a033c51d0bd600043e183f3025a102424b81e906f5015e00980171f2602747b8404b81de010c02585eb0a3a378c3e183f31c1e065402a844b020e015c2da80c101ca0f0c07d907880af019c07785eb0a3a015408381950122015a033c0ef0bd6147402a8107032a010c3e183670b6a010c0334041820e010404540ef81de012c00980171edd04d6045810681df006c02580ef196a147404e40ef81de012c5d9906d0a3a44ba098c5b70b6902462da80410bd614741f981750b36164c0484057808217ac02b83ef07e6146c1ab40578082112c02b83570a2904be28e8194825b100c29d840b066d012e00d804a824f135409380da825334247b3410b8216344c7dc410b821a07e40be41038b5e4462073c6791dd1031633c904a810b1b647d68deb040a380a025c1070096012628e809d0bd6015419d8085011600045f780f1071a135c0cb838f07d6121401bc0370091022e28e80850bd60fcc707838f08860d7a042c4d11695012e28e85eb010a012c6dc80c1011604a40628017209103162f5851d010a012c1f2804107e60cec31c84490d961b041ab82ff095e125c27c868923c20a12045c5eb0a3a021402583e5081e010470783f302ea0244045835681230cec25786ad092e1a0c34481e90dba0a141ac82c50216177a045c44b00262cba042c091015d012e28e85eb009600043e183f300ce16d431c86c11bca039a033c5eb1c1e0fcc2d780c501ce109436486c10b120ca4081404b8a3a0cec2f58de317de1b140788067093e13d40428129025a012c04582a3032e01dc2418131026a33b431d8221025d04d609a86ca810b147419d806706b6378c2f585af046604b404281371c0e031409781a31a1e1b2a09bc51d0546378c1198bef0d8a13d419d806701e20d6c042813709b2020450f8483025e084463a81a3102d04de5e284dd1be204ba025c51d0bd6381c02586390a79022e2f585890b1a022c22486ef084a1b2c3608603026b05fc32340e581ca137463441319dfe3ef47b48ca91f9104be108812e814307e405081aa825f31d45718c3b026a2dd2096c0131f9504a630a85b4823f41d42d9906c822312ec00340fb80322eaa06ac0c101f10136026811b01aa2e9a040c0c10101035666e801b190a337406a80c1002e406433c901e81ab03542d98cb681ab03ec08681f90026035433c8110823b12dc651411b809a046c00d8cdc823716c465b41199bd614243004027804e377c10b411387060f6a088cf2301f23e2a087c513096904360e1870d22c5000e0018ce48217000c0b1410980064602083c00313b9040e0018e408203000c8b040f9800644da06fc0030b59013666e804d174e037c07c90810006070c8c080ed210a420c327822303f6352c5f5878307ea1fe40ac837881f3037c026801f0cf2006c83640df974e013464180df01da420c0019181210a07ec8b187810ece322475b871b0c9241f41fa919881bf01345d380030cf246548c084b7198a41cc0fd8eaf188a41d2050d16522c5026625b8099042d))) (q (q (ReplayFast.packedGroup 6 0x24046801d207200c4818402b803e000c00b801d011a002486080312171007e0018679003e0024046801d20a600c4822401f802e000c33c902f0012023400e90e3219a02240a7803a8007015c00184b7003e0dec70983ad01b1004633c90e4800700dc0019029206240640179035002200347514011a07640f4002902304460024008802d037a075c0ea803f03761a44015916f0f9e026481c800701da1b642578bc70d6606b4342402ba06e40ec3c48807225a458c2e082d303e6193c015403f8eea1dcc8b787cf226202648969163020640e2016cfe3035e09ec0f98b1722c6029c3c48f150e4e0fe489e402b822e40e2001c017006e0a84017800300163b1a001d0612172431485e8009007e1a440158ff90096421c00190c1000e1b642f1849f095e12cc1ae802d1e6e466c39e850904da38246f280930365012e7fc90610012013c86080070db2178c24f84af09660d74025802d1e6d012e1fc81f9194900ae85e90b9001202fc08884bb01f20044860802b083e084484383f703f6464462a403fa0c242e485e800900963fe400190c1000e1b642f1849f095e12cc1ae802d1e6e055c8cd83f902861424582810b15fe0e42001c00901120184001872900ba3cda016c03f228a016c0168230809f00241fb808900c207ec07c8729227a3cda025d0bd2172002405f811101f2004420f821121823cdc1fb81fd188500de01b8623006e002433c901f205e411460b878922de1f3c0178005001a37fc8138ead002202648298007093e12cc1b983f507f22a5c78c40498012010c223851d18a500be024802e806f00dc33c80170077002c76a40378cf2005c0049069219a00dc02490d90076438c00384af09660d7402580010926379470481a30652023c04a80ab0461012e003849f01f23d048cd85090083042c24e403b8012022403080f90e2601e47a0403781da438c04480f1006d00ce0ea81ae8023002405f80f9002100be0048043088e3ebc26b80330a2212cc01783ec806f14cc26b84d1001202ec02740318112039a017c5410f910026004851d008217ac1a1802f1046022c0008bef0d8a042c050868103623f740d94009806200247e98031001204c2018c0130062002486c4031801200c2017c037005e0d0c0049099000a42f201bc02f006e00241a18dbe806f0014017800906863482017c02f006e000409a4037805e147404e85eb0d8a2fbc26884d70142111421b8ded0902121425d8036805f0024017803b0026422a01dc00900aa1882018c679217900be0258fa480231ad405f84bb06760a0c6e680ea8013031405c80c30012136c06080110062027424c85090a32127c06d91cb178600ec03183b70722109c1ef87c70e1600bc89a8b1c8077136c060809d0a32036c24c80250179002605c80cf002e0022018c5e3011a1b64018803a817b02f409180e101a100c6034803081b30e3463440d1836246740d940c5907a030e004800501723e3c00480051b4602e60098008815319e488340998112370203dc6792199002600480848023030403d84b900c500260088099217204740048ec6813319e4866811d00123b52008c011010b345c7cf403b813a02e467681d10d85004605480110076002426d80c101ee027476384990a12146404c849f06be0edc1c88dd323360fd41fb8f37010a4302008c0c309b600442fb40c38152004400486790bee3b5406080f7013a026424c8bc30a12127c1db8dd323360e441fa83f71e82021487140a9804a00ec01285f70cf20a2a036c2f700d902662c58126805b0d4c016406f8bc638da002c19f000901a615e86ec807700ec7cf4027901e335a011cbe3163202a42ca83ca800b009c0378069000a03bc01140278036009c0618069004601bc02a8005009a0b740068017175a0264087812901fa0374773409981862eb4755904722ba03e419d90411e2e14241354027818a01a4011806f00aa001402682dd018202648068027013a136c8a3850904d6402204cc0c105ba09cc5a98099013a136c2848499093e034433c80fa8133443c07c800701063d4c24f809922050316034802300de005c3be406980d2031400b81c300460154002867901b203cc26d804d05ba163c0fc8d8b01f23c4a079c00d00364044774810f01fa037609080dc81b303e478c87cd0099031600b802319a601a60e18023000a09cc5ab876b0eda44c43c9804d05ba05545d44023802e008a013c0f91e19008e00d806f00aa008c5e780c90182009c02b8db2804f2ec406180010c2a043400681f303f23a8c5c880a715f20d1c1a98231171d008e079806f00aa031406c812d206e40ec0e185b30046288c27b8027206201a40a0412d80aa03dc26d809d0b6612642848513093e04dc876919b1ba604f47a683f5152e003476f40d981e601540a3806f21e2070c0028b8103f21dbc8b5858f0f9e0b4c09690e7010643cc06c804c825b0184899882921e5031602a80c5021a07e40068147028204b407c8e64828f03e47a2412d89b6126404e85130259050607c8f14827b03f40948f44826f027428984db1bce04da096c4af025a0202062c0f300de01548789037013a1424062814721d6003403d8edc81f703e47af40f380aa001407d80f2820303b436c865f1bd503ce81a90ef01e643ea07dc0fb000a040402a412d86ba0edc1c841019776) (ReplayFast.packedGroup 6 0x1043338118806b0174008c035002100fe00a805b010900d604580348023013c0128015001e00fc310801116ca10a4042808702ce07cc33c8cdd1e820b74021404f807e00540428087009e1e2433c8f41029a3372027c015010a021c02d806501e900fe01f803500be016201fc05f004a0014005805f004a432c0438f390116188408d8429007e0b74139804f1ff60444864405f8002017c0448087011a01ea044c0010069017e0058001001e3b2202ec00100b1016e045862080870fe48c4401d800200b402180d50062017c0008003002a0072021c05b0112010c0008cdd0bce027c04e806101221ca433c8f4100ba400a04fc05b011200b401580950db2020408080070cbe0fd424f860d1ba60126284804881233fe40488f36813b3524860408980160004636404389760a0c7f580b70d120b34044402d805a0064021402d805a0004031409b802a00c2019c003006502665e58060805b00dc0028003005a00642fb409780063ec202fc003002a42ea00bc01700bd024600b80908083005c0204095802e03c2049c0171785018600b8060811f005c6dc408b802e378a044c0172321021e00b80f88107005c24c406d802e126a033c017022901961fc916f0f9e044c666405b8002188200bc065002e016a032c05b0032018e001802c80b70304021c043000217da021c5f7008619e4002902680b300140124043801a40a201cc6110c1a120c5f6400b801a002c0218031096e000c00a90bb0072022a021c4b706f60f041e28c690b22030452e800309ba022c2b5856708c1002e005803d8062000c00a802c8017022c06a8003001500b686a86792175002e01e8ecb001600b201ec01918c900e61bd83c1078a297404f809b0072000c00e403998d207a42b58461006b00540424033801a42ea00ec67921a9004e00e801280630034042402b818200aa017c5a71ded00b6001902a804707fc018401f810e129a006c001000a00da000c003003e00340118000803f003400f81d900022b0402c80d5012a024a00fc0030002003400f80239b72030402d401f8006000409780010b6a041a006c00d00da004c000851d003b37941948e0880270264019400d803e000c0008059001a01b40b38d3f011e0d2c2f5851d006a3f140608d690d89003600081070b6a00040368067001a006c031400d80860654226802d13e2145c288801c8003000c00680590002006c09c400d8006000402c801b200900060018039000207640068059003600bc0ed801300462c92017c01b01ca0032000c01b005e003401c805901ca000433c80131f9900be006801b0cf21644060803c801b00e4017801b03b201640068ed903b6004c0118fb0805f006c017803900b2004c7d8800d00023b62017c01b0b22005c064402381aa00ba000c00101aa008a01cc01b01be007c032801b01063d1487383f90072001c24f806d02ce34fc83681f304da025a01cc01b0106439c03280b721ea43cc7a2806d0446059c0ed808f00e2096c1cc803880cb007c00d80831e8a43bc873806d01320194003849f233614246f28e09065200ce101827f0065019600d90f10106439c8778f4507f243cc03280b321e9019687986150212047c04880c100c9020e00f80890036020c879409983ae09ea044c5ed0b2231dc25b80c10e2202241bd4097a27a1ce48ab4001800203e204ac1db005e00d2018c3fb0061024e00d8de881230184394805c806705b41018032803f000c0488067003d0246036801f011a020c63b84b70e220dec04b86db2299007e00f801b0cf2004c7e6802d007b005c825401f803e006c01e408f83b637440b3403d8cf2016488b910d202241f47ac81fd05ba017442181ee803f01b400d86791eb219e4882867900b200f4886901120fa007c003403d9a7e09b48869011007a41f2046c14503b6059c69f83c7198a02c433f80a4806b076c0b38d3f18a200d439982c70255007e36c849f003e2c7a045c0030115019e03385908117020c25b859118ee0dec06080670e220226240884f0842454c057406d8036003403680031db101b633c80031dd100d60d78c510e6600d2032c01b002e40ca031c0131f61017e8b787cf00bd016608786b500c60c1c0ad805907cd018e05f84bb1819017e1fc8d9b2265016e00d80171ed9015e37d806c80ab1ea48ba8dac806f000c01b404f87f62dea022c4310089012e627882f1b59012670480931bc900261fe8008807f0b740744009844a002201dc679223100de0128da88063335c6258dd6805f029c58b402d8182378a015c4af13cd009601286790036424a012c01b210d000600080a7041235dc50580650832035a004c64f00bd000e00480030182136c24c849d0a260124257808106ba0e441db8025005642f40068eda805719e486c800d1ddd009600184db018212742898499095e0204004835d07220edc09b80f901ee169c24384811c22127c28480250056374c8cd8d611e9500ae85c800d1dad009600184db0012030407c849d0a261264257808106ba0e441db8d8b026e012407b85a7090e120470880d302be0e6424f8509004a00ac0168df7005e003475a402f85ba04fc3a8874b07f2038c38583711eb900b6054802d001a3ac2016c2dd0f8a0242015c07b00561e141b6402b9aba2c4a00fc26d0e79007621280ad1515000e00f802b0006)) (q (ReplayFast.packedGroup 5 0x193c7ac808f221a0fdc63c40058002000c01d4001800a00940058001002231b2002c0190022001c002800b218e43240228085010e3ce4011805a8033002c07f8011803200440b04019810e026a008c00d0022003c00390c08023003c0098007008d003e1fe801303fa00a4007807500a60e6c1cf87270f12203c3d48b951b5a17ec17585290486004432c8be51039004629486cd0f121ea45ca831105d6127c0fe861522c61b4c41f80830f3e0b7c00887c8801f00a424f83fd0026063c295800f009601546d6880b101e20443fd88130e4e45bc38980510f820dbc5ca8241073a0e6c1748311003e032c06380191b3a005400d80a307060e14395872f00fe1c643ae87910f3e46ec3bc81730452073c03685090042187c37c83450fee0b7c37182690d4a0aea010c6ff0c321eac3fb400f8a5607f41fe8073097e1284423800f0e3200841b7807d0f6e005439185a300a1008625f88470caa1c6441f87ed0eba0ff400781fd07360e7c02b8021024a014439387210f12203c3e3801500320e0c1c28b950bf6208418886250a1e05cc30c855c804307f40108781002a20242d185fa804300843d4401f8a56007a014c1fd07fa0dcc64c87b70e461fec02880531b5a093c23b84bf108e1c6400a800f0145004e01681fd07fa003c014837319321edc39187fb00a2014c6d6824f08ee12fc00a8013108d00a6015802d001e0ff40fe849f00da020c28484c1005201c403a836f00fa090c3da87b70f7a1c8c3fd838700a236b400a846b01461cb425f4029801e0ff40fe839d07360e7c0178811105636b42fd85f90a5200dc39287270e761d343c487a9172a090c16d82d71c3a1b4c0a1883f108a0dac09d806b002a00643ae91bb0e8600a401c86a1056637cc06640398fbe332c0664037a27a0524029402f83fa1ca43898051227a014c3d482410296129c00a85250fcd00b60068007013900ae00d803f000e438c86280610e2601e2009c7190145001e00580070056178c41180030026147400e85b4802700ac009802e800f00bc0158d3f02ce178c41185af000e1b64009848f00d200dc033802c805f00b400384af0db2025408885e3005602042c68dd9005e0074020848f007202d401bc5e303460412015c037005a012402c8005012a00ac02080810a3a010c310404980b200140278007012a00ac24f80810b1a197c017806f0c4201248cd4059800a013c8318111000e3fec24f8c411bc1013e01b800518da00dc0028007012a12bc0278197042a37c4049404f8b1a00bc0278620805f001c25786d901da147403b802f0081013e0218101082604ca021c007093e1b6407680030b6a) (q (ReplayFast.packedGroup 3 0x21c16e80031e3a418c0079064800f001c00190d11e7a43240099066800b001485c400180b600041eb801c800b3cdc0078032800300040048030800300140068001006a001c860800b2172003c0438f3680130054002c00d00c5000600580010006001400490e721e2000c87a800721e6193c0438097044a023c8778ceb1a15002600080050022025c003800321e6439c7a290f5001243c2008c0050002001c00190f321ce3d1487a90f103fa0ff466b880f002e022c8774005800219e400880070006022c0029113220a445c886808707ee3d640fe8017004d00460008031000a19e411280070006444c88291170012) (ReplayFast.packedGroup 1 0xd007a003404380010016001a000c00b010e0014043800100063ce4792800100b6022c04c804c8007000c5ca871300b619e403090cc8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31558 : (runProg 6 (evenMask 217) (s31558,get4 s31558 0) p31558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h77 h83 h85 h89 h105 h114 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s31558 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7223 u83 83),(R u65 Z28 65)⟩,⟨Z1121,Z4816,Z1121,Z1121⟩,⟨Z1950,Z5359,Z1950,Z1950⟩,⟨Z2770,(R Z6430 u83 83),Z2770,Z2770⟩⟩,⟨⟨Z330,Z4050,(R (R Z7477 u77 77) u123 123),Z330⟩,⟨(R u122 Z1352 122),Z4994,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u112 Z2067 112),Z5549,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2991 122),Z6742,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z541,Z4310,(R (R Z7721 u89 89) u123 123),Z541⟩,⟨(R u96 Z1556 96),Z5116,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),Z5784,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6893,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z771 u77 77),Z4578,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1770,Z5224,Z1770,Z1770⟩,⟨(R u48 Z2466 48),Z6064,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3517,(R (R Z7071 u77 77) u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3829,(R Z7307 u83 83),(R u3 Z148 3)⟩,⟨(R u21 Z1160 21),Z4866,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1974,Z5396,Z1974,Z1974⟩,⟨(R (R Z2810 u51 51) u53 53),Z6534,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z377,Z4114,Z7525,Z377⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z5036,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z2151,Z5585,Z2151,Z2151⟩,⟨(R Z3024 u51 51),(R Z6766 u83 83),(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨Z593,Z4374,(R Z7813 u123 123),Z593⟩,⟨(R u32 Z1582 32),Z5147,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z5832,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3372,(R Z6941 u77 77),Z3372,Z3372⟩⟩,⟨⟨Z894,Z4658,Z894,Z894⟩,⟨Z1822,Z5256,Z1822,Z1822⟩,⟨(R u112 Z2484 112),Z6148,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3591,(R Z7097 u83 83),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3874,Z7356,(R u65 Z227 65)⟩,⟨(R u32 Z1209 32),Z4914,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2013,Z5432,Z2013,Z2013⟩,⟨Z2834,Z6608,Z2834,Z2834⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4182,(R (R Z7583 u83 83) u89 89),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u96 Z1445 96),Z5064,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z5689,Z2189,Z2189⟩,⟨(R u125 (R Z3152 u121 121) 125),Z6800,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z671,Z4442,Z671,Z671⟩,⟨(R u32 Z1639 32),Z5171,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2388 112),Z5869,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3433,(R (R Z6969 u83 83) u123 123),Z3433,Z3433⟩⟩,⟨⟨Z992,Z4734,Z992,Z992⟩,⟨Z1857,Z5276,Z1857,Z1857⟩,⟨(R (R Z2650 u50 50) u51 51),Z6276,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3656,Z7132,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z289,Z3986,(R (R (R Z7412 u77 77) u83 83) u89 89),Z289⟩,⟨(R u96 Z1245 96),Z4940,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2029,Z5502,Z2029,Z2029⟩,⟨Z2870,Z6717,Z2870,Z2870⟩⟩,⟨⟨Z501,Z4246,(R Z7623 u83 83),Z501⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5087,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z5744,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3211,(R (R Z6837 u89 89) u123 123),Z3211,Z3211⟩⟩,⟨⟨Z735,Z4506,Z735,Z735⟩,⟨(R u96 Z1656 96),Z5194,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z5996,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3463,Z7027,Z3463,Z3463⟩⟩,⟨⟨(R Z1037 u83 83),Z4766,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1899,Z5304,Z1899,Z1899⟩,⟨(R u113 Z2708 113),(R Z6352 u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3710,(R Z7175 u83 83),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3810,Z7251,(R u3 (R u1 Z89 1) 3)⟩,⟨Z1140,Z4824,Z1140,Z1140⟩,⟨Z1955,Z5373,Z1955,Z1955⟩,⟨Z2780,(R (R Z6444 u83 83) u123 123),Z2780,Z2780⟩⟩,⟨⟨Z341,Z4066,(R Z7491 u83 83),Z341⟩,⟨Z1362,Z5000,Z1362,Z1362⟩,⟨(R u112 Z2074 112),Z5558,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z6749 u77 77),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z548,Z4326,(R Z7764 u123 123),Z548⟩,⟨(R u96 Z1560 96),Z5132,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,Z5788,Z2295,Z2295⟩,⟨Z3318,Z6903,Z3318,Z3318⟩⟩,⟨⟨Z775,Z4594,Z775,Z775⟩,⟨Z1796,Z5229,Z1796,Z1796⟩,⟨(R u112 Z2472 112),Z6084,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3524,(R Z7078 u77 77),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3854,(R (R Z7321 u83 83) u89 89),Z160⟩,⟨Z1173,Z4885,Z1173,Z1173⟩,⟨Z1989,Z5402,Z1989,Z1989⟩,⟨Z2819,Z6552,Z2819,Z2819⟩⟩,⟨⟨Z383,Z4130,Z7534,Z383⟩,⟨(R u32 Z1414 32),Z5051,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2161 u41 41) u58 58),Z5603,(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨Z3077,Z6771,Z3077,Z3077⟩⟩,⟨⟨Z605,Z4390,Z605,Z605⟩,⟨(R u96 Z1602 96),Z5154,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z5841,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3380,Z6949,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4674,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1840,Z5260,Z1840,Z1840⟩,⟨(R u113 Z2514 113),Z6156,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3616,(R Z7102 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z261,Z3878,Z7366,Z261⟩,⟨(R u32 Z1216 32),Z4921,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2017,Z5459,Z2017,Z2017⟩,⟨Z2838,(R Z6624 u123 123),Z2838,Z2838⟩⟩,⟨⟨Z475,Z4198,(R Z7592 u83 83),Z475⟩,⟨(R u96 Z1452 96),Z5068,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2209,Z5695,Z2209,Z2209⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z6808 u83 83),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z679,Z4458,Z679,Z679⟩,⟨(R u96 Z1644 96),Z5176,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z5883,Z2401,Z2401⟩,⟨Z3439,(R Z6986 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z999,Z4743,Z999,Z999⟩,⟨Z1863,Z5283,Z1863,Z1863⟩,⟨Z2662,(R Z6287 u123 123),Z2662,Z2662⟩,⟨Z3663,Z7140,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4002,(R (R (R Z7421 u77 77) u83 83) u123 123),(R Z296 u66 66)⟩,⟨(R u57 Z1267 57),Z4948,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u48 Z2038 48),Z5508,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2879,Z6722,Z2879,Z2879⟩⟩,⟨⟨(R Z509 u66 66),Z4262,(R Z7689 u89 89),(R Z509 u66 66)⟩,⟨(R u32 Z1522 32),Z5094,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2253 48),Z5757,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3234 u61 61),(R Z6854 u123 123),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z739,Z4522,Z739,Z739⟩,⟨Z1723,Z5200,Z1723,Z1723⟩,⟨(R u112 Z2433 112),Z6012,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3489,Z7044,Z3489,Z3489⟩⟩,⟨⟨Z1041,Z4774,Z1041,Z1041⟩,⟨Z1907,Z5308,Z1907,Z1907⟩,⟨(R u113 Z2719 113),Z6380,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3716,Z7180,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3817,(R Z7263 u123 123),(R u3 (R u1 Z99 1) 3)⟩,⟨(R Z1144 u85 85),Z4847,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1960,Z5378,Z1960,Z1960⟩,⟨(R Z2785 u114 114),(R Z6510 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z349 u67 67),Z4082,(R Z7497 u83 83),(R Z349 u67 67)⟩,⟨Z1374,Z5015,Z1374,Z1374⟩,⟨(R u105 Z2113 105),Z5566,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u57 Z3003 57),Z6754,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4342,Z7783,(R Z562 u67 67)⟩,⟨(R u32 Z1574 32),Z5137,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u105 Z2326 105),Z5813,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3326,Z6913,Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4614,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5236,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2476 112),Z6114,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3536,Z7085,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z186,Z3860,(R Z7343 u89 89),Z186⟩,⟨(R (R Z1196 u83 83) u85 85),Z4899,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1996,Z5413,Z1996,Z1996⟩,⟨Z2823,(R Z6564 u123 123),Z2823,Z2823⟩⟩,⟨⟨Z392,Z4146,Z7553,Z392⟩,⟨(R u32 Z1425 32),Z5055,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2167 105),Z5658,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u122 Z3094 122),(R Z6783 u77 77),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z617,Z4410,Z617,Z617⟩,⟨(R u96 Z1606 96),Z5161,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z5852,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,Z6954,Z3395,Z3395⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4690,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1847,Z5265,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6212,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R Z7119 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3882,(R Z7386 u123 123),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),Z4927,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z5472,Z2021,Z2021⟩,⟨Z2852,(R Z6666 u123 123),Z2852,Z2852⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4214,(R Z7600 u83 83),(R (R Z484 u2 2) u9 9)⟩,⟨Z1463,Z5072,Z1463,Z1463⟩,⟨(R u105 Z2217 105),Z5704,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R (R Z3180 u58 58) u61 61),(R Z6813 u83 83),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z695,Z4474,Z695,Z695⟩,⟨(R u96 Z1648 96),Z5182,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z5958,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3449,(R Z6999 u123 123),Z3449,Z3449⟩⟩,⟨⟨Z1014,Z4751,Z1014,Z1014⟩,⟨Z1868,Z5292,Z1868,Z1868⟩,⟨Z2672,(R Z6310 u77 77),Z2672,Z2672⟩,⟨Z3670,Z7148,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4018,(R (R Z7438 u77 77) u89 89),(R u3 Z305 3)⟩,⟨Z1312,Z4971,Z1312,Z1312⟩,⟨(R u48 Z2045 48),Z5526,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2888,Z6727,Z2888,Z2888⟩⟩,⟨⟨(R u3 Z517 3),Z4278,(R Z7699 u89 89),(R u3 Z517 3)⟩,⟨(R u32 Z1532 32),Z5104,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2260 48),Z5764,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u125 Z3252 125),Z6869,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z744,Z4538,Z744,Z744⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5204,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6030,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3496,Z7054,Z3496,Z3496⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4785,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1922 u97 97),Z5328,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2749,(R (R Z6406 u83 83) u89 89),Z2749,Z2749⟩,⟨Z3750,(R Z7202 u83 83),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3825,(R (R Z7296 u77 77) u89 89),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1148,Z4861,Z1148,Z1148⟩,⟨Z1970,Z5390,Z1970,Z1970⟩,⟨Z2796,(R Z6520 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z354,Z4098,(R Z7514 u89 89),Z354⟩,⟨Z1385,Z5030,Z1385,Z1385⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z5581,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u57 Z3011 57),Z6760,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z567,Z4358,(R Z7792 u123 123),Z567⟩,⟨(R u32 Z1578 32),Z5143,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u125 (R u105 Z2333 105) 125),Z5817,(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,⟨Z3335,(R Z6930 u123 123),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4638,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z5250,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z6130,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3572,Z7090,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3864,(R Z7348 u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4904,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2006,Z5423,Z2006,Z2006⟩,⟨Z2830,Z6584,Z2830,Z2830⟩⟩,⟨⟨Z404,Z4162,(R (R Z7578 u83 83) u89 89),Z404⟩,⟨(R u32 Z1432 32),Z5060,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2171 105),Z5680,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u125 Z3135 125),(R Z6793 u83 83),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z634,Z4426,Z634,Z634⟩,⟨(R u32 Z1630 32),Z5166,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2378 112),Z5860,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3415,(R Z6961 u83 83),Z3415,Z3415⟩⟩,⟨⟨(R u3 Z953 3),Z4718,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1852,Z5271,Z1852,Z1852⟩,⟨Z2645,(R Z6250 u89 89),Z2645,Z2645⟩,⟨Z3639,(R Z7124 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z281,Z3886,(R (R Z7400 u77 77) u89 89),Z281⟩,⟨(R u96 Z1238 96),Z4933,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z5481,Z2025,Z2025⟩,⟨Z2865,(R Z6694 u123 123),Z2865,Z2865⟩⟩,⟨⟨Z492,Z4230,(R (R Z7610 u83 83) u123 123),Z492⟩,⟨(R u21 Z1477 21),Z5081,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u105 Z2228 105),Z5721,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R u125 (R u122 Z3189 122) 125),(R Z6830 u89 89),(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩,⟨⟨(R Z720 u77 77),Z4490,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1652 96),Z5186,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),(R Z5979 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,(R Z7007 u123 123),Z3456,Z3456⟩⟩,⟨⟨Z1030,Z4760,Z1030,Z1030⟩,⟨Z1873,Z5299,Z1873,Z1873⟩,⟨(R Z2676 u114 114),(R Z6336 u77 77),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3680,(R Z7161 u123 123),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z310,Z4034,(R Z7444 u77 77),Z310⟩,⟨(R Z1333 u58 58),Z4977,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2058 112),Z5537,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u49 Z2908 49) 57),Z6734,(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨(R u3 Z529 3),Z4294,(R Z7706 u89 89),(R u3 Z529 3)⟩,⟨(R u96 Z1546 96),Z5110,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2274 112),Z5772,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6887,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z748,Z4558,Z748,Z748⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5213,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2459 48),(R Z6044 u77 77),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3510,Z7060,Z3510,Z3510⟩⟩,⟨⟨(R u21 Z1101 21),Z4795,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1931,Z5339,Z1931,Z1931⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6414 u83 83),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3759,(R (R Z7216 u83 83) u89 89),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R (R Z7225 u83 83) u123 123),(R u65 Z29 65)⟩,⟨Z1134,Z4818,Z1134,Z1134⟩,⟨Z1951,Z5361,Z1951,Z1951⟩,⟨Z2774,(R Z6432 u83 83),Z2774,Z2774⟩⟩,⟨⟨Z334,Z4054,(R (R Z7481 u77 77) u123 123),Z334⟩,⟨(R u122 Z1353 122),Z4996,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2070 112),Z5555,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z6743,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z542,Z4314,Z7735,Z542⟩,⟨(R u96 Z1557 96),Z5122,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2285 112),Z5785,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6896,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z772 u77 77),Z4582,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u3 Z1772 3),Z5225,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2467 48),Z6066,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3519,(R Z7072 u77 77),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3830,(R Z7309 u89 89),(R u3 Z150 3)⟩,⟨(R u21 Z1161 21),Z4875,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1975,Z5397,Z1975,Z1975⟩,⟨Z2816,Z6536,Z2816,Z2816⟩⟩,⟨⟨Z378,Z4118,Z7526,Z378⟩,⟨(R (R Z1411 u83 83) u123 123),Z5043,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2154,Z5586,Z2154,Z2154⟩,⟨Z3052,(R Z6768 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z594,Z4378,(R Z7835 u123 123),Z594⟩,⟨(R u96 Z1599 96),Z5151,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z5833,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3375,(R (R Z6944 u77 77) u123 123),Z3375,Z3375⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4662,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1828,Z5257,Z1828,Z1828⟩,⟨(R u112 Z2485 112),Z6152,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3613,(R Z7098 u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3875,Z7357,(R u65 Z233 65)⟩,⟨(R u32 Z1210 32),Z4915,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2014,Z5445,Z2014,Z2014⟩,⟨Z2835,Z6612,Z2835,Z2835⟩⟩,⟨⟨Z459,Z4186,(R (R Z7584 u83 83) u89 89),Z459⟩,⟨(R u96 Z1446 96),Z5065,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2198,Z5691,Z2198,Z2198⟩,⟨(R u125 (R Z3153 u121 121) 125),Z6802,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z676,Z4446,Z676,Z676⟩,⟨(R u32 Z1640 32),Z5172,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2389 112),Z5870,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3434,(R Z6982 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z993,Z4737,Z993,Z993⟩,⟨Z1858,Z5280,Z1858,Z1858⟩,⟨(R (R Z2651 u50 50) u51 51),Z6278,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3658,Z7133,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z293,Z3990,(R (R Z7413 u77 77) u83 83),Z293⟩,⟨(R u96 Z1247 96),Z4944,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,Z5503,Z2030,Z2030⟩,⟨Z2872,(R Z6718 u83 83),Z2872,Z2872⟩⟩,⟨⟨Z504,Z4250,(R (R Z7625 u83 83) u123 123),Z504⟩,⟨Z1519,Z5088,Z1519,Z1519⟩,⟨(R u48 Z2247 48),Z5745,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3228,Z6842,Z3228,Z3228⟩⟩,⟨⟨Z736,Z4510,Z736,Z736⟩,⟨(R u96 Z1657 96),Z5196,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z5998,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3465,(R Z7029 u123 123),Z3465,Z3465⟩⟩,⟨⟨(R Z1038 u83 83),Z4767,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1900,Z5305,Z1900,Z1900⟩,⟨(R u125 (R u113 Z2712 113) 125),Z6366,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,⟨Z3712,(R Z7177 u89 89),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3811,Z7253,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1141,Z4825,Z1141,Z1141⟩,⟨Z1956,Z5374,Z1956,Z1956⟩,⟨(R Z2781 u114 114),(R Z6494 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z346,Z4070,(R Z7493 u83 83),Z346⟩,⟨Z1363,Z5001,Z1363,Z1363⟩,⟨(R u112 Z2076 112),Z5559,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z6750,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z557,Z4330,Z7771,Z557⟩,⟨(R u96 Z1561 96),Z5133,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2304,Z5793,Z2304,Z2304⟩,⟨Z3320,Z6908,Z3320,Z3320⟩⟩,⟨⟨Z777,Z4602,Z777,Z777⟩,⟨Z1797,Z5230,Z1797,Z1797⟩,⟨(R u112 Z2473 112),Z6086,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3525,(R (R Z7080 u77 77) u123 123),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z161,Z3857,(R Z7323 u83 83),Z161⟩,⟨Z1184,Z4887,Z1184,Z1184⟩,⟨Z1990,Z5404,Z1990,Z1990⟩,⟨Z2820,Z6556,Z2820,Z2820⟩⟩,⟨⟨Z385,Z4134,(R Z7537 u123 123),Z385⟩,⟨(R u32 Z1418 32),Z5052,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2162 u58 58),Z5624,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3078 u58 58),Z6773,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z612,Z4394,Z612,Z612⟩,⟨(R u96 Z1603 96),Z5155,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z5842,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3392,Z6950,Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4678,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1843,Z5261,Z1843,Z1843⟩,⟨(R u113 Z2517 113),(R Z6164 u123 123),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,(R Z7103 u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z262,Z3879,(R Z7368 u123 123),Z262⟩,⟨(R u32 Z1218 32),Z4923,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,Z5464,Z2018,Z2018⟩,⟨Z2839,Z6656,Z2839,Z2839⟩⟩,⟨⟨Z478,Z4202,(R Z7593 u83 83),Z478⟩,⟨(R u96 Z1456 96),Z5069,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2210 u41 41),Z5697,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R Z6809 u83 83),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z680,Z4462,Z680,Z680⟩,⟨(R u96 Z1645 96),Z5178,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z5887,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3441,(R Z6987 u89 89),Z3441,Z3441⟩⟩,⟨⟨Z1001,Z4744,Z1001,Z1001⟩,⟨Z1865,Z5284,Z1865,Z1865⟩,⟨Z2663,(R Z6288 u123 123),Z2663,Z2663⟩,⟨Z3665,Z7141,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4006,(R (R Z7434 u77 77) u89 89),(R Z298 u66 66)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4950,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2039 48),Z5522,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2882,Z6723,Z2882,Z2882⟩⟩,⟨⟨(R Z510 u66 66),Z4266,(R Z7691 u89 89),(R Z510 u66 66)⟩,⟨(R u32 Z1523 32),Z5096,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2254 48),Z5758,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3235 u61 61),Z6857,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z740,Z4526,Z740,Z740⟩,⟨(R (R Z1733 u33 33) u50 50),Z5201,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6014,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3491,Z7049,Z3491,Z3491⟩⟩,⟨⟨(R u21 Z1044 21),Z4776,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1918 u97 97),Z5309,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6381,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,⟨Z3719,Z7182,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3820,(R Z7270 u123 123),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1145 u85 85),Z4848,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1966,Z5380,Z1966,Z1966⟩,⟨(R Z2786 u114 114),(R Z6512 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z351 u67 67),Z4086,(R (R Z7499 u83 83) u123 123),(R Z351 u67 67)⟩,⟨Z1375,Z5017,Z1375,Z1375⟩,⟨(R u105 Z2116 105),Z5568,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3005,Z6756,Z3005,Z3005⟩⟩,⟨⟨(R Z563 u67 67),Z4346,(R Z7785 u123 123),(R Z563 u67 67)⟩,⟨(R u32 Z1575 32),Z5138,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u125 (R u105 Z2327 105) 125),Z5814,(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,⟨Z3328,(R Z6915 u123 123),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4618,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5241,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2477 112),(R Z6118 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3559,Z7086,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z187,Z3861,(R Z7344 u89 89),Z187⟩,⟨(R (R Z1197 u83 83) u85 85),Z4900,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2001,Z5414,Z2001,Z2001⟩,⟨Z2827,Z6570,Z2827,Z2827⟩⟩,⟨⟨Z398,Z4150,(R Z7555 u123 123),Z398⟩,⟨(R u32 Z1426 32),Z5056,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z5666,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨(R Z3103 u123 123),(R Z6787 u77 77),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z621,Z4414,Z621,Z621⟩,⟨(R u96 Z1607 96),Z5163,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z5857,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3397,Z6955,Z3397,Z3397⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4694,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1848,Z5266,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6216,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3632,(R Z7120 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3883,(R Z7390 u123 123),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1232 96),Z4929,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2022,Z5477,Z2022,Z2022⟩,⟨Z2853,(R Z6668 u123 123),Z2853,Z2853⟩⟩,⟨⟨Z488,Z4218,(R Z7601 u83 83),Z488⟩,⟨Z1466,Z5076,Z1466,Z1466⟩,⟨(R u105 Z2219 105),Z5706,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z6814 u83 83),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z697,Z4478,Z697,Z697⟩,⟨(R u96 Z1649 96),Z5183,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z5963,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3452,Z7003,Z3452,Z3452⟩⟩,⟨⟨Z1015,Z4752,Z1015,Z1015⟩,⟨Z1869,Z5293,Z1869,Z1869⟩,⟨Z2673,(R Z6316 u77 77),Z2673,Z2673⟩,⟨Z3672,(R Z7150 u123 123),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4022,(R (R Z7439 u77 77) u89 89),(R u3 Z306 3)⟩,⟨Z1315,Z4972,Z1315,Z1315⟩,⟨(R u48 Z2047 48),Z5528,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2890,(R Z6729 u123 123),Z2890,Z2890⟩⟩,⟨⟨Z518,Z4282,(R Z7700 u89 89),Z518⟩,⟨(R u32 Z1533 32),Z5107,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2261 48),Z5766,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u125 Z3253 125),Z6870,(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨Z745,Z4546,Z745,Z745⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5206,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z6032,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3501,(R Z7055 u83 83),Z3501,Z3501⟩⟩,⟨⟨Z1095,Z4789,Z1095,Z1095⟩,⟨(R Z1923 u97 97),Z5330,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2750,(R (R Z6408 u83 83) u89 89),Z2750,Z2750⟩,⟨Z3755,Z7205,Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3826,(R Z7297 u77 77),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u21 Z1149 21),Z4862,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1971,Z5391,Z1971,Z1971⟩,⟨Z2797,(R (R Z6525 u89 89) u123 123),Z2797,Z2797⟩⟩,⟨⟨Z357,Z4102,(R Z7516 u89 89),Z357⟩,⟨(R (R Z1407 u83 83) u89 89),Z5032,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z5582,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u57 Z3012 57),(R Z6762 u123 123),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z588,Z4362,Z7804,Z588⟩,⟨(R u32 Z1579 32),Z5144,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u125 Z2335 125),Z5819,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3337,(R Z6932 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4642,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1819,Z5251,Z1819,Z1819⟩,⟨(R u112 Z2481 112),Z6134,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3579,Z7091,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3866,(R Z7349 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨Z1201,Z4909,Z1201,Z1201⟩,⟨Z2007,Z5426,Z2007,Z2007⟩,⟨Z2831,Z6586,Z2831,Z2831⟩⟩,⟨⟨Z405,Z4166,(R (R Z7579 u83 83) u89 89),Z405⟩,⟨Z1437,Z5061,Z1437,Z1437⟩,⟨(R u122 (R u105 Z2172 105) 122),Z5685,(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨(R u125 Z3141 125),(R Z6795 u89 89),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4430,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1633 32),Z5167,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z5862,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3417,(R Z6965 u83 83),Z3417,Z3417⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4726,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1853,Z5272,Z1853,Z1853⟩,⟨Z2646,(R Z6252 u89 89),Z2646,Z2646⟩,⟨Z3641,(R (R Z7126 u89 89) u123 123),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z283,Z3974,(R Z7402 u77 77),Z283⟩,⟨(R u96 Z1241 96),Z4935,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2026,Z5487,Z2026,Z2026⟩,⟨Z2866,(R Z6696 u123 123),Z2866,Z2866⟩⟩,⟨⟨Z495,Z4234,(R Z7618 u83 83),Z495⟩,⟨(R u21 Z1480 21),Z5082,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u105 Z2230 105),Z5723,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R u125 (R u122 Z3190 122) 125),(R Z6831 u89 89),(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨(R Z721 u77 77),Z4494,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1653 96),Z5188,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z5990,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3458,Z7011,Z3458,Z3458⟩⟩,⟨⟨Z1031,Z4761,Z1031,Z1031⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5301,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2677 u114 114),(R (R Z6342 u77 77) u123 123),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3684,Z7163,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4038,(R Z7456 u77 77),(R u3 Z317 3)⟩,⟨(R u122 Z1348 122),Z4979,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2061 112),Z5543,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z2984 122),(R Z6735 u83 83),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R u3 Z530 3),Z4298,(R Z7708 u89 89),(R u3 Z530 3)⟩,⟨(R u96 Z1547 96),Z5111,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2275 112),Z5775,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6888 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z749,Z4566,Z749,Z749⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5217,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2460 48),Z6045,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3512,Z7064,Z3512,Z3512⟩⟩,⟨⟨(R u21 Z1102 21),Z4802,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1934,Z5353,Z1934,Z1934⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6418 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3760,(R Z7217 u83 83),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R Z7239 u89 89),(R u65 Z31 65)⟩,⟨Z1137,Z4819,Z1137,Z1137⟩,⟨Z1953,Z5362,Z1953,Z1953⟩,⟨Z2775,(R Z6434 u83 83),Z2775,Z2775⟩⟩,⟨⟨Z335,Z4058,(R (R Z7484 u77 77) u123 123),Z335⟩,⟨(R Z1354 u89 89),Z4998,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2071 112),Z5556,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z6746 u123 123),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z544,Z4318,(R Z7739 u123 123),Z544⟩,⟨(R u96 Z1558 96),Z5129,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2286 112),Z5786,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6897,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z773 u77 77),Z4586,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u3 Z1774 3),Z5227,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2469 48),Z6080,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3521,(R Z7073 u77 77),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3831,Z7314,Z158⟩,⟨(R u21 Z1164 21),Z4876,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1976,Z5399,Z1976,Z1976⟩,⟨Z2817,Z6548,Z2817,Z2817⟩⟩,⟨⟨Z379,Z4122,(R Z7529 u123 123),Z379⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z5045,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R Z2158 u41 41),Z5592,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R Z3073 u58 58),Z6769,(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z595,Z4382,(R Z7838 u123 123),Z595⟩,⟨(R u96 Z1600 96),Z5152,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z5836,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3376,(R Z6946 u83 83),Z3376,Z3376⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4666,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1832,Z5258,Z1832,Z1832⟩,⟨(R u112 Z2487 112),Z6153,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3614,(R Z7099 u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3876,(R Z7360 u123 123),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1212 32),Z4916,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2015,Z5453,Z2015,Z2015⟩,⟨Z2836,Z6614,Z2836,Z2836⟩⟩,⟨⟨Z471,Z4190,(R (R (R Z7586 u83 83) u89 89) u123 123),Z471⟩,⟨(R u96 Z1450 96),Z5066,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2207,Z5692,Z2207,Z2207⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z6804 u123 123),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z677,Z4450,Z677,Z677⟩,⟨(R u32 Z1642 32),Z5173,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z5871,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3436,(R Z6983 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z995,Z4739,Z995,Z995⟩,⟨Z1859,Z5281,Z1859,Z1859⟩,⟨Z2659,(R Z6285 u123 123),Z2659,Z2659⟩,⟨Z3660,(R Z7135 u123 123),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3994,(R (R Z7414 u77 77) u83 83),(R Z294 u66 66)⟩,⟨Z1255,Z4945,Z1255,Z1255⟩,⟨(R u48 Z2032 48),Z5505,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2876,(R Z6720 u89 89),Z2876,Z2876⟩⟩,⟨⟨(R Z506 u66 66),Z4254,(R (R Z7628 u83 83) u123 123),(R Z506 u66 66)⟩,⟨(R u32 Z1520 32),Z5091,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2248 48),Z5746,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3232 u61 61),Z6843,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z737,Z4514,Z737,Z737⟩,⟨(R u96 Z1658 96),Z5197,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z6006,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3467,(R Z7032 u123 123),Z3467,Z3467⟩⟩,⟨⟨(R Z1039 u83 83),Z4768,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1901,Z5306,Z1901,Z1901⟩,⟨(R u113 Z2713 113),Z6370,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3713,Z7178,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3813,Z7259,(R u3 (R u1 Z91 1) 3)⟩,⟨(R Z1142 u85 85),Z4839,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1958,Z5375,Z1958,Z1958⟩,⟨(R Z2782 u114 114),(R Z6500 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z347 u67 67),Z4074,(R Z7495 u83 83),(R Z347 u67 67)⟩,⟨Z1371,Z5007,Z1371,Z1371⟩,⟨Z2079,Z5563,Z2079,Z2079⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z6751 u83 83),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R Z559 u67 67),Z4334,(R Z7774 u123 123),(R Z559 u67 67)⟩,⟨Z1572,Z5134,Z1572,Z1572⟩,⟨(R (R Z2318 u41 41) u61 61),Z5800,(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3322,Z6911,Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4606,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1799,Z5231,Z1799,Z1799⟩,⟨(R u112 Z2474 112),Z6106,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3528,(R Z7082 u83 83),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z184,Z3858,(R Z7326 u83 83),Z184⟩,⟨Z1194,Z4888,Z1194,Z1194⟩,⟨Z1991,Z5406,Z1991,Z1991⟩,⟨Z2821,(R Z6561 u123 123),Z2821,Z2821⟩⟩,⟨⟨Z386,Z4138,Z7541,Z386⟩,⟨(R u32 Z1419 32),Z5053,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2164 105),Z5649,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u122 Z3092 122),(R Z6777 u123 123),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z614,Z4398,Z614,Z614⟩,⟨(R u96 Z1604 96),Z5158,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z5848,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3393,Z6951,Z3393,Z3393⟩⟩,⟨⟨Z920,Z4682,Z920,Z920⟩,⟨Z1845,Z5263,Z1845,Z1845⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R Z6182 u83 83),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩,⟨Z3618,(R (R Z7105 u83 83) u123 123),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z263,Z3880,Z7372,Z263⟩,⟨(R u32 Z1219 32),Z4924,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2019,Z5470,Z2019,Z2019⟩,⟨Z2840,Z6658,Z2840,Z2840⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4206,(R (R Z7595 u83 83) u123 123),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z5070,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2211 u41 41),Z5702,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3158,(R Z6810 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z689,Z4466,Z689,Z689⟩,⟨(R u96 Z1646 96),Z5179,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z5955,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3446,(R Z6988 u89 89),Z3446,Z3446⟩⟩,⟨⟨Z1005,Z4745,Z1005,Z1005⟩,⟨Z1866,Z5285,Z1866,Z1866⟩,⟨Z2664,(R (R Z6298 u77 77) u83 83),Z2664,Z2664⟩,⟨Z3666,(R Z7143 u123 123),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4010,(R (R Z7435 u77 77) u89 89),(R Z299 u66 66)⟩,⟨Z1307,Z4957,Z1307,Z1307⟩,⟨(R u48 Z2041 48),Z5524,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2885,Z6725,Z2885,Z2885⟩⟩,⟨⟨(R Z511 u66 66),Z4270,(R Z7693 u89 89),(R Z511 u66 66)⟩,⟨(R u32 Z1530 32),Z5097,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2255 48),Z5759,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3236,Z6858,Z3236,Z3236⟩⟩,⟨⟨Z741,Z4530,Z741,Z741⟩,⟨(R (R Z1734 u2 2) u33 33),Z5202,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2435 112),Z6016,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3493,(R Z7051 u123 123),Z3493,Z3493⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4777,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1919 u97 97),Z5310,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2734,Z6384,Z2734,Z2734⟩,⟨Z3733,Z7184,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3823,(R Z7281 u123 123),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1146 u85 85),Z4854,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1968,Z5381,Z1968,Z1968⟩,⟨Z2787,(R Z6516 u89 89),Z2787,Z2787⟩⟩,⟨⟨(R Z352 u67 67),Z4090,(R Z7512 u89 89),(R Z352 u67 67)⟩,⟨Z1376,Z5019,Z1376,Z1376⟩,⟨(R u105 Z2122 105),Z5570,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z3006,Z6758,Z3006,Z3006⟩⟩,⟨⟨(R Z564 u67 67),Z4350,Z7787,(R Z564 u67 67)⟩,⟨(R u32 Z1576 32),Z5139,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u125 Z2329 125),Z5815,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3331,(R Z6921 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4626,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5242,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2478 112),(R Z6120 u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3564,Z7087,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3862,(R Z7345 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1198 u85 85),Z4901,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2002,Z5416,Z2002,Z2002⟩,⟨Z2828,Z6578,Z2828,Z2828⟩⟩,⟨⟨Z401,Z4154,Z7557,Z401⟩,⟨(R u32 Z1430 32),Z5058,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2169 105),Z5671,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u125 Z3133 125),(R Z6788 u77 77),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z622,Z4418,Z622,Z622⟩,⟨(R u96 Z1608 96),Z5164,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z5858,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3399,(R Z6957 u123 123),Z3399,Z3399⟩⟩,⟨⟨Z941,Z4710,Z941,Z941⟩,⟨Z1850,Z5267,Z1850,Z1850⟩,⟨(R (R Z2626 u83 83) u123 123),(R Z6242 u83 83),(R (R Z2626 u83 83) u123 123),(R (R Z2626 u83 83) u123 123)⟩,⟨Z3633,(R Z7122 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z276,Z3884,(R Z7393 u123 123),Z276⟩,⟨(R u96 Z1235 96),Z4931,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2023,Z5478,Z2023,Z2023⟩,⟨Z2862,Z6676,Z2862,Z2862⟩⟩,⟨⟨Z489,Z4222,(R (R Z7603 u83 83) u123 123),Z489⟩,⟨Z1472,Z5078,Z1472,Z1472⟩,⟨Z2224,Z5707,Z2224,Z2224⟩,⟨(R Z3182 u61 61),(R (R Z6816 u83 83) u123 123),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R Z718 u77 77),Z4482,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1650 96),Z5184,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z5974,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3454,Z7004,Z3454,Z3454⟩⟩,⟨⟨Z1027,Z4754,Z1027,Z1027⟩,⟨Z1870,Z5294,Z1870,Z1870⟩,⟨Z2674,(R Z6328 u77 77),Z2674,Z2674⟩,⟨Z3675,Z7158,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z308,Z4026,(R (R Z7440 u77 77) u89 89),Z308⟩,⟨(R Z1329 u58 58),Z4973,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u48 Z2048 48),Z5531,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2891,Z6731,Z2891,Z2891⟩⟩,⟨⟨Z519,Z4286,(R Z7701 u89 89),Z519⟩,⟨(R u32 Z1534 32),Z5108,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2269 112),Z5768,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3262 u123 123),(R Z6872 u123 123),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z746,Z4550,Z746,Z746⟩,⟨Z1749,Z5208,Z1749,Z1749⟩,⟨(R u48 Z2457 48),Z6035,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3505,(R Z7057 u89 89),Z3505,Z3505⟩⟩,⟨⟨(R u21 Z1096 21),Z4791,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1924,Z5333,Z1924,Z1924⟩,⟨Z2754,(R Z6410 u83 83),Z2754,Z2754⟩,⟨Z3756,Z7209,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3827,(R Z7302 u77 77),Z141⟩,⟨(R u21 Z1151 21),Z4864,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1972,Z5393,Z1972,Z1972⟩,⟨Z2807,(R (R Z6526 u89 89) u123 123),Z2807,Z2807⟩⟩,⟨⟨Z360,Z4106,(R Z7517 u89 89),Z360⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z5034,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z5583,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R u57 Z3015 57),(R Z6764 u77 77),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z590,Z4366,(R Z7806 u123 123),Z590⟩,⟨(R u32 Z1580 32),Z5145,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u125 (R u105 Z2338 105) 125),Z5821,(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,⟨Z3339,(R (R Z6933 u77 77) u83 83),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4646,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,Z5254,Z1820,Z1820⟩,⟨(R u112 Z2482 112),Z6138,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3583,(R Z7093 u123 123),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3868,(R (R Z7351 u89 89) u123 123),(R Z192 u67 67)⟩,⟨(R u32 Z1203 32),Z4910,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2009,Z5427,Z2009,Z2009⟩,⟨Z2832,(R Z6596 u123 123),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R (R Z7580 u83 83) u89 89),(R u65 Z434 65)⟩,⟨(R u96 Z1440 96),Z5062,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2178 122),Z5686,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u125 Z3147 125),Z6796,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4434,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),Z5168,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),Z5865,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3420,(R Z6966 u83 83),Z3420,Z3420⟩⟩,⟨⟨Z989,Z4730,Z989,Z989⟩,⟨Z1854,Z5273,Z1854,Z1854⟩,⟨Z2647,Z6262,Z2647,Z2647⟩,⟨Z3644,Z7128,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z287,Z3978,(R Z7406 u77 77),Z287⟩,⟨(R u96 Z1242 96),Z4936,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2027,Z5488,Z2027,Z2027⟩,⟨Z2867,Z6714,Z2867,Z2867⟩⟩,⟨⟨Z497,Z4238,(R Z7619 u83 83),Z497⟩,⟨(R u21 Z1483 21),Z5083,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2240 u123 123),Z5733,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u125 (R u122 Z3191 122) 125),(R Z6833 u89 89),(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩,⟨⟨Z723,Z4498,Z723,Z723⟩,⟨(R u96 Z1654 96),Z5189,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2427,Z5992,Z2427,Z2427⟩,⟨Z3460,Z7022,Z3460,Z3460⟩⟩,⟨⟨Z1034,Z4763,Z1034,Z1034⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5302,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2678 u114 114),(R (R Z6344 u77 77) u123 123),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3707,(R Z7165 u123 123),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z320,Z4042,(R (R Z7459 u77 77) u123 123),Z320⟩,⟨(R u122 Z1349 122),Z4985,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u112 Z2064 112),Z5544,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z2985 122),(R Z6737 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z531,Z4302,(R (R Z7710 u89 89) u123 123),Z531⟩,⟨(R u96 Z1548 96),Z5113,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2279 112),Z5777,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6890 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z767,Z4570,Z767,Z767⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5221,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2461 48),(R Z6050 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3514,(R Z7066 u123 123),Z3514,Z3514⟩⟩,⟨⟨(R u21 Z1105 21),Z4812,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1943,Z5356,Z1943,Z1943⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6426 u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3761,(R Z7218 u83 83),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3799,Z7248,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1139,Z4822,Z1139,Z1139⟩,⟨Z1954,Z5368,Z1954,Z1954⟩,⟨Z2776,(R (R Z6442 u83 83) u123 123),Z2776,Z2776⟩⟩,⟨⟨Z336,Z4062,(R (R Z7490 u83 83) u89 89),Z336⟩,⟨Z1360,Z4999,Z1360,Z1360⟩,⟨(R u112 Z2073 112),Z5557,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6748,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z545,Z4322,(R Z7761 u123 123),Z545⟩,⟨(R u96 Z1559 96),Z5130,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2287 112),Z5787,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6899 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z774 u77 77),Z4590,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5228,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6081,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3522,(R Z7074 u77 77),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z159,Z3832,(R Z7318 u123 123),Z159⟩,⟨Z1168,Z4881,Z1168,Z1168⟩,⟨Z1977,Z5401,Z1977,Z1977⟩,⟨Z2818,Z6550,Z2818,Z2818⟩⟩,⟨⟨Z380,Z4126,Z7533,Z380⟩,⟨Z1413,Z5046,Z1413,Z1413⟩,⟨(R (R Z2159 u41 41) u58 58),Z5597,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R Z3075 u58 58),Z6770,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z600,Z4386,Z600,Z600⟩,⟨(R u96 Z1601 96),Z5153,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z5837,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3378,(R Z6948 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4670,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z5259,Z1834,Z1834⟩,⟨(R u113 Z2511 113),Z6154,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,(R Z7101 u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z247,Z3877,Z7364,Z247⟩,⟨(R u32 Z1215 32),Z4917,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,Z5455,Z2016,Z2016⟩,⟨Z2837,(R Z6622 u123 123),Z2837,Z2837⟩⟩,⟨⟨Z472,Z4194,(R Z7591 u83 83),Z472⟩,⟨(R u96 Z1451 96),Z5067,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2208,Z5694,Z2208,Z2208⟩,⟨(R u125 Z3155 125),(R (R Z6807 u83 83) u89 89),(R u125 Z3155 125),(R u125 Z3155 125)⟩⟩,⟨⟨Z678,Z4454,Z678,Z678⟩,⟨(R u96 Z1643 96),Z5174,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2399,Z5872,Z2399,Z2399⟩,⟨Z3437,(R Z6984 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z997,Z4741,Z997,Z997⟩,⟨Z1860,Z5282,Z1860,Z1860⟩,⟨Z2660,(R Z6286 u123 123),Z2660,Z2660⟩,⟨Z3661,Z7139,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3998,(R (R Z7418 u77 77) u83 83),(R Z295 u66 66)⟩,⟨(R u57 Z1258 57),Z4946,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u48 Z2035 48),Z5506,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2878,Z6721,Z2878,Z2878⟩⟩,⟨⟨(R Z507 u66 66),Z4258,(R Z7688 u89 89),(R Z507 u66 66)⟩,⟨(R u32 Z1521 32),Z5093,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2249 48),Z5749,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3233 u61 61),Z6850,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z738,Z4518,Z738,Z738⟩,⟨Z1712,Z5198,Z1712,Z1712⟩,⟨(R u112 Z2432 112),Z6008,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3488,(R Z7042 u89 89),Z3488,Z3488⟩⟩,⟨⟨(R Z1040 u83 83),Z4773,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1906,Z5307,Z1906,Z1906⟩,⟨(R u125 (R u113 Z2718 113) 125),Z6378,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,⟨Z3715,Z7179,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3816,Z7261,(R u3 (R u1 Z92 1) 3)⟩,⟨(R Z1143 u85 85),Z4842,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1959,Z5376,Z1959,Z1959⟩,⟨(R Z2783 u114 114),(R Z6504 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z348 u67 67),Z4078,(R Z7496 u83 83),(R Z348 u67 67)⟩,⟨Z1373,Z5014,Z1373,Z1373⟩,⟨(R u105 Z2110 105),Z5564,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u57 Z3000 57),(R Z6753 u89 89),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4338,Z7782,(R Z560 u67 67)⟩,⟨(R u32 Z1573 32),Z5136,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2320 u41 41) u61 61),Z5811,(R (R Z2320 u41 41) u61 61),(R (R Z2320 u41 41) u61 61)⟩,⟨Z3324,Z6912,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4610,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1808,Z5235,Z1808,Z1808⟩,⟨(R u112 Z2475 112),(R Z6110 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3533,(R Z7084 u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z185,Z3859,(R (R Z7330 u83 83) u123 123),Z185⟩,⟨(R (R Z1195 u83 83) u85 85),Z4892,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1993,Z5407,Z1993,Z1993⟩,⟨Z2822,(R Z6562 u123 123),Z2822,Z2822⟩⟩,⟨⟨Z389,Z4142,(R Z7544 u123 123),Z389⟩,⟨(R u32 Z1420 32),Z5054,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u122 (R u105 Z2165 105) 122),Z5652,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨(R u122 Z3093 122),(R (R Z6782 u77 77) u89 89),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z616,Z4406,Z616,Z616⟩,⟨(R u96 Z1605 96),Z5160,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z5849,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3394,Z6953,Z3394,Z3394⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4686,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1846,Z5264,Z1846,Z1846⟩,⟨(R u113 Z2602 113),Z6196,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3619,(R Z7118 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z267,Z3881,(R Z7375 u123 123),Z267⟩,⟨(R u32 Z1221 32),Z4926,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2020,Z5471,Z2020,Z2020⟩,⟨Z2841,(R Z6665 u123 123),Z2841,Z2841⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4210,(R Z7599 u83 83),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z5071,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2212 u41 41),Z5703,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R (R Z3179 u58 58) u61 61),(R Z6812 u83 83),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z694,Z4470,Z694,Z694⟩,⟨(R u96 Z1647 96),Z5181,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z5956,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3447,Z6996,Z3447,Z3447⟩⟩,⟨⟨Z1012,Z4749,Z1012,Z1012⟩,⟨Z1867,Z5287,Z1867,Z1867⟩,⟨Z2671,(R (R Z6306 u77 77) u89 89),Z2671,Z2671⟩,⟨Z3668,Z7147,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z300,Z4014,(R (R Z7436 u77 77) u89 89),Z300⟩,⟨Z1309,Z4960,Z1309,Z1309⟩,⟨(R u48 Z2044 48),Z5525,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2887,Z6726,Z2887,Z2887⟩⟩,⟨⟨Z512,Z4274,(R Z7697 u89 89),Z512⟩,⟨(R u32 Z1531 32),Z5101,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2259 48),Z5760,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u125 Z3251 125),(R Z6861 u123 123),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z743,Z4534,Z743,Z743⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5203,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6024 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3495,(R Z7053 u77 77),Z3495,Z3495⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4779,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1920 u97 97),Z5312,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2748,Z6386,Z2748,Z2748⟩,⟨Z3741,(R Z7186 u123 123),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3824,(R (R Z7294 u77 77) u83 83),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1147,Z4860,Z1147,Z1147⟩,⟨Z1969,Z5389,Z1969,Z1969⟩,⟨Z2795,(R Z6518 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z353,Z4094,(R Z7513 u89 89),Z353⟩,⟨Z1380,Z5028,Z1380,Z1380⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5575,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3009,Z6759,Z3009,Z3009⟩⟩,⟨⟨Z565,Z4354,(R Z7789 u123 123),Z565⟩,⟨(R u32 Z1577 32),Z5141,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u105 Z2332 105),Z5816,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4634,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5248,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2479 112),(R Z6126 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3566,Z7089,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3863,(R Z7347 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1199 u83 83),Z4903,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2004,Z5417,Z2004,Z2004⟩,⟨Z2829,Z6580,Z2829,Z2829⟩⟩,⟨⟨Z403,Z4158,(R Z7559 u123 123),Z403⟩,⟨(R u32 Z1431 32),Z5059,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z5679,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R u125 Z3134 125),(R (R Z6791 u77 77) u123 123),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z628,Z4422,Z628,Z628⟩,⟨(R u32 Z1628 32),Z5165,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),Z5859,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3412,(R (R Z6960 u83 83) u89 89),Z3412,Z3412⟩⟩,⟨⟨(R u3 Z942 3),Z4714,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1851,Z5269,Z1851,Z1851⟩,⟨Z2628,(R Z6244 u83 83),Z2628,Z2628⟩,⟨Z3635,(R Z7123 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z277,Z3885,(R (R Z7398 u77 77) u83 83),Z277⟩,⟨(R u96 Z1236 96),Z4932,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2024,Z5480,Z2024,Z2024⟩,⟨Z2864,(R Z6684 u123 123),Z2864,Z2864⟩⟩,⟨⟨Z491,Z4226,(R Z7608 u83 83),Z491⟩,⟨(R u21 Z1474 21),Z5080,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u105 Z2226 105),Z5720,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3184 u58 58),(R Z6829 u89 89),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R Z719 u77 77),Z4486,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1651 96),Z5185,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),(R Z5978 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3455,Z7005,Z3455,Z3455⟩⟩,⟨⟨Z1029,Z4757,Z1029,Z1029⟩,⟨Z1871,Z5296,Z1871,Z1871⟩,⟨(R Z2675 u114 114),(R Z6332 u77 77),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3677,Z7159,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z309,Z4030,(R (R (R Z7442 u77 77) u89 89) u123 123),Z309⟩,⟨(R Z1330 u58 58),Z4975,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u48 Z2050 48),Z5533,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2892,Z6732,Z2892,Z2892⟩⟩,⟨⟨Z522,Z4290,(R (R Z7703 u89 89) u123 123),Z522⟩,⟨(R u32 Z1535 32),Z5109,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2273 112),Z5770,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,(R Z6879 u123 123),Z3264,Z3264⟩⟩,⟨⟨Z747,Z4554,Z747,Z747⟩,⟨(R (R Z1759 u97 97) u114 114),Z5211,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2458 48),Z6040,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3509,Z7059,Z3509,Z3509⟩⟩,⟨⟨(R u21 Z1100 21),Z4793,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1930,Z5338,Z1930,Z1930⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6412 u83 83),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3758,Z7210,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3828,(R (R Z7305 u77 77) u123 123),(R u3 Z146 3)⟩,⟨(R u21 Z1159 21),Z4865,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1973,Z5395,Z1973,Z1973⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z6528 u89 89) u123 123),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z375,Z4110,(R (R Z7520 u89 89) u123 123),Z375⟩,⟨(R (R Z1409 u89 89) u123 123),Z5035,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2136,Z5584,Z2136,Z2136⟩,⟨Z3018,Z6765,Z3018,Z3018⟩⟩,⟨⟨Z591,Z4370,Z7808,Z591⟩,⟨(R u32 Z1581 32),Z5146,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z5822,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3341,(R (R Z6935 u77 77) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z883,Z4650,Z883,Z883⟩,⟨Z1821,Z5255,Z1821,Z1821⟩,⟨(R u112 Z2483 112),Z6146,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3589,(R (R Z7096 u83 83) u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3873,Z7353,(R u65 Z221 65)⟩,⟨(R u32 Z1206 32),Z4913,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,Z5430,Z2010,Z2010⟩,⟨Z2833,Z6606,Z2833,Z2833⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4174,(R (R Z7582 u83 83) u89 89),(R u105 (R u65 Z441 65) 105)⟩,⟨(R u96 Z1444 96),Z5063,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 Z2182 122),Z5687,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u125 Z3151 125),Z6797,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4438,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1638 32),Z5170,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2387 112),Z5868,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3432,(R Z6967 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z990,Z4733,Z990,Z990⟩,⟨Z1856,Z5275,Z1856,Z1856⟩,⟨Z2648,Z6272,Z2648,Z2648⟩,⟨Z3654,Z7129,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z288,Z3982,(R (R Z7409 u77 77) u123 123),Z288⟩,⟨(R u96 Z1244 96),Z4938,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2028,Z5497,Z2028,Z2028⟩,⟨Z2869,Z6715,Z2869,Z2869⟩⟩,⟨⟨Z498,Z4242,(R (R Z7621 u83 83) u123 123),Z498⟩,⟨(R Z1489 u61 61),Z5086,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2242,Z5743,Z2242,Z2242⟩,⟨(R u125 Z3193 125),(R Z6835 u89 89),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z724,Z4502,Z724,Z724⟩,⟨(R u96 Z1655 96),Z5192,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z5994,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,(R Z7025 u123 123),Z3462,Z3462⟩⟩,⟨⟨(R Z1036 u83 83),Z4764,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5303,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2680 u114 114),(R Z6350 u83 83),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3708,(R Z7168 u123 123),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z329,Z4046,(R (R Z7466 u77 77) u123 123),Z329⟩,⟨(R u122 Z1351 122),Z4992,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2065 112),Z5547,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2988 122),Z6740,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z539,Z4306,(R Z7719 u89 89),Z539⟩,⟨(R u96 Z1549 96),Z5114,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2280 112),Z5783,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6892,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z770,Z4574,Z770,Z770⟩,⟨Z1765,Z5223,Z1765,Z1765⟩,⟨(R u48 Z2465 48),Z6062,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3515,(R Z7068 u77 77),Z3515,Z3515⟩⟩,⟨⟨Z1114,Z4814,Z1114,Z1114⟩,⟨Z1948,Z5357,Z1948,Z1948⟩,⟨Z2764,(R Z6428 u83 83),Z2764,Z2764⟩,⟨Z3762,(R Z7221 u83 83),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31558 ok31558)
