import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s19356 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 5682272792713718054926) (lf 2113540) (lf 2113540)) (lf 20535754804) (lf 1990819) (lf 3342715)) (node (node (lf 1216014782356914191) (lf 111055640805396) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 8389107765) (lf 69827109511223) (lf 774711505823563816)) (node (node (lf 1269787) (lf 1125984577425555482) (lf 1269787) (lf 1269787)) (lf 8634004080183119200394) (lf 3178765) (lf 963883583041880142)) (node (node (lf 31338833174565) (lf 945864778902454310) (lf 31338833174565) (lf 31338833174565)) (lf 103367511432038939215052822) (lf 3522881) (lf 1056886))) (node (node (node (lf 2483134469) (lf 738668406764765198) (lf 2483134469) (lf 2483134469)) (lf 1499191) (lf 1958123) (lf 810737552788455440)) (node (node (lf 82209907429036952849072140) (lf 1098993765584617492) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228341791) (lf 1702428837122097210) (lf 810743601377476654)) (node (node (lf 10478020867438799962132) (lf 9224470999834437779482) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 61028197556239) (lf 3293463) (lf 1135026963804553306)) (node (node (lf 163831125213227) (lf 111058593857578) (lf 163831125213227) (lf 163831125213227)) (lf 67626341195859) (lf 3490125) (lf 7453223270889304653832))) (node (node (node (lf 110510650499205) (lf 134149948997646) (lf 110510650499205) (lf 110510650499205)) (lf 3825639465) (lf 1648386740299874350) (lf 900809545872900120)) (node (node (lf 46731190509573) (lf 909809593067290646) (lf 46731190509573) (lf 46731190509573)) (lf 17114325151) (lf 2072827) (lf 1135006073083625524)) (node (node (lf 104464276209814) (lf 108862657576996) (lf 104464276209814) (lf 104464276209814)) (lf 5436416017) (lf 3490079) (lf 7600842268271616311320)) (node (node (lf 1433647) (lf 14093828178) (lf 1433647) (lf 1433647)) (lf 1126020317460381850) (lf 3473761) (lf 6051171644292049518604))) (node (node (node (lf 42334217805837) (lf 90162772344852) (lf 42334217805837) (lf 42334217805837)) (lf 4094124059) (lf 16443662547) (lf 927831143905607708)) (node (node (lf 100615985504407) (lf 9224470997635414523926) (lf 100615985504407) (lf 100615985504407)) (lf 179226167279687) (lf 3162371) (lf 1135009371618508858)) (node (node (lf 3020201989) (lf 8781596025174830497828) (lf 3020201989) (lf 3020201989)) (lf 64327135158293) (lf 3391789) (lf 9127862280)) (node (node (lf 130854635823246) (lf 1071967769908330570) (lf 130854635823246) (lf 130854635823246)) (lf 6376054863) (lf 3506545) (lf 9002749775282748817420)))) (node (node (node (node (lf 1597573) (lf 82472901722126) (lf 1597573) (lf 1597573)) (lf 3825639445) (lf 1958119) (lf 3441021)) (node (node (lf 113810124972175) (lf 13288128532) (lf 113810124972175) (lf 113810124972175)) (lf 12685107381) (lf 1684412239320891446) (lf 900827139132686376)) (node (node (lf 1270064576834273307) (lf 1098962979258712090) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 44535388921869) (lf 3293455) (lf 981901280086278228)) (node (node (lf 10920724719606218145828) (lf 115456640434214) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14430027926) (lf 3260743) (lf 6051171642093026263048))) (node (node (node (lf 11074117765) (lf 7453223274187839537166) (lf 11074117765) (lf 11074117765)) (lf 7986405415) (lf 16040943819) (lf 900827137522073616)) (node (node (lf 96766755192972) (lf 84672461881366) (lf 96766755192972) (lf 96766755192972)) (lf 8523341879) (lf 140204578857179) (lf 963877534318641198)) (node (node (lf 12684861581) (lf 891802890870767652) (lf 12684861581) (lf 12684861581)) (lf 131405532717199) (lf 3424537) (lf 1144052854756982908)) (node (node (lf 26941055131661) (lf 115462009143366) (lf 26941055131661) (lf 26941055131661)) (lf 67626072629275) (lf 3293523) (lf 74769609572360))) (node (node (node (lf 900812294115631236) (lf 9002956941965119864846) (lf 900812294115631236) (lf 900812294115631236)) (lf 8120639513) (lf 132507191861423) (lf 1116982327987077144)) (node (node (lf 10182981046451145187332) (lf 10066673686) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1564857) (lf 2089087) (lf 981884785264377910)) (node (node (lf 270361) (lf 134151425392676) (lf 270361) (lf 270361)) (lf 185823237144659) (lf 3211559) (lf 9371765728147973521432)) (node (node (lf 61026049810471) (lf 137454926381166) (lf 61026049810471) (lf 61026049810471)) (lf 1794205) (lf 3424613) (lf 9395404812))) (node (node (node (lf 86321394720901) (lf 945846087204503572) (lf 86321394720901) (lf 86321394720901)) (lf 8254873627) (lf 68727597867093) (lf 1116982328255512604)) (node (node (lf 963870386017198226) (lf 7305649328194964455450) (lf 963870386017198226) (lf 963870386017198226)) (lf 1035945575865442498) (lf 3260675) (lf 954873083104755784)) (node (node (lf 99517413499013) (lf 9224443983734231646244) (lf 99517413499013) (lf 99517413499013)) (lf 16376307922) (lf 3195187) (lf 90168610865188)) (node (lf 3288670225) (lf 6375989279) (lf 3309943) (lf 1125976880844193804)))) (node (node (node (node (lf 1335443) (lf 9224047654872394416142) (lf 1335443) (lf 1335443)) (lf 7852171285) (lf 16175128745) (lf 3359103)) (node (node (lf 927837191354310794) (lf 16375513108) (lf 927837191354310794) (lf 927837191354310794)) (lf 12685058221) (lf 13872528070710125068344) (lf 1135014319756378152)) (node (node (lf 6862900449933387776138) (lf 115459056353306) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 13758980237) (lf 3457297) (lf 1135023667417153620)) (node (node (lf 101716168319113) (lf 14093533226) (lf 101716168319113) (lf 101716168319113)) (lf 5973401625) (lf 3457353) (lf 891787497707831304))) (node (node (node (lf 22541666230281) (lf 9224110705267177717774) (lf 22541666230281) (lf 22541666230281)) (lf 104465954168982) (lf 138554573144268) (lf 1116982327450206224)) (node (node (lf 14161207443) (lf 7305649325995941199894) (lf 14161207443) (lf 14161207443)) (lf 12819325103) (lf 9372076526007534436538) (lf 900818892459933748)) (node (node (lf 86441664369572614550798358) (lf 1125990074983694372) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 130855776895118) (lf 3244315) (lf 7600743184681767469072)) (node (node (lf 26941055082509) (lf 137452242026566) (lf 26941055082509) (lf 26941055082509)) (lf 14698569883) (lf 3539285) (lf 108860778528776))) (node (node (node (lf 13624254603) (lf 10066509844) (lf 13624254603) (lf 13624254603)) (lf 12416622761) (lf 9372022478413690945710) (lf 774708756574732316)) (node (node (lf 30238650343447) (lf 115458787917846) (lf 30238650343447) (lf 30238650343447)) (lf 1515697) (lf 115457138711701987074490430) (lf 900827140340645946)) (node (node (lf 29140078370853) (lf 7748524313849688014884) (lf 29140078370853) (lf 29140078370853)) (lf 133605361344659) (lf 3326247) (lf 7600878300367170224158)) (node (node (lf 61027123585063) (lf 8781596043866528170054) (lf 61027123585063) (lf 61027123585063)) (lf 2072781) (lf 3211631) (lf 82472767504396))) (node (node (node (lf 7527046280383705464964) (lf 1125990074983677972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 104466222637210) (lf 8389566517) (lf 878294296917508126)) (node (node (lf 13745439023113) (lf 9002749782979330211866) (lf 13745439023113) (lf 13745439023113)) (lf 13490512009) (lf 3350935) (lf 1135017068199903304)) (node (node (lf 810742502000967812) (lf 108856349114406) (lf 810742502000967812) (lf 810742502000967812)) (lf 48934106488855) (lf 3326259) (lf 1098968477689872420)) (node (lf 16174686383) (lf 12987084340326780502048) (lf 3449251) (lf 130851279847436)))) (node (node (node (node (lf 872488965) (lf 84671925010446) (lf 872488965) (lf 872488965)) (lf 103366442524836) (lf 136355549855944) (lf 878287698908119056)) (node (node (lf 44531361898505) (lf 1126008766681628692) (lf 44531361898505) (lf 44531361898505)) (lf 16980091053) (lf 69827377979451) (lf 963864889196724268)) (node (node (lf 8043618171440365453450) (lf 137449289236506) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 44535523139655) (lf 3277077) (lf 1135024764781297750)) (node (node (lf 828759099802157192) (lf 16778215466) (lf 828759099802157192) (lf 828759099802157192)) (lf 5973286937) (lf 3293515) (lf 738665108229881864))) (node (node (node (lf 9740061028098951421956) (lf 108861181181966) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1515577) (lf 1957999) (lf 774708756306296856)) (node (node (lf 46731190542357) (lf 738672810179985430) (lf 46731190542357) (lf 46731190542357)) (lf 12819292319) (lf 1711438235534573628) (lf 963877534721294388)) (node (node (lf 105014032031887) (lf 945846087204552740) (lf 105014032031887) (lf 105014032031887)) (lf 5436465225) (lf 3391773) (lf 7379409281792660979736)) (node (node (lf 103915460010125) (lf 13556957258) (lf 103915460010125) (lf 103915460010125)) (lf 138003407855819) (lf 3318163) (lf 134149546344456))) (node (node (node (lf 1155085) (lf 10334978068) (lf 1155085) (lf 1155085)) (lf 16711622825) (lf 1657395039200477232) (lf 878304192388087836)) (node (node (lf 1252030385236410391) (lf 137449020801046) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1728707) (lf 1056895) (lf 963872585778118714)) (node (node (lf 3557105701) (lf 8781559996377811468324) (lf 3557105701) (lf 3557105701)) (lf 8929206034056095482002) (lf 3244331) (lf 8043618185729653817398)) (node (node (lf 131404458745999) (lf 9224444002425929318470) (lf 131404458745999) (lf 131404458745999)) (lf 6376087639) (lf 3342703) (lf 9224065668171392303116))) (node (node (node (lf 43432789811215) (lf 115454224154644) (lf 43432789811215) (lf 43432789811215)) (lf 4094124085) (lf 1135043461982863572) (lf 927848736225869854)) (node (node (lf 84628054252200188107194376) (lf 891797393312628762) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 181425459003467) (lf 3514795) (lf 981896879892283468)) (node (node (lf 161631833489447) (lf 15972810790) (lf 161631833489447) (lf 161631833489447)) (lf 47834326425623) (lf 3375425) (lf 1056810)) (node (lf 16174686377) (lf 1990891) (lf 3219847) (lf 738668406630416398))))) (node (node (node (node (node (lf 1138821) (lf 6051207674188580175886) (lf 1138821) (lf 1138821)) (lf 20535787572) (lf 1089999768120737954) (lf 3375485)) (node (node (lf 1216014783430656015) (lf 130849266024468) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 4094009373) (lf 69826975031351) (lf 878297596123529256)) (node (node (lf 32437673631771) (lf 10335109146) (lf 32437673631771) (lf 32437673631771)) (lf 8634058123378647646346) (lf 3244301) (lf 1135020366734786638)) (node (node (lf 22542605918217) (lf 108859570569254) (lf 22542605918217) (lf 22542605918217)) (lf 118211661586583) (lf 3547567) (lf 16778215457))) (node (node (node (lf 2483200005) (lf 738668407033200654) (lf 2483200005) (lf 2483200005)) (lf 3825655847) (lf 2056427) (lf 878301992559493136)) (node (node (lf 82209907429036952849072136) (lf 115456640434196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8523341883) (lf 1702429936633724986) (lf 927848737299611694)) (node (node (lf 10478020867438799962124) (lf 1125984577426210842) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 61028197523471) (lf 3326231) (lf 1144034163059310682)) (node (node (lf 163831125229611) (lf 1126015363751493674) (lf 163831125229611) (lf 163831125229611)) (lf 67626072694859) (lf 3195219) (lf 8781388844198808289288))) (node (node (node (lf 92919001391241) (lf 9530425358) (lf 92919001391241) (lf 92919001391241)) (lf 3825639449) (lf 140203907735783) (lf 900827138058944536)) (node (node (lf 46732801187861) (lf 945838390623125526) (lf 46732801187861) (lf 46732801187861)) (lf 1056817) (lf 2072821) (lf 900827140072210486)) (node (node (lf 104464276209806) (lf 111061680865316) (lf 104464276209806) (lf 104464276209806)) (lf 7583965201) (lf 3522847) (lf 7379517368183718068248)) (node (node (lf 26941189349415) (lf 137453047332946) (lf 26941189349415) (lf 26941189349415)) (lf 1794261) (lf 3514795) (lf 639588115719241740))) (node (node (node (lf 9887652997286160605188) (lf 11006148628) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4228341803) (lf 16846315731) (lf 954852741669879836)) (node (node (lf 118208171548823) (lf 738675003834531866) (lf 118208171548823) (lf 118208171548823)) (lf 179226167328839) (lf 3195139) (lf 1135014320964337722)) (node (node (lf 3557072901) (lf 945846089620799524) (lf 3557072901) (lf 3557072901)) (lf 1531287650886656082) (lf 3506477) (lf 9395511308)) (node (node (lf 3288719405) (lf 9003083080138081812562) (lf 3288719405) (lf 3288719405)) (lf 8523604055) (lf 3211639) (lf 9395552268)))) (node (node (node (node (lf 1204363) (lf 7305586271203111387150) (lf 1204363) (lf 1204363)) (lf 4094074901) (lf 1892551) (lf 3473789)) (node (node (lf 783713206245908618) (lf 13556596756) (lf 783713206245908618) (lf 783713206245908618)) (lf 12685107373) (lf 1684415537855774774) (lf 954855490918711336)) (node (node (lf 1270064576834289691) (lf 1125984577425588250) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1495239061920104460) (lf 3326223) (lf 1080980469741125716)) (node (node (lf 10920724719606218129416) (lf 1126015363751493670) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 118211594469526) (lf 3293511) (lf 78074452492296))) (node (node (node (lf 90169349832837) (lf 8781388847497343172622) (lf 90169349832837) (lf 90169349832837)) (lf 7986405399) (lf 16846250187) (lf 954870333050617872)) (node (node (lf 96766755192968) (lf 9224065673668950442006) (lf 96766755192968) (lf 96766755192968)) (lf 4228243487) (lf 9372081034555501134042) (lf 1080971124630487086)) (node (node (lf 103364630364300) (lf 909817289648685092) (lf 103364630364300) (lf 103364630364300)) (lf 131405532684431) (lf 3473689) (lf 1144052856904466556)) (node (node (lf 33538124898341) (lf 130855172161606) (lf 33538124898341) (lf 33538124898341)) (lf 12765696389844702937114) (lf 3342675) (lf 9127116808))) (node (node (node (lf 900812294652502148) (lf 9224443971639603740686) (lf 900812294652502148) (lf 900812294652502148)) (lf 12416639157) (lf 9372026984762366017742) (lf 1134996726496591896)) (node (node (lf 10182981059645284720644) (lf 909809593067323414) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1564849) (lf 69827243729007) (lf 981891933365026870)) (node (node (lf 270353) (lf 11006820388) (lf 270353) (lf 270353)) (lf 185823505580115) (lf 3227943) (lf 6715326497336932417564)) (node (node (lf 34637770743823) (lf 16375529588) (lf 34637770743823) (lf 34637770743823)) (lf 1745101) (lf 3457381) (lf 76973732954124))) (node (node (node (lf 95118293082253) (lf 1071946878649925652) (lf 95118293082253) (lf 95118293082253)) (lf 67623924883483) (lf 68727597867061) (lf 1134996726765027356)) (node (node (lf 963870386419859607) (lf 7453223280784909303834) (lf 963870386419859607) (lf 963870386419859607)) (lf 1646665) (lf 3293443) (lf 954873085252239432)) (node (node (lf 810742502202319010) (lf 9224471005331995918372) (lf 810742502202319010) (lf 810742502202319010)) (lf 1761367) (lf 3227955) (lf 11006148641)) (node (lf 7583703057) (lf 8523603999) (lf 3342711) (lf 108861046964236)))) (node (node (node (node (lf 1597587) (lf 6051225688587089690638) (lf 1597587) (lf 1597587)) (lf 93091568025198314593222676) (lf 16712081609) (lf 3383707)) (node (node (lf 1187857) (lf 966676) (lf 1187857) (lf 1187857)) (lf 12685058205) (lf 16712106168) (lf 810742501865848876)) (node (node (lf 8043492070650799079562) (lf 130852219371546) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 13758980237) (lf 3490065) (lf 1144030866671910996)) (node (node (lf 12416524453) (lf 15972810794) (lf 12416524453) (lf 12416524453)) (lf 5973385289) (lf 3195211) (lf 74774709698568))) (node (node (node (lf 40133852274697) (lf 9529769998) (lf 40133852274697) (lf 40133852274697)) (lf 12752191671) (lf 138554573144236) (lf 1134996725959720976)) (node (node (lf 14161240211) (lf 7453223278585886048278) (lf 14161240211) (lf 14161240211)) (lf 12819325087) (lf 2072701) (lf 918833290969448500)) (node (node (lf 86441664369572614550798350) (lf 11006197796) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 130855776862350) (lf 3277083) (lf 5829873772398985314328)) (node (node (lf 11068316686594672459788) (lf 115462277578826) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 16846119115) (lf 3490135) (lf 111059801817096))) (node (node (node (lf 10403045515) (lf 1125982378402168852) (lf 10403045515) (lf 10403045515)) (lf 12416622745) (lf 1974385) (lf 878297595318222876)) (node (node (lf 47830836387863) (lf 130851950936086) (lf 47830836387863) (lf 47830836387863)) (lf 104466222612656) (lf 17114808558) (lf 918841538850160698)) (node (node (lf 24741763391493) (lf 8781541981979301953572) (lf 24741763391493) (lf 24741763391493)) (lf 8043744303020015894674) (lf 3457321) (lf 9297978755151535980574)) (node (node (lf 61026049777679) (lf 9002956972751445442630) (lf 61026049777679) (lf 61026049777679)) (lf 1679517) (lf 3244399) (lf 7453160222693544607756))) (node (node (node (lf 7527046286980775231620) (lf 2818883604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 137451705696443) (lf 68727329169461) (lf 774708756708950046)) (node (node (lf 48929945346057) (lf 738675009203240986) (lf 48929945346057) (lf 48929945346057)) (lf 1663051) (lf 3416479) (lf 1135017070347386952)) (node (node (lf 30239724216359) (lf 13288128550) (lf 30239724216359) (lf 30239724216359)) (lf 52232641470535) (lf 3391797) (lf 311329)) (node (lf 11879686313) (lf 1925351) (lf 3473785) (lf 134149814779916)))) (node (node (node (node (lf 1409359877) (lf 8781343811501069385742) (lf 1409359877) (lf 1409359877)) (lf 134153036562613) (lf 136355549855912) (lf 878288798419763216)) (node (node (lf 26939175837705) (lf 945866977925742612) (lf 26939175837705) (lf 26939175837705)) (lf 1564735) (lf 68727731871803) (lf 981879287706239020)) (node (node (lf 8043618172539877081226) (lf 9002920919765170602010) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 52232104534087) (lf 3293461) (lf 1135024766928781398)) (node (node (lf 32438747504683) (lf 1071965570347876394) (lf 32438747504683) (lf 32438747504683)) (lf 8120901657) (lf 3342667) (lf 738665108498317320))) (node (node (node (lf 9740205143287027277828) (lf 111060204470286) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 3825655861) (lf 69826438094895) (lf 810737553325326360)) (node (node (lf 29138736029701) (lf 9224110709665224228886) (lf 29138736029701) (lf 29138736029701)) (lf 17114325175) (lf 1711438235534524476) (lf 981883685752750132)) (node (node (lf 105014031999119) (lf 1071946878649974820) (lf 105014031999119) (lf 105014031999119)) (lf 5436465169) (lf 3473693) (lf 7600770210677578252312)) (node (node (lf 12684992677) (lf 137452510462026) (lf 12684992677) (lf 12684992677)) (lf 120410684874907) (lf 3375457) (lf 9127772168))) (node (node (node (lf 24740957921293) (lf 891797393312530452) (lf 24740957921293) (lf 24740957921293)) (lf 16711622809) (lf 1974511) (lf 900809546141335580)) (node (node (lf 1252047979033067543) (lf 891795197510860822) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1630279) (lf 1056893) (lf 963877535123947578)) (node (node (lf 2751766533) (lf 9002920925262728740900) (lf 2751766533) (lf 2751766533)) (lf 1744981) (lf 3260715) (lf 9371783759039157452854)) (node (node (lf 104465417232526) (lf 1098987168649347142) (lf 104465417232526) (lf 104465417232526)) (lf 6376087631) (lf 3408241) (lf 738667307253137420))) (node (node (node (lf 43433863553039) (lf 134148203528212) (lf 43433863553039) (lf 43433863553039)) (lf 4094124061) (lf 1135043461982863540) (lf 963877533244899358)) (node (node (lf 101715094462601) (lf 909811792090546202) (lf 101715094462601) (lf 101715094462601)) (lf 181425459019851) (lf 3547567) (lf 1117004868713644108)) (node (node (lf 161631833538599) (lf 16375513126) (lf 161631833538599) (lf 161631833538599)) (lf 65426781003799) (lf 3408193) (lf 137447141097505)) (node (lf 16174686353) (lf 1925315) (lf 3244411) (lf 78068144308238))))) (node (node (node (node (node (lf 1204357) (lf 675618011981463566) (lf 1204357) (lf 1204357)) (lf 20535787574) (lf 958501) (lf 3391869)) (node (node (lf 1216014783430770703) (lf 7919190036) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 8389107757) (lf 1684415537923154006) (lf 810740302842593320)) (node (node (lf 50029859676187) (lf 909811792090578970) (lf 50029859676187) (lf 50029859676187)) (lf 8634058124478159274122) (lf 3211535) (lf 963886881576763476)) (node (node (lf 26940786663433) (lf 945866977925742630) (lf 26940786663433) (lf 26940786663433)) (lf 14430126278) (lf 3211591) (lf 76974940848136))) (node (node (node (lf 9463472261) (lf 90169483231246) (lf 9463472261) (lf 9463472261)) (lf 4228309031) (lf 1925323) (lf 837759150552727568)) (node (node (lf 82209907429036952849055752) (lf 1126034055449444372) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228309039) (lf 140204713140467) (lf 954858789453594670)) (node (node (lf 10478020867438799912972) (lf 90162772361252) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 131405532717255) (lf 3375385) (lf 1144034165206794330)) (node (node (lf 1417261) (lf 130849803452458) (lf 1417261) (lf 1417261)) (lf 50033349713947) (lf 3227987) (lf 738665113598590984))) (node (node (node (lf 110512261243017) (lf 137448483930126) (lf 110512261243017) (lf 110512261243017)) (lf 8120639541) (lf 140203907735759) (lf 963877532842246168)) (node (node (lf 46732801122309) (lf 82471291240470) (lf 46732801122309) (lf 46732801122309)) (lf 96718788214909369626001440) (lf 16980549821) (lf 954870335600754742)) (node (node (lf 270367) (lf 115459727441956) (lf 270367) (lf 270367)) (lf 1728595) (lf 3309861) (lf 7600878297068635340824)) (node (node (lf 34637770743847) (lf 134156391448686) (lf 34637770743847) (lf 34637770743847)) (lf 1794253) (lf 3539297) (lf 78074720927756))) (node (node (node (lf 9887797112474236461060) (lf 891802890870751252) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3959775259) (lf 137455330025682) (lf 963877533110681628)) (node (node (lf 819742003801809042) (lf 738675004102967322) (lf 819742003801809042) (lf 819742003801809042)) (lf 1035941177416278210) (lf 3219847) (lf 1144016570873266234)) (node (node (lf 10773132750418941878276) (lf 9224317882944665042980) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 1531287650886656020) (lf 3359023) (lf 9396297740)) (node (node (lf 3288719401) (lf 1098993765719113810) (lf 3288719401) (lf 3288719401)) (lf 6376054815) (lf 3252619) (lf 1098955282677284876)))) (node (node (node (node (lf 1335435) (lf 7453160223793056235534) (lf 1335435) (lf 1335435)) (lf 3557072917) (lf 16040911047) (lf 3506557)) (node (node (lf 927828394321764490) (lf 14093533204) (lf 927828394321764490) (lf 927828394321764490)) (lf 12685107357) (lf 2039929) (lf 981877088682983464)) (node (node (lf 102815008792731) (lf 108861986488346) (lf 102815008792731) (lf 102815008792731)) (lf 182524299550732) (lf 3375377) (lf 1117009266760155220)) (node (node (lf 97318121808009) (lf 13288128554) (lf 97318121808009) (lf 97318121808009)) (lf 5973401685) (lf 3342663) (lf 74769340989448))) (node (node (node (lf 1122313) (lf 9002749776382260445198) (lf 1122313) (lf 1122313)) (lf 65424633159703) (lf 16980517069) (lf 963877532305375248)) (node (node (lf 96766755176584) (lf 738672805079711766) (lf 96766755176584) (lf 96766755176584)) (lf 8523341871) (lf 9372081034555501134010) (lf 1135014320159031342)) (node (node (lf 1302559) (lf 945846087204519972) (lf 1302559) (lf 1302559)) (lf 130855776895174) (lf 3490073) (lf 5829855753602429288464)) (node (node (lf 24741897609229) (lf 134153707094086) (lf 24741897609229) (lf 24741897609229)) (lf 14698569931) (lf 3391829) (lf 891787497707978760))) (node (node (node (lf 9597722763) (lf 738672804676943892) (lf 9597722763) (lf 9597722763)) (lf 12416639145) (lf 9372026984762366017710) (lf 1135014318682636312)) (node (node (lf 10182981059645553156100) (lf 108861718052886) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1548473) (lf 115457138711704186634616894) (lf 1135007172595253302)) (node (node (lf 1351843) (lf 137449960325156) (lf 1351843) (lf 1351843)) (lf 185823505596499) (lf 3260711) (lf 6715398556030482104350)) (node (node (lf 61027123585067) (lf 137455329034356) (lf 61027123585067) (lf 61027123585067)) (lf 2072789) (lf 3506533) (lf 675616912469835788))) (node (node (node (lf 6346382602072256233604) (lf 1098968476816801812) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 138001394393243) (lf 8121131061) (lf 1135014318951071772)) (node (node (lf 963870386419851410) (lf 7748371185964799000602) (lf 963870386419851410) (lf 963870386419851410)) (lf 48933166964745) (lf 3318163) (lf 963880284506996808)) (node (node (lf 774711505958748292) (lf 1125990074984349732) (lf 774711505958748292) (lf 774711505958748292)) (lf 48934106587207) (lf 3277107) (lf 11006910500)) (node (lf 11879702701) (lf 729169) (lf 3408249) (lf 111060070252556)))) (node (node (node (node (lf 873787397950750852) (lf 693632410490978318) (lf 873787397950750852) (lf 873787397950750852)) (lf 134702591025317) (lf 16712081577) (lf 3539327)) (node (node (lf 9346855575561) (lf 16778215444) (lf 9346855575561) (lf 9346855575561)) (lf 16980091061) (lf 2056315) (lf 837764099630121004)) (node (node (lf 8043618172539944263826) (lf 134150754304026) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1679501) (lf 3522833) (lf 981902379597906006)) (node (node (lf 11342749833) (lf 16375513130) (lf 11342749833) (lf 11342749833)) (lf 8120901717) (lf 3244363) (lf 82472499068936))) (node (node (node (lf 40134926016521) (lf 9529802766) (lf 40134926016521) (lf 40134926016521)) (lf 12349530262) (lf 131957100478636) (lf 1135014318145765392)) (node (node (lf 115459056910483) (lf 7748371183765775745046) (lf 115459056910483) (lf 115459056910483)) (lf 17114325179) (lf 1711438235534573684) (lf 954862087988478004)) (node (node (lf 86441664369572614550765582) (lf 891802890870800420) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1071970524325265550) (lf 3293467) (lf 6715317487938654404632)) (node (node (lf 97318390243469) (lf 130855440597066) (lf 97318390243469) (lf 97318390243469)) (lf 14698504347) (lf 3359067) (lf 115457848393736))) (node (node (node (lf 13624270987) (lf 738675003700232212) (lf 13624270987) (lf 13624270987)) (lf 16711622837) (lf 1657395039200722992) (lf 810737553593761820)) (node (node (lf 47832447000599) (lf 134150485868566) (lf 47832447000599) (lf 47832447000599)) (lf 1630403) (lf 17114808510) (lf 927848738104918074)) (node (node (lf 3020234789) (lf 9002902910864219226148) (lf 3020234789) (lf 3020234789)) (lf 8929188018558074372242) (lf 3522857) (lf 9371927866530652176424)) (node (node (lf 91277957943850287122137102) (lf 9003083073541012045894) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 2072733) (lf 3285391) (lf 8781325796003048243212))) (node (node (node (lf 1171471) (lf 311316) (lf 1171471) (lf 1171471)) (lf 137451571470490) (lf 7852433461) (lf 837759151492251678)) (node (node (lf 84628054252200188107210772) (lf 9224110711864247484442) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 50033081294923) (lf 3449251) (lf 954875282128011340)) (node (node (lf 1324087980348211239) (lf 13556596774) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 65427317907539) (lf 3359031) (lf 1056806)) (node (lf 16174686381) (lf 1990887) (lf 3506553) (lf 9396207628)))) (node (node (node (node (lf 2483101701) (lf 9002704740385986658318) (lf 2483101701) (lf 2483101701)) (lf 134152768102564) (lf 131956832010408) (lf 878294295977984016)) (node (node (lf 82208726765350394861289480) (lf 1071967769371164692) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4228341815) (lf 69827243499579) (lf 1116987276527599660)) (node (node (lf 1286173) (lf 9002956948562189631514) (lf 1286173) (lf 1286173)) (lf 61028197556295) (lf 3211543) (lf 1144031966183538774)) (node (node (lf 1342104577880981547) (lf 1098987168514752554) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1794139) (lf 3391821) (lf 90169080578056))) (node (node (node (lf 9740205152083120300036) (lf 115458251046926) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 3825655849) (lf 1648386740367253550) (lf 837759151089598488)) (node (node (lf 46730922074117) (lf 10066640918) (lf 46730922074117) (lf 46730922074117)) (lf 12819226783) (lf 16980599029) (lf 1080962877555081268)) (node (node (lf 855771350710796430) (lf 90167872667684) (lf 855771350710796430) (lf 855771350710796430)) (lf 5436448841) (lf 3490077) (lf 9297870665461944008728)) (node (node (lf 11611185293) (lf 130855977467986) (lf 11611185293) (lf 11611185293)) (lf 138003407855771) (lf 3408225) (lf 137448081276936))) (node (node (node (lf 42333143965709) (lf 1098962979258581012) (lf 42333143965709) (lf 42333143965709)) (lf 1531963) (lf 16175194289) (lf 900827138327379996)) (node (node (lf 1252047979033116695) (lf 909809596020375574) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 47834058006599) (lf 1056889) (lf 981886984287633466)) (node (node (lf 29140078338053) (lf 909817292601770020) (lf 29140078338053) (lf 29140078338053)) (lf 64327403610195) (lf 3309867) (lf 9372026973210245202010)) (node (node (lf 130854635831471) (lf 9224471024023693590598) (lf 130854635831471) (lf 130854635831471)) (lf 8523604059) (lf 3457393) (lf 90169349013516))) (node (node (node (lf 43433863667727) (lf 7919157268) (lf 43433863667727) (lf 43433863667727)) (lf 8389107771) (lf 1117027414004367540) (lf 981874339568369694)) (node (node (lf 12349284502) (lf 945840589646381082) (lf 12349284502) (lf 12349284502)) (lf 120410416455883) (lf 3178761) (lf 1135019267223158860)) (node (node (lf 1384489) (lf 966694) (lf 1384489) (lf 1384489)) (lf 52232641372183) (lf 3473729) (lf 15972810785)) (node (lf 3959873589) (lf 1925283) (lf 3277179) (lf 9529622542))))) (node (node (node (node (node (lf 1335429) (lf 675618012249899022) (lf 1335429) (lf 1335429)) (lf 1482805) (lf 23891705892) (lf 3416479)) (node (node (lf 113809185431691) (lf 137447141097492) (lf 113809185431691) (lf 113809185431691)) (lf 8389107741) (lf 1684415537923153974) (lf 837761900606865448)) (node (node (lf 50031738724379) (lf 945840589646413850) (lf 50031738724379) (lf 50031738724379)) (lf 1679437) (lf 3244303) (lf 981901277938794580)) (node (node (lf 31338833174537) (lf 1126010965704917030) (lf 31338833174537) (lf 31338833174537)) (lf 14430126230) (lf 3227975) (lf 630578722541502472))) (node (node (node (lf 11074084997) (lf 7305649321597894688782) (lf 11074084997) (lf 11074084997)) (lf 3691307031) (lf 16846282987) (lf 900809545336029200)) (node (node (lf 79724190736521) (lf 6051225692985136201750) (lf 79724190736521) (lf 79724190736521)) (lf 4228309023) (lf 140204713140411) (lf 954870335063883822)) (node (node (lf 10537361549) (lf 11006165028) (lf 10537361549) (lf 10537361549)) (lf 113813078204559) (lf 3408153) (lf 1135043456478969976)) (node (node (lf 26941055131685) (lf 111063962566726) (lf 26941055131685) (lf 26941055131685)) (lf 67626072694811) (lf 3277139) (lf 9224110701968642834440))) (node (node (node (lf 756688309946753156) (lf 891790799464349710) (lf 756688309946753156) (lf 756688309946753156)) (lf 3825541145) (lf 140203907735727) (lf 981874339165716504)) (node (node (lf 10182836931263069331460) (lf 1125982378402299926) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1564861) (lf 2072765) (lf 963877534855512118)) (node (node (lf 270365) (lf 130852890460196) (lf 270365) (lf 270365)) (lf 50033618231379) (lf 3162407) (lf 9297978751853001097240)) (node (node (lf 25841409253391) (lf 15972876398) (lf 25841409253391) (lf 25841409253391)) (lf 2072795) (lf 3391845) (lf 738667307118788620))) (node (node (node (lf 95117487743115) (lf 909817289648668692) (lf 95117487743115) (lf 95117487743115)) (lf 8254873643) (lf 2007157) (lf 981874339434151964)) (node (node (lf 963857191877664914) (lf 90170288537626) (lf 963857191877664914) (lf 963857191877664914)) (lf 1035945575462789314) (lf 3227907) (lf 918844286085726280)) (node (node (lf 99517413531813) (lf 1071946879187402788) (lf 99517413531813) (lf 99517413531813)) (lf 16443416787) (lf 3522863) (lf 1056788)) (node (node (lf 3288719377) (lf 1099009158881902702) (lf 3288719377) (lf 3288719377)) (lf 8523604047) (lf 3277175) (lf 9395585036)))) (node (node (node (node (lf 1597579) (lf 8781325797102559870990) (lf 1597579) (lf 1597579)) (lf 7852171301) (lf 16712081639) (lf 3539325)) (node (node (lf 927837190414786698) (lf 15972810772) (lf 927837190414786698) (lf 927837190414786698)) (lf 16980091067) (lf 113643749955258445950812216) (lf 1134999476013858856)) (node (node (lf 120409073901723) (lf 111061009776666) (lf 120409073901723) (lf 120409073901723)) (lf 1679563) (lf 3408145) (lf 1135023665269669972)) (node (node (lf 11879653541) (lf 13556596778) (lf 11879653541) (lf 11879653541)) (lf 5973401673) (lf 3375433) (lf 9126969352))) (node (node (node (lf 40133315338245) (lf 738668412133474318) (lf 40133315338245) (lf 40133315338245)) (lf 93696104730989123407757334) (lf 16174915757) (lf 981874338628845584)) (node (node (lf 10403111059) (lf 90170020102166) (lf 10403111059) (lf 10403111059)) (lf 12819325111) (lf 9298289549712696230074) (lf 837768497676632116)) (node (node (lf 17044242358287) (lf 1098968476816818212) (lf 17044242358287) (lf 17044242358287)) (lf 113813011087502) (lf 3522841) (lf 6420151563962208682000)) (node (node (lf 33538124898317) (lf 13288521798) (lf 33538124898317) (lf 33538124898317)) (lf 16846119123) (lf 3424597) (lf 9127149576))) (node (node (node (lf 10403029131) (lf 82466190835732) (lf 10403029131) (lf 10403029131)) (lf 12416639129) (lf 8855513644349823500462) (lf 756694358065217564)) (node (node (lf 1237015) (lf 111060741341206) (lf 1237015) (lf 1237015)) (lf 1548465) (lf 115457138711704186097745982) (lf 1135014320695902262)) (node (node (lf 1351717) (lf 7453376408669798318116) (lf 1351717) (lf 1351717)) (lf 133605361377491) (lf 3309863) (lf 7379517371482252951582)) (node (node (lf 61026049810447) (lf 16778215542) (lf 61026049810447) (lf 61026049810447)) (lf 1745053) (lf 3539301) (lf 675616912738271244))) (node (node (node (lf 7526974222789667537028) (lf 90167872618516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 138001528610971) (lf 66528305913909) (lf 1144003926019784732)) (node (node (lf 1253401) (lf 8781388854094412939290) (lf 1253401) (lf 1253401)) (lf 1477229061658451976) (lf 3326211) (lf 1117002669690388552)) (node (node (lf 810740302977712260) (lf 344102) (lf 810740302977712260) (lf 810740302977712260)) (lf 65426915254355) (lf 3309875) (lf 1098968476816801825)) (node (lf 11879702673) (lf 1056857) (lf 3424633) (lf 115458116829196)))) (node (node (node (node (lf 1089541) (lf 693632410759413774) (lf 1089541) (lf 1089541)) (lf 134702859460773) (lf 16174882985) (lf 878285499884830736)) (node (node (lf 26939175854089) (lf 1098987168514752532) (lf 26939175854089) (lf 26939175854089)) (lf 12684992669) (lf 69827377979483) (lf 954857689941966892)) (node (node (lf 8043618172539944263818) (lf 10335731738) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1695823) (lf 3178773) (lf 1080981571400237142)) (node (node (lf 12416524425) (lf 966698) (lf 12416524425) (lf 12416524425)) (lf 8120901705) (lf 3260747) (lf 84671522357256))) (node (node (node (lf 40134926082057) (lf 78073244762126) (lf 40134926082057) (lf 40134926082057)) (lf 12752183446) (lf 138554170245292) (lf 734172511369134104)) (node (node (lf 29139004497941) (lf 8781388851895389683734) (lf 29139004497941) (lf 29139004497941)) (lf 12819292335) (lf 14020102025499227619388) (lf 954870335466537012)) (node (node (lf 87421577519247) (lf 909817289648717860) (lf 87421577519247) (lf 87421577519247)) (lf 5436465229) (lf 3375389) (lf 6420178589958019465240)) (node (node (lf 11879686309) (lf 134153975529546) (lf 11879686309) (lf 11879686309)) (lf 16846119067) (lf 3391835) (lf 130851011411976))) (node (node (node (lf 13624369291) (lf 84664945688596) (lf 13624369291) (lf 13624369291)) (lf 12416524441) (lf 13577380161132323012656) (lf 837759151358033948)) (node (node (lf 47832447049751) (lf 10067296278) (lf 47832447049751) (lf 47832447049751)) (lf 1663171) (lf 17114710206) (lf 954865386523361338)) (node (node (lf 29139809902597) (lf 7748542328248197529636) (lf 29139809902597) (lf 29139809902597)) (lf 8929206032956583854226) (lf 3195179) (lf 7822230230848925761582)) (node (node (lf 131403519221903) (lf 1071965570885075014) (lf 131403519221903) (lf 131403519221903)) (lf 1135026967093543068) (lf 3309935) (lf 84671790792716))) (node (node (node (lf 25840603766799) (lf 108856349081620) (lf 25840603766799) (lf 25840603766799)) (lf 137451705688218) (lf 136905641074869) (lf 878304192522305566)) (node (node (lf 84628054252200188107210760) (lf 10335076378) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 181424653697099) (lf 3482023) (lf 963882483530252364)) (node (node (lf 161631296618535) (lf 14093533222) (lf 161631296618535) (lf 161631296618535)) (lf 65426781003847) (lf 3350935) (lf 344097)) (node (lf 11879653521) (lf 1892547) (lf 3187075) (lf 137448349712396)))) (node (node (node (node (lf 1409392645) (lf 9224065669270903930894) (lf 1409392645) (lf 1409392645)) (lf 134153036538020) (lf 136354878521512) (lf 878297594512916496)) (node (node (lf 82209907356971112272592904) (lf 1098989367538040852) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4228341807) (lf 1702429936701104186) (lf 1135001675037114412)) (node (node (lf 15944730714125) (lf 9224317877447106904090) (lf 15944730714125) (lf 15944730714125)) (lf 43435743043599) (lf 3277079) (lf 1117012565295038554)) (node (node (lf 163830319906859) (lf 945866977925742634) (lf 163830319906859) (lf 163830319906859)) (lf 52232909905995) (lf 3457357) (lf 7305649318299359805448))) (node (node (node (lf 9740205152083657170948) (lf 130851414065166) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 3825655833) (lf 1648379043718479918) (lf 878304192119652376)) (node (node (lf 46732801155093) (lf 891795194289373206) (lf 46732801155093) (lf 46732801155093)) (lf 17114325167) (lf 16980599029) (lf 1116991674574110772)) (node (node (lf 87421510402190) (lf 1125990074983727140) (lf 87421510402190) (lf 87421510402190)) (lf 5436448785) (lf 3359007) (lf 9371657641756916432920)) (node (node (lf 846773498580074636) (lf 134154512400466) (lf 846773498580074636) (lf 846773498580074636)) (lf 138003407790235) (lf 3440993) (lf 5534662810227242549260))) (node (node (node (lf 42334217674757) (lf 90162503909396) (lf 42334217674757) (lf 42334217674757)) (lf 4094124075) (lf 16846332147) (lf 918823944650850332)) (node (node (lf 118207768879251) (lf 9224281846451064619030) (lf 118207768879251) (lf 118207768879251)) (lf 179225630408775) (lf 1056881) (lf 1116994973108994106)) (node (node (lf 3557138469) (lf 9224281854147646013476) (lf 3557138469) (lf 3557138469)) (lf 48933972369429) (lf 3326251) (lf 9127075848)) (node (node (lf 130853696299150) (lf 8781596046065551425610) (lf 130853696299150) (lf 130853696299150)) (lf 6376087583) (lf 3482023) (lf 7305649320498383061004))) (node (node (node (lf 1215997190170869775) (lf 344084) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 4094074909) (lf 1135041812513849524) (lf 1134996726899245086)) (node (node (lf 12349284488) (lf 1098962979258679322) (lf 12349284488) (lf 12349284488)) (lf 8043708269824413548682) (lf 3211529) (lf 1135019269370642508)) (node (node (lf 26940786663461) (lf 16778215462) (lf 26940786663461) (lf 26940786663461)) (lf 65426780905495) (lf 3506497) (lf 966689)) (node (lf 168229171806260) (lf 1990851) (lf 3309947) (lf 891790796242714638))))))
set_option maxRecDepth 524288 in
private def p19356 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115222cc4df08b103e60a480f881eb052407a40f7829203da25bc4db096d12ee26d84ba896b136c25a44b989b612e22b3c5830acd15de2e185b28a83170c2a044ef8aee13ba2b8c5770ae1148e2bb85228a6b16e429a45218b72148228dc5b90a3517162ef85c48b3f177c2cf45bf8be216fa2d7c5f10b5d170630385c08b6f181c2db459d8c0e16722dac6130b6914ce2ea85328a33175428c45038bca140a27fc5f909fd101e2e784068b8f173420345c58b96101a2e0c5c7080d16fe2e4840687e317141f845bd8b820fc22bfc5bf07e115f62de83f0858b15fc16244e18afa0b12000c4e1000113be277800089c7138c0004131828a04c2099c1450265028e0a580a2826b051409a4aa585022a92050c14b01410c0616b830086ab0b641aa435385b20d4a173c2d505cd0b9616a82e486af0b641ab435985b20d62182c2d706090bfe16b82fe86070b5c181416d829a05b24fcc0b113f105ae0a6816a82e305340b84a19840a15b40d04581858a0fc450c85808af315e41624aeb858a160c2c04ae9840a298e0d1856d94c615b2573c13701192b96206832b05d12b8e02680a700e12a060578137150129060298a4094670bec52e834c83c30ddc1d18a3283bf077c16581e0950b118420145658c2615922eec34307e217042ef85dd1509296e23184028b33128c52d859889d313a40004ae1812a020a56fc9fb0ad12b761d3834a8a1715dc28545098b72142256dc37f05c52b661d3834c89cf139c0004ad785c612242c485e78baa179a2fec5d50bf9174e17189fb0aad161e2e9858695ab0e8c569ca0b05f52b461d28a34959f0ea417d4acd84d229fa565c4cb0ba717942e98440959305ec563c4eb0a9d2b160d681a0958700040d1855909cd2b061bc8aba949b128c526834c957f02bc09b80ec957b0dfc55d455f8abe128c2bb860095770b8c2c2c0010b0a17e427141178bf2045a55cc4cb0881290609b80908ba317e42e84a09948205ea502ca050341141e04280011412141a55bc9f10339115e26f8456956b0a1c25c4ab38582135a558c42108a12abe209841500912ab619e830c8af7051419b807d0a230fc4288813489e70a0426d81e309e615ec5524aab828e09ec08381209553052c02e8124954f051c141805b02492a9626d8473097517860598a9a8a2717842e18512814307ac1a180a095072a0c55084ba95470a1c25d81211543183429ec5c30a7915ee302857a93ef0b5420584028a870b54058846113ed13ee27d8542949f293c22c44f584d606821b2c60909ea16bc1b24a9f848a051c1cd80b701e914ae29585538bbe154a54ec0af1537013c00a45298be214a254cc421089515d630985748b5b16b40914a978bea14b62e1852c952b015400a4a83850e04922ddc46b1505144629f85ba89ef13dc288453f8c2614fa549c40908992a462458a8f8ad2178e2fc85e2951b0d2450e82008bb7153450782008ac3019c00a416f829a05ba28ac4fb0a2914e62ed85608a4f14e43038526951713dc2ee45918bbe1642544c0290029155627d8554950f015c00a4a8583d60d0c22c4a83850212ea302c6070c0914be27d852e9503014c08d4a3f869a169e00085a70baa13a22fbc1370225151e01e854709fb17dc27e45518aa228fc1704a7f844e139239bc38305d116860598053002915ce1d1834a89e70a9411d82c485d30b54174421387e216841b2407b89e615cc109407980f601e439b4a7d88be100a08bc58505c1045608b800b02290bf617e832e8e831cec03b874094f715ec1624a798036216253bc55f147e0b7a539ca73058906660a6819894eb099c1024a1989f6171228eca190a3917be27a85ee8b5b0fc429c86070b7916862de86070b59158e14281b3061a158c2e185a094e715e4308c6130c2129c62fc851c94df25941d2895e94db108c21b4a6b8846100a27cc53d058a13e42bf4a69803621d2533c01b111529962138a58945f28bc28e4a638baa156a530c30705ed297e18f89a894bb16542d24a5b8b7217fa3e5c01b00321f2a52cc40d0805295e2f2850694ab006c43f44d189b20f9c2684a5389b21342528c6070a71293e16285dd0bbe15f22edc6070bb529362d285fb8bca17ea502ca0505f128060e38a01033d292e162857b09e615840d94a498a9a147e2ea851e8b1716e42c54a47838e068a298c01f14560004504853089e313c42af44ed8aba13ae00084ed09d5291617d8a050345290e2788550948315441718a3f89e21632282c5f90a091396272817a947b0e0c0764a3b8452285c5164a3994620b8a51bc409080528d61bb8a3385c60d34518c585145f17e42d145958bca1652516c2290409145e2fb85169457047c0844a2984520ddc50f4a27840628741a545a98b7216a2512c5d50b4d288e0be8178944307240cf4a1f869a081450ec5a90b7215ba50dc1d302f528662fc85688a9305e4272c54909ca15a41024a1782f627bc2b44a15840215a4272854902f1284e10782029423084410145018bee1402507c5d50ad9283617c8a0b80021654504c5e509cd281e053804d011d28162ae8a038b721662500c55709ca15240bb49ff804a0ff41fd89fd809a00524fdc5f90b0915662f2855893f30fec1fc89f787060d624fac1c913d627ce0bd89f18aae27be2fc854893db0c7417149eb8392068a4f4c1c902f5) (ReplayFast.packedGroup 6 0x502610c37905c1307e1bb82e280e301b41e98070983b0e0c1734c1b800a0bc40254c19859e0a4c14880ab815601b250eca1d0691305e1e48072982b0abc1694c1384ca080a608c3a504ca289a607c3a505f128be51780da86030c9418283c5060130361e183cb06052e761078b9c974f0b8c5d3834c97632f745d84c0b85e20b9a506c3a51419302613483a7144d301e1e28304980b0ee45fa4c0386f22c6a600c11d034a01ca5ffc5a70695062611e81888bbb137c2ee45538296154a0f4c14b03d108be11e822e8b770a1c2dd441b8812106a54ec02515392ebe1428bae8b73136c2dc43e787c20f9a0dcc39b03712e5e0588b96975310845d44bb188562ec259fc40b167d0b9620582e497fb0b0426a4a4f84b603f22bac39d06d60d6220dc45b0835149619181d3141114561bf82e087e300a40de816c87230adc0ed422f855a0e4406a848302e603dc11785750a4900ce01983410a2a0fc22a9c1eb0686293a0f4c1e90062091c270c4e10aa6062a5fdc3a5147d2b4618e8ad097f31354549c42108b62a4a5edc32917b528de2108a3697ef132c2454bf5884a01445f9c31306052fc60ca816c946328c4171452f86ee2e3228ac52f0a2a03e408f80a497df15e42ba822e8b3309a41d48acf099616625f6c3c50bf12fae4a48be986c2218a5f3c25301fd2f960e7843e97c70a4410c44b1884612c2284c50903452f8621185f897bf13a428c8a0f019a041c10145f7800a000c2fb4bdd88c610d25edc42906092f6601289fc943f0dec50f4bd785d605f420f4bd5850e12da27fc4ff09c52f4e01481bd02e12f460298137150202bc1e4811085cb0bc41724bcf863e2aea22bc1eb0686115a5e6c2d505ae111419643e787d20f9c33d82c10e39092616c82d5070904d603b82ab026906ee16a82d7065d06e6124848e836f06ec0db82d2836b06d40dc82d297970154193830097930d6c0664bc788520ca41804bc586f20d225e1c2c102852f060f88432963f0e8c58f4191804e06440b64bbf82da0a440b74bbd87460d325ddc28d00d900fe078803e94670e8c5194bb987722c8a5dbc3a909452ed606e82e30a4616325d9c0ef044203a25d8c3b906052e061138b808aab109c2048a7c83131554575822503112ebe0308bad82462a8425c42bb857613525d5c25b01fd149e29380f49753102422d844e886b0f14166c3cb06ad09de210831504eb116c21a421f84ea0b1c13b421d843e0b3410e4ba7873a0c5c1824ba58b520d2a0cecaff03392e8e59b820497430c9c182474b9642147c06c47358e96034c39a44f781660ef408940a18246028427b853a973f09ac0d14b9d844e08025cdc05315cd2e661338ae8972f0e0c1ac4ae3804a2b8a5cac3a506952e4e2658a4c9723015c1dd83028a1314240424b8f850e16b602e85ac971b08a45044a138ae2284a5a4c17d16912e2e210840297130c9c5bd455f8abe068a5c3c1d302ed010602080ac970b18142be4b8380a60444034808a97032b1c0bc4b7f803213ba5bec01909d52dee212805106260c025bcc26714312dde022825701fd2dd623183bd01660d5a2c2c58505bd2dce175841c96e307bc0564b6f891a12225b6c31d05ed2dae0e48b1096d32b7c1004b6782da05bc0d282070ad92c461328b108337066c1014b6589da06825b1c1c709c92d862138a3696bf118c16c8b5a96bb0ef40598b2296b705342014b598456081257fc1a515fd2d5e18b87368bc30b642f045a185b216825aac14101212d4e14881ed05a52d4620682e4969f08a41004b4d89da067a5a5c21115ed2d26103816e968f17bc2484b45825a0372539c37b045a0372267c37705c1085653984ce8327064c10a816e96770dec59d4b438aba15bc2f84b41805227f259fc19505e2107259ec36b15f52cee1158afa96730e0c1d78b22966f283c2744b358f3a006c4314b3388c60ebc1ab4b31895a0aec26b456d834208de2b68202846b08dc1648234965f09945164b2d873a0dac5914b2b816e03e20cbc1970925164617785910b792ca60088402964f008c43a4b2592ee071c41e4b2388c60d62590c01b09d12c7e17d8a5d94ba0d2a58ec36106911426284855c9637169c1a44b19839e067a58bc01d09d52c56116817a962729c406e4b1184522ba2587c39d1501170e2f385c2961b08a40bd4b0b838e05ea584c9f3033d2c1e12e8a80960b09740884b03803a1eaa580c1c7033d2bfe0be816c95fb0b84518ca3106912bee078801b15f3036c28f84e895ef13ac2b7820095eb13bc2cd82f695e7006c2774af1826e022a576c26d15d92bbe10080bf06912bb613782d2956b006c2754aa386ee0dec4584a8385f60dac18b82e88e830e9417282e7062e0dac17d8a5d0b95184e1b082111519181e0e0819e8bf3117c25f84ae8be309942f2c2030342177e10381a502e1175621382d5081a03122bdc2ab0af5173616a814d0b99147602980af0029045e08b84e2818b053453e40bd818a02f4100851d01b5173e16a8a9c8b9b00a454e4485899212122e5c3a50699172618f82e28b87122c1a684c9073a12c22ddc147150516e60a38aa280f301e43a045b389b62ad22c1c4dd0b75124626e84908247051c0914121828e0482092c1470249133626c84cc899f1364267409d8296027204fc14b013d123e26e848e814b052c052445589be)) (q (ReplayFast.packedGroup 6 0x34d62318a6a9a670de461944ff89fe00e22a3c1830a8e05e22a8c55102f534c656381769a5f00840d68b649a5b08a463f4d2b841a2bda694c1c716212c2e00d84fe940b0c1c5024b01960227c45854b5b88422d6a693c42308162d6a541c5a914062a0c1a64d2580aa02420fbc1f70159059e0b3847e9a470b1c10c4d21857203a409f4a8787a210ca2dbc2d7150d0eae17a857d0b6e0eaa20ec45b0812107268fc051002918f631e863f00293476013816c8cef0a5c0df46758cea19dc00a4b47968e182268dc293043134561bd834886cf0d9c68a42ab855604ca68cc01f09c530561258c14846f099411b8c3494df07240bb498b87862f824c3c2650aba15bc61a898582be080a2a0c01918750b161f482c50a8204c2476c8ed11fb23f41d283a7137523f64e183a9136523b648c89110746243a475c8fd11ea23b41d188ea91fb29bc1d483a712ad23ee47d898b11fa0ea44c248fb930e0e9c1d188fa930f261c4804d178b2618562e88ab88af325dc4bd836110e905060a0808a8acf09e4120857883f7159c30a40a983f602a268ac46106ad344e078801b0195344622d83cd08610b361fa83f3059a0c0a687c21f04e60acc0894d0d85120862685cb3704052b864c981d312dd05d652b8ae082d705d40d2817d02d52d265c08b491901177602b88e48af70fa42bd43b580ae0ed22a9c14b0bb9137e26f8552970700145c14a5b85ae296a06fc40b01bd00fe00d803e98af317462b45bb89b616ea639c05718e530fe02b8c3e9817102c6054033829600ca21ec4df09b210f2684c1d3190d341e12e812d023534160e38c8693fb0b544fe4cd582e233540b64a7f838e29fa681c28b04e1340625e84aa819314640644a89829a2a2266bc22719ad33fe2158a7c80cf05b4033804899fb05345354cfb832a009c0b74c0780aa301a54ac2d7152933e619382e8887f10fc5b94a6d897a29b267bc2291615106622d8418982f00140058c16888710c422184aa88a710ac2294cf5897a10ca229c45f08a533ce07780ea94472d3c5118a2c96e727ec4f782df16e605da254c3050952112a678c40f08f5332e22f8cca98e710ac6394c3f885630fa677c22d16152a3e23f8479040e12341008a8f0911107e24482eb091a107a55bc1c9033905260a381489447081c0fe8a22829305240644a1d86ee2874516419d956e081c10185690ad627bc2ac819d02ed2ade0b7817102fa069455b817681b305140a480d8893f136426d849e99db0ca45d44ceb8c0a12ea50fc22b143d33a60ca83f099cf108421b4ce58a9e2e1a671c4bd0861338606780b499bf0e9417d4cdd89de31da60bcbf5062606f460b43b5884a0ed22afc4cb0abd30b661684a288a712f42294cdb966e28b266ccb37165d2dce0be8b7299af2f4c1f88cd5840e05f450a4cd384d22e8a668c2651745114e606847e884f004c0088426887f114c21f4ccf80260044666c42314f9286e5638a1a992312f46488be0999712f423f4cc98452286a511ca2302dd031621580c4993707045d44c6f87462fdc637834c983703c406d40df9936302c0ca80df183532b6275854f0ade32b264ec2671939331e11381c9159129761d28a5d181d2e8e1138ba2998b073c0d143b5861e0ed41814cc389de28fc2cd8a829983089c4fa4cbf86d628fa65ec267174527d613389f49977081c5e94cb9874a2b4a276c26709d932de0e48cb584ce2b0a4c3c3a5130d32ce2b88b4e9963089c1158988995f0f3423d4cab995613a2656c17916922d3a655c51f01b932a62f38bf6973f073c5cf4ca78ab2069461a4ca5839e2b0a2f8c4e909d617c2213c42714f913ee27d8614980f0c9c6038bca991f169464785aa994707240cf8aff02ed326e0ca82f11936306a650c3a905f1327e1b58ae4993b2ad42ae856f0bc9326e527841e99330cac1724c9784ce240264ac32705c9324e11681788be3283c2ae85f0992312ac26bc2b509ad0ece21583b2860310a41804c8f8ab232362b885f099170994134893e94b710ac52d4c8984ca089c4fa4c87844e2b22642c21112a913b62768a4699070844640c22715ed31fe108820098fb04bc132850898f70efc5fa4c79862a01ba622cc450409181e0d2860698ef0e942d5859b1506172a63ac11d019931ce1df8302987713ac61d4bf3814e01ba1d9c3b317e531c60e78b4c98df16a42f449eb84ca27aa636c22b17ed31ae1b0834a98d30084633c0230f9131964a280b1115d318e1838ae298c303040844c5f915e02bc4734c5d816602bc4684c5b90a202c44464c59919202c44c84c57922202c44544c5586f2172a629c8790166215a2b2c56503a9314613381a290d302cc4344b6d8b362db2627c7dd0b6b008400f8862897316d425c4c3d89d6099461e4c4d803e21fa625c7f7003e22522dac6030b6a0eaa040c50501013126011888c988f239c0118858988b042c29a856e982708446094c439122008c4a44c418646073c0978508987f0efc1824c3d8aba068261dc55d160130e64cc826512312c4e5898568986f029c0364c3584ca0682619c58d0b562e9a618c8b7015e23ba548c22b152130be10880ca985b15c43004bdf89de2f7c2d5834a97ff0e945ff40fd81fa011a615c01d00461e3a612c00b184930a61bc82e2984f07245a64a3986f228e45e24c25814e281c0468c23857a) (ReplayFast.packedGroup 6 0x126c2d9860f04c62baa14ec20d0d81092e20281b100b6092c14e86850c9e030c345429d80b605fc0c08285053a1b04061870e853b051c02d84db050e12ec305860f15162bac14d81c5068e0ff414e81dd05462f021a3c6a101861a92151c1ed03b90a7621c845b08aa1af4061870a850b016c10686548507116c218424b80b6100423f889081c70534347864f01c616ec080826500b206b43438681051609c416581be836310140d841b980b61acc3608287092a09b45d785b30d26183411c853d00b2048a0d8c875036206e41e583c3041a016c2008011001a0ff436086550d760a1c25d860d0a7a048c02c81ad0d2608e414584af0d5e046424d89008373016c200801108fe23fc10686b5037210d42bc41b980b6100423f83d7076215e20d8c87500b61004080820d04ca1954357811f043e06c423f86b50fca0c541eb83af0af106c610f840107fa0f2c1e184ab056a09c4082c28b086d016e20083fd029a06e414e8d5b08f2095447e869900b5038e34785b90c9d016e142805b04d223f41e284f901c600340088673023218e40a68903035a239a02dc28509f223f41e286390ce6038c14181b1049600340088119080210d436e865700b61894082830f029a23ac0d685ae820b1b740088007001a0ff41d483a7023e041433a8bc301120c1444d428589f223f41e286390ce6038c14181b1049600340088119080210d400383fd029a0e8414286dd0cae016c08f81050c4a19d45e18887011206b418288ea850b18e4006801109f223f41e286730232038c1d082651331092e0068011023219bc39186e5020e126c1d041b1850613e447e83c50ce606c424c84970db906c631c8283050a136c071800d002213e447e83c50ce604642008435053a06e46ad84670496053425b86030c1e18441d081b10dba195c08f8887035a0c3c47541b1880211e41fe814d054609944b7877b127e268c0d8834715d6060421984150d190d1e151840107ba041c266866304520d1c54743a1829a0e82141c0e3001a004427c88fd078a19cc08c8639053a053433586e10e42041c1418729093a0e8648581ad11e90a0e14e81b90802356c23c8255029a348c26a40e3801a004427c88fd078a19cc08c8639080210d414e81b901c619ac38786e10e420a0c083812309ba18f429b83a1068e127429f87190e520e1c26a8bfd019e0a6c098867e81c713e447e83c50ce606e431b80e30dae1c1c083849b0c7918de006801109f223f41e286730232195c333849b062a18da31ec00d002213e447e83c50ce6046418a87d881c723f41e28401053a06e46ad847904aa05340718219058e18f424d84991abd18f60a68401053a06e46ad847904aa038c10c82c709f223f41e286730dba125c26a86e48b5f24141d1890681c718e4142800d002213e447e83c50ce60464200829d0372356c23c825508ce092c0a68bd50c1218342d7853d0246049405c8219058e038c36e8647020603fc33e81430c7a18de31b87e88c7b001c0068c3681c70044003800d020e041431e8675149e038c36c8347071a0d8a31cc8fd078a1004008843509f2356c233829d049606e434f86510d361a5c14388ab0c7219cc34a81070936048c5508bd48ce70044006867291570a7447e84010372356c23c825507fa053434ccd0d17d918e61038011001a18e434a86738512343a31cc69b0ca20044006814d04ba041c24d811917aa240448f890b11ea180c3068263068e008429f853d0d32320455588ab017218e4071867307be04c247ec29d04961b261fe84368c6f099c13287d88bdf15c463b44f988020a740dc8d5b08f209540a68d1a89bb352c4834481820e248413389088757246c48e83a312410a760a684c30439011602281988497356c2618291037210040a6847904aa086211cc3fd029a08e20dcc3fd029a0f2c1e681b900b235541488239886207d40df41b98786355c1e783cd07960ff40068c0d000e05346ad84370862119c23b8be3052207d4164823904a2094c12581bf00de06e4333866b0c6e19a46ac839b168e12d20dcc4670802004400683fd028e35740dc86fd0e421c9c26e839b053a09c41398101022612541d584aa853b1b343478721028e004400683fd029a17e408c86e111fa23ac47d827b053a048c0bf84f88373119c1fe82870976182430685ef0a7a048c08082710bf223f4364871f037212046afc4d50e4535760088007001a191c32582870976183429e81230202041c138863c9ab7053410e43ab87561c0c222c089088a0cc21d5c3db066e0eaa6acc495093609cc32b4d57802205341b3821c9aab0ff41e681eb879610da051c1eb0145354e16782d104352996007800d14c9354609b80e6851b044c14682729a9f0e0c6a74aef8ad2168c5774d178642345c17d4d4f86aa0f0c1ac4cbf91da32fa6a6c4c308fd34d616c8d348ac30b54012814d17e2065406f856100930bc40244d4b84ce247a6a4c1c70a112f6e2158c068a57001c0048402831701545ed4031847a035401880f50a56062a54dc0251535351e09b8abf01ce093c07f4d458ae230ca27fc0f109fd350e1d18a3e9a830c7c17b4d3f863a2b3a69ec3a305f1031e0788b210a32031a69dc061021134e6018807e97e3009c5f84033873200ca5e3c055178d29662108a5882eb05d42734c4184ca310269bc2111a15))) (q (q (ReplayFast.packedGroup 6 0x40408980b7088a0414330866b0cbe0bd41ed82810971041605b805b079a0f2c02e827f024614ec29e859f0c1a16cc37e870305ea0cdc18540b780b60f3c1e683c300ba1c843338281175901861fe800d00b630341e783cd0786010c2008011029a046425781050dba069c092826911c9016e0218401002200341fe814d00b60f441e383d506060d5c05b81990e0e018434b829909820044006814d020d018602d83d1029a010c003801107aa10041e38357016e066437a8663001a069403080730371016e200805b08fe0174021814d129207de108886283731f8402e8043029a08443e3406b80ba010c0a6895b0422219a02ec1b900d601720dcc04300b61004008800d07fa05341e883c7079a0f5418186bb06ae1ad40cc84bf098a041e47581b1023101ae021805b080200440a6806b08fe1ad408383c903ed041e02d806b0d6a100423f8043029a041c0dc81f9075e06620fcc06b00b6004435a840108fe010c0a681f68373016c00886b5080211fc021814d043e06e40fbc357033106e6021814d07620662083c05b00d61ad4200847f00860534357810703320ebc1d881a784ce04920cccbeb128904960a68c8b11e9041e02d86af0caa1b040218401002200341fe814d0d7604642578107093623d2035c04300b61004008800d07fa05341e183cf00d61abc08c84af04ca099c47a406b80b60f3c32a83cb07860ff403541058802004400683fd029a046425788ea8087010c02e820d10fd02de02d84011a99017602d805d080202dc6a68994816f016c02e8401002202dc1ab83af0762087c35780f99332038e1348902816f016c02e86b5014b26441b0887e80bb016c1fe83cb079a0f3c1e1865500ba01ae05b843680bb1aec32a86c10802004400683fd0d5e12bc08c81070936242a021c05b0802004400683fd029a010c1e783d307920f5423f8357060610c421b81f5034a19dc02c806b024e017435d80a501c626dc1d2891481c708dc48e40a580860f4c02d83cf07920f54200847f07fa10dc0a6843103ea19dc02c806b024e01743598621067e00441ab86b50af21b0423486bf082a1a140bf8183014a143c2ce8aad08261ac202ec20f07fa0034181840100220d5c07180f900ba0834450405d874a017207cc20d10b9038e106889e80bb1c8437c862f050212ec19f830c808b157429a810880870114151824b01c6016c20083fd00860f2c1e18431086e02dc02e841508f502de20083fd051606c425582b50371017602d80450546092c1fe804307861aec006840100221abc2578119080a1202021c2a30496016c02286c101c610041fe814d08fe1ad402181f3016e06fc07c82c700ba10c420a845b0d7e077423486a112f603fe0e489c480bb016c2008011086a0f14187805c816f016c35a86c107fa016418a8431016e105407f404380b6011435a82a304961b0407183fd08661a4c0218415035a03fe31d86bf017211a42dd40f9829a07cc07c404380b601140718b770d62095c07f80430c420d0401686b50546092c360828707fa10cc3498415035a069c35f80a508d233ac28740f9851606fa02ec6bb0802004400683fd095e0a3a022c24b01c6016c20083fd008a10c41e5847f041a017205bc257000e0034039806f03e6010c0cc405d8802004400683fd029a10c421983cb086a0f1418a830f03e606fc14584af02320a7413382850dc21b5c36e847307550116151824b01c607e402e80b704ae01140cc86f1008610543938397041a0914319827f041e12442f68a5115522a9c37e842f0d3d02de151824b00ba038c0fc864b048602dc0828199005a1054393839b01f214b42fa840509210416151805d0496192c05b824300b6038c200824d04b21b34393847b0736101443d822704522a7c54b848e80bb038c0fc82a304fe092c20a8417068e1bbc1d081050c12182c30685290b3e14f402e86fb07961c3421780c30d3a06b4092405d955a016402e863103ee00b4021864904862caa082c3fd154a16cc386849507960f0c38f849b020a1b7a1d0c2a30496038c1f6839307321c3432483c30796095c38f86fb0332010c31883a10b66125424d86df0d920a2c0d843a180ba0c36305859f06190d1e13f8583074218341cb839b072a14f432086e904ae0f2c0cc86e70086189c1068aa88547038c02d8655068e0a8c3358415082e19a432d8397074309142c1846b168d0d1e02d865501c61004008800d07fa0534151866b086210cc1e58435078a0c3c18a81f308fe198c33381bf08e60a2c25781190cae09941d542a389820f341e88011078e199c1fe800d060610041ab84c703620a3e08c88ec81c7038c125c24b078e1304151828f03610a8e00884c1078e003408c83cd07a20ff400683c70606100400883570986083414e828510b10a7610788a4850b099c36e83a9074e226a125c3cd07a2016c00883fd001a0f1c181840106ae1aec1258119098223b2125c3c7051e13040d84105820a06c20dcc271020206e2071c0e304960f0c1e583fd086e1004008800d07fa0a2c0d884ab056a09c408983fd0862116c55941b18022003468740e3849606c402d82850d0a083410780e2850b06040bf805b050a056436086550d5e0a1c13184db028e29ec3028a510b6609ac090428580b60a740c0817f0786016c26d8285028e0a1c10686af0d76) (ReplayFast.packedGroup 6 0xf4e29083ab95de036a0fbc2f303ee2524180840b074225341d58317064e20944a58933076f09ac25b43ab88160e844a683a705e60c04174836b126609ac5c9894a8743004c0088cfe83ef07dc5f482f3060230244a68bdb104a218c16189328733006c5ef438f839e31f2068c0bb01a20802161cc1304ca0b0c2b54341803a1e52180c00b0601051e11381468603251c1808942867f2c8428c8d128587156466240f7858603dc41942c395c2071c0e7897885830d6c018847e856b002c07441ed83da07bc03842ad81b629240bd41d5855a07520d3c0b1034d0a464c5803081030064040427d815e351a13dc4211a2106fe1fa81be848f02c46a7414d85ae053211ec0af1aa108e60098b28845f102420c41f581622ce20f4c32b16a106fe21484a8837309940ff4147845625f2022c265008a068a09ac21908f904ae1328ac28243008c62740f781ee20fa083c88f0207072443f40f7839220d207ac4051339035e1948c3e81ab041c06a898306f2262206ac37b06fe2602069c22911ad02e629f8566816f02dc106820f112d02de642886480f313ac4c340778046224a019c7d50f9e1efc24b87cc8063117c25e8479199609542478291016e00cc22f84bd08f200c4211840e806700c425e84230862117c0038a37006500d6211845f192100ce211845f037100c6665848f08be12f423c825517c6332c247829108be12f423c8255037e07d4169829b0826105422d842f001e0b0416c801305aa108c2338495029e0fc40958035095a2cc45e683d3070a2acc04880ed0152293c03b80d5006218fc37186d50da21964369839909b60cdc0a34031806218d431586230c2e186c30e86290c3209f41c9823d01ae02e409040318066136c16183ef0e221a44367866d0c9a02e40184033829601e430284b50de61ab434886cf0cda1bfc326838f03ce08f413d8033067d01e6069807904fa1bca06ac3e707ca19e2069c0790d1207a4321407982960e3c1a040778cf61bdc38d87050e0218b437686db0cca05141f4810307260e8201ac48f037e12f41608ccb0522117c23c841507e204ac12a81f505a6104c22d8467092a0ad415983ab056211cc1ce825d05b2004c16a82d704aa0cb41c2823901da02a45278035096a180c304853f0a5201dc33d86a90d8e18b438e864507d6034409a407780ee1bac32e86c30c860e3407a407785aa0b5c1c780d301aa01e403b8037048e03da01ac6f30e561ab434886cf0e36193401a822e837f117c25e8ccb08f209542478423086206fc0db83c517da0ad423941bf8582123c66584bd084610c418a84bd084610c414881bf0596340c5f642c19996123c22f84bd08f2095421183b70862130c1608be287a70afc5a942c18026003c0db83d3056a0b0408844c3878a11ca1dbc423097a117c0fa8aed076e12ba11cc00f012202340f78238891f29b421184bd0866117c22d81b9878a324203cc0790e621cb403e872e81ab20344078805101606e440340d381a6035c06a873b0e721ccc261873c81a71cd426283e501a6123c3a187450e8e136419c8146898b1d443a7875309870f8419c84db028d103e2078402897f00944fe44b9985a2d6225bccc5039e18542ab449d89ea09ac022414d80a200a40a68c170029126e5938926893301340538140818f006c0634497970e27c458c4491845205e2047c08d1846023a247c74901ae1cfa240c8d511a20d844284341868215f2044c2d505ae02241974035806a00dc30b40778ce2187403b8682842b136410a447f814a265207ac0b901e911ce22f84231a0107e620481f888df01545d843e3873e0f8c1a6446b85e21eba234c38705cd115e1078af688ab00742a344458306018221bc3770691100664d817a87fb0ddc56b82e3146211bc5b443ed84ce15b21eec46305b22d821edc3db0f1e00643e443db803e006c3c243d78f6a006c4464081812a020427143d1825a0dac07643c380aa2e8211fc3c306a903d611f80d501e90ece02883b287570a2460a433f867e16b21d0c4db066e2e3a167c05117610b1e16382cf03b50e6e56d8adf16b10e5e1e98112868f2c641918a768687297c41e430d803213a2090c84f04ca02e4293812083f711bc12241d594a607ec0ea430b857e1352151c1830452018214ec22915ed0a0e21084c305050a5e53283008147115c28980a2851f003c573428584b20b4a0a3c147170a16ca122c245092109fe4d88267131904ce150813284af17dc28e424b804a0134571829700dd028e1a180a284730a2415882d283f3116c54c41b9863a072452241b1845a0dfc06d41a7870630341a9414395222d62098c4a3034613240e08ab0824b103439b41238452252a083c8bf118a0ddc461410584c60fac1328267026213ec26640b7829a0862035c2691a1501861068a1480bb008c442405b830600746984043835a00845a6400d9a42050a003c3fd00b60f2c1e6800d000e10da006c05b079a0f0c021840107fa05342578061016e017400683a919161b72006c01100b60f0c1b383fd001a3034035405d8022016c1e1806106ce10041fe83cd095e0174021814d10e208444b540b78022016c1e1806106ce00341e7811900ba010c0a688f104222152003c3fd001a016c60683cf079a0f2c1e1805d08020044003828b036210c411c84950956016403782b504e2)) (q (ReplayFast.packedGroup 6 0x190c21589910772118c5d88c59047200d45ce89948c8302a4052802109d615743208643835a30d2320c42b00aa13bc31ac3ef132d16864df8555137911fe20289be876710144e540a981520ecc3e2802119b2210a1d9c7c3004213ac41b856f0452080410687fa815302a41d981bf01510ece69487f48153029416b863101520ecc4c880f71326321c1918c5908fe2aea054c2d701520ece2aa80f5880a2652054c4ef132e163460f8323132502961d980f50b422f6c052829708560b5c2a980a88c67101442040a981ee101402187f2814b18c407a8bdb052e02943d789930c6a20d2052c0a901ea168460582d70856154c2748a2506d60d144ca80a50691168620580f4837f008431e40f58c820b5c21580f50aa61684321863300aa116c19481be8c87263441c8d29135d190616b842b01ea154c20289db16d6267231fc0210fd518f60d68c3a88a7081c22980b68c7706b451041559876055414f40f581ea18a6011888881eb03d420489d719b2266a07ac98d16d626ba054c629081626a4314840b015100d62048034815302a420483b9006902a660284090c6603d405487ea8c7306b46134633880a2752317c405135918a621582d70c5e154c2dd862905ae10ac2a98bdb076618ca31bc229143518ce3198405109118ce319854f1992270231ac183162e3392319c4eb00421fba318c0210fcd18be21582d70aa616ec3178297080a278a317c2d70856154c314c40513a5170e1fa83f3144a170a30dcc570c36245a313c0230a1d189631088f68c470c840e98ab88c43239c48b8229188e34ac42c461d95762cb4569461b988e2af230cc31705d6121230bc4610a8518561158cbc8c1f008c275460d8392016a305c183003a2e02304c4e3184e27bc0aa8a6e8b4f169c2b94605841a0802020c4ef16d9001e00380408c07001c54245f7800e2962156c007055912fe00384be8beb001c5c54257800e095a2f0c0071535174e0038a948b6f001c2db45d1800e2d022e7c00713f916ee0038a5a8b73001c5ec45b3800e28da2aac0070aa916be0038a9c8b43001c535459d800e17822c3c0070b41154e0038a7c8a3b001c28e453b800e173a00ac0070029100e0038402887f072418e85d1087d11561bb8a3e883b008c69541e1863a078220bcac714dd065e20e8197045d0dbe2f1853a85cf243c2c388e711ee16741a283c112320e8c48b82e7121a12d451442e7922e08a448c83a306de0b9a1bac15915ed0dbe48c8903043e038c574875903820aea173c917045224641d18913099631bc1b5837506de302c3cb82e70306134c175875508aa105c2a9875c8b3b23dc2c3890f11ce24442d7890d11ee244448b891911ce08a400382d9080a24542308a371206167448945af9232001c16c8405122a11845c582471226240c66088a88b5b302c1b58d428b3b07242ce459f83820d460d28350890f07040be8a93083613242468486847f0e0c11f459d82f60c74565854a8a772dbc29d4587922e161c47b859d11ce24342cf84051229167e018829106b6097450e459d800e34d44884547860e151a2c3c587122a1014473458785aa159a15dc2bb1525160e175841c8acf001c6664561995216222a3c1a504e902a60e48042810f08a46564049804e06541728561167e012404380a88a87001c4fb453d80362d2a29dc9fb13de0b845eb8178847f1184058823f0a8514de4f6831d0b0d121611781f9091a1212296c3af06cd0f9e00383e68a53005c6614353870602c41a945278046148e10682671a15144e010850f841a342a146c28d023513ee24b897489f305840b183ec81cf099464b400d801a039a17fc2ff17211386134820289bb02c451e44db84522de21eec00707b90c461888bca89b331d408c44b9878a0f2c1a94435899612e2188c3f319f10bfe1fc8356811f01541d682ff062210d4059808e859b02cc16644cd92ea2dac4c7408f811e02b45b882cb16a9131e003840b14f907be003840b1a69010628e8053148202340f7804085d32e5c1c183f505d1130e13584c2859b015c1dd82cc898b1ff400d878a89870e9c52644b59872038e13380e2894b099c53f430f861e008400c879c861f1f7400e8784852f0c942148ba903f2116c1858297094a0c3c2184285839227cc5104217842e0b4a125c0a7049507ce0f98284895b005c0b6816f034a081c1f644a9978e0f140c5449792fe0e8c4bb40e181c2022a23fc36b177110be19185d3198910661b08b1a882b0c7c0f044138452099c5b1440f80ae02cc5d843ef86ee30ca1f5c37901b90fa61ce853087cf009415643e580a602421a8cba904ea0c5c5304275884209d2181c313178d0ab616b8d1e853f071c698424180da01bc0d28a0483ef0c840e78a44836332ac277858d05c601f456440d186ee2bf2008c92712960044204894716d624ca008c011128a02cc473401191ce252c0578011154610240688953125221944588229126a07240bd82ad13de2bba068c409124e02bc0088aa307e6002c1148c33148605ec0688c31039222b2068c571145a08a4100827914861244120829f03ca148c53980d9036207dc0e4886b01a213ba0fbc8610ed2306c270401183ee10942058011128a002c009840306a20c06187830283ef07dc62f886308160bcc180894b06f608ac30989490742253463685e90bc6) (q (ReplayFast.packedGroup 6 0x222a167c3b3059e1894008863d0aa218ec23182d90b6616ec66c89c68aa3263c16c84eb0a9e19b42dc87b3030629bc2a8466d89d615743f681ad14421542335c04d0029146e2ba82fa859f0b3c0f783b38c4a017405242cf859e1ec40c184eb0a9e12444d742cf80ba18f41d98c99059e0ebe2318b33075e0f3421184538956135c25743b38c4a017431e89a905b216e43f58889023e18bc10689af045208042b7851b179200c2148c40b05aa159c4f2405d8c4a0a441d9866b0a4a114c02e466b8c4a0a4400e863d0cd614944c684bf0c6119ae00b830f0b9e1ec21d9c291002211fa148c62505220e943358bff08aa0d6c01883b28cd70a44312866b0cd30994336862f081631dc50986688cdb0e94018898706b62e92335c2910cce1892334c1ab1359199e0d5898c8523004427584050ade26dc333820304ba0a42333c20d1115150e22f85428ccb2ea430382748cc718244d54661897a116c18a84308cb702cc4c8463d8c7a137c31e84850c9218f22a3c1c70452151a328cac719ed18f631e815510fe0834325c29d132d190e106829d1371164e444888d03ea21422a3c16116110bde18f845b0812071c5b985570b26067c2a382f688ef11dc018463d8ffa1904421463b863a187231cc40511a9186e2d988d286eb138c4f7822906ea12422eec20d190116ee1ee88830c8226922a8c3dd1369114e1bb84530b9514960b08163046d137e01187fc890b05840ad8a0088ff008c44544538b5615c42d189ef0922055c5a743d185e2102c3a043b9931e34a44dc432584420f42182c9a9059f11fc11cc2d5006906ae277840b18ed014620289b6806b102c2b3401180a200d400882ce806b01440d5846f002316ec01a8010835700d46278051006a06ac32d8051006a2ec402b881300a22ec402b8035047223a42ee81c70772118c1ac836b11e608a467b8b8d0a4a15442a6831711de0bac2f38484847300d40288bb10bba071c02b846307722e5c64388a68357118c215823880a306ac4a2803580a20efc6398325035600d2028c45300aa01440d5842b09be0ee4237830507860c5c30d890c89bf01440d5891088a7114c60281ab00a2114c63d891088a706ac2298c73064a20f40d5845318e60c943f781ab08a606fc26f4035806a11fa26fcc73064a2642229c05108a61f5c16b864a88a70144481432581662f72153c40b0b7506ae1928c7b08a6239c229832503562dec5fa8643122d06ae31e8453188e18ec2298325054e206427181c70356244c2048b7b08b60c5c5b941ab864606aa153c55316f60c5c48188190357072461d850709de0a7c2718a1b03560a9c2ec81810a0a2f9426f80828aa7243414b8912898f0dac11e4325898e313c1928553187e0c5c55d8377098e252a192c325098e154c61f832712810c9631c84c708a6154c61f8c73077e015c18b83250cc21f02192c553187e131c32883251281198662781c70a0e321c0968c5f072d194631c81df098e154c61f83bf062e00d41a28c4f043a2fac1b48651038e13bc27387570b56295c05b834901060dac04a8c0b0f39194641686510ff208440e487568caf071c5618d070a0d18e626389328aa7114c47384c7898e195c2a98c3f062e0efc06b8c730856198431c80af0cca1fc43e881c90cc5199601086648c730c5c02a8397025a04dc2db80170cca18e43e84665835a13ac55d855d06f22884469466180aa21fc1068661072e02bc464822706f235141004661825a04dc4648639844e0de45da45538cae131c61f83270fd600842638657187e0c9c06b898d0c7226aa01ac42b05ae00d42a9465788a61f5c229863b05ae06b401084e70ab2288420289130aaa245231ec4530856301c48644c78cae30fc18b863d098e319c3304663844e0de4504466195760ddc3fa465788a61f5c31ec657187e131c18b802115760ddc33080210c7a210a330c021062e2aec1bb89968caf114c16b863b0c9700840d6863d09d61574510881b0aaa101440e463b88a6240a263c4c70c960a5c07b865718d218ec64388088c77341427587d111a6157431d46578c6223244c98d091069192e3f58839119a0084682898c898f114c32580af187e31cc1df83170cc2131c3e285b7002e0552263cc73077e30fc18b866100ae10ac16b80210cae06fc20284c71081195e05788390cae141a330c057015e18c441a898d052e139c07b8a57010a195e09683968c97206448687d7052e008427589130a9e332448b4507838e141a229c65b00aa014421586570c96195c132865b0cc2014402a834508560c4c5fa864717960e742298a268cc319840288c4e8cc301444998cd91295197e3d2801b10dd1976191842f07a23522325c64b1295196e0288657104a1966694894a8caf0144499465589d609942ae8a468ca3209c14b882a8c9f24d414b893a8c9b16a42c58377174d191e1ad8031033108e6008823881531f7c00f886480a302a46028051189202964c88cd91381014605280a900a2191c215864b00ee01e2325c3ef0ae22cba324c02310fd191e05280a900a210ac43f8997041a32cc1f7464585ae30942dc40eb825a03aa321c39d062e28d2320c20d053902a605480550c82190c3f387ef07722ec40c580b10fe232243e846438c8202a40528c670856015427783ef0fe91906054864100420154275855d0ade) (ReplayFast.packedGroup 6 0x21421a9c22702b6058c2ed8c92852303e41488353129a129449943538c9212942a389ce84f704bc134827a8523126c07c427b875231120b5c22919a903e607c827b02d60bcc147c28f101109ee07c816b084209ec40442618a9e1574651416b83de0a440b580f7190d05ae16a840d04c22d6c230846a81f307bc17980f9051e03e40b5829109d6175c46988d70c46236207cc29104c205ac275856f0a9e103428f80b10e6e0c5c569839d06a60f3c07c899709da273a28fc8d719ee232207cc29d145a124467b820704ba05f40b78003023203e20b5c51f052213ac2a78c81040e089c50d826102d6264a2a2cc3b0a4b2bfc14f451f8522098411384eb0a9e3204103851f132e05ae0e3816b1875147e27585e90a9e121a130c1ef04c10f1e2788a46875f0b5423085f684c3102c13083c7075e08fc1488809107e211425cccc11069115e4a6894b082624ca130c40b078e0ebc22b8291047e098411384b884c322dc13088ac8973321c50d81c71275115e11f829106ea235c68489c6875f0f1c16a83ae878f102c22b824707f209ec39b82f3066109ee058838308b612e413d8431078e0d4a22bc5110a3e0a4425b822708ae286c275854f19de0dd449d451f88d6144631c88ae890f08b458a8487192512de319882488d70a44275854f044e2e040bd817d0382106c54984930592135222bca1b13ce115c4b3436786ce253222ac0290b390a460f7845509de166c20582f3117a1cdc148831711ee2b3c4bf429181620e0c148445592de037e4bf81471979012606f82d5004e012400a44358c6224ca180c4250601109e16c8602872b108c67a41fb872a07ea01ac14f006905160a28510876308e449343af88c217d21d5c20d10e90dc61d4843486cf10144e6433d839e345a167c947096e252a148c28f076212e413d8352851f102c198873684c322ec45c880304ce0c8425b425786a206820ffc0b303fd08e6202897a83ff0ec41b34131862e04c205ecd3b034102ee05e8a8d069202ec51741f58b1227ec28f83aa83a30dec1138c8115f202fc58d4181966e06e20a0c5b90f2103f605380fd05920504303807082ff0ef40cd8b7482cb149403c40a58ad22cba02dc1ad046d00d6052802300b600d443f85250c4a02cc446405d8812100a01ac0a50046017401a805b0026059431280af10a221fc1138379051e1014447855518850596011852510fd029602e803500b6004c0b280a50c4a02cc0bf84eb0ade315c6638b9d0b4105fe02d803500ba0594052865b0c490296052807902fd02961ee80a482ff1ddc275856f09de163462c8227190e2e040c0817f0ef221fc4c9820d063a01044f681d103fe2b4c2c2833d07b20dc4130858082cb017401a805b02ca18940578375087e235a0b2c3a508aa01e44cb405d80ba008c33940b7911a083414e89c080bb016c02e8625015e02cc009863d02ca155405b838715c902de46680b71901059600981650cc6102c0fa8405199e23520facc81041a182444741658bc2263202ec03500b601740b283dd03ea008c62d887f1912223a0fac1f503de0f7409581c9135507d60f7898c82cb18f402d803500ba26440b28023003a26a462d87b5191232644de4165880a26a420589bf084e13ac2ae899119b210144f5829080bb017400e8525131a102c235874080bb19a43334035859e016c0098555006a059400881f5002615544d980b100b905960088165002207d631280b3136505960b280b103ea2dac597889d0c1e15ba0fac8811196008c2ee416593be2dac4cf405d9342278464488dc806b004402d8035002615544c789b5039226e41bb822902f613942a6825d0b86333a01ac013006a269a02dc05d00b618f40b28b7506b62d741b583bd05b2014c2c3819b002e07d410684e300020dd45388517019a235c08e8227168a13da0fac8511702321c08b817d0b06041a0b2c63d00ba016c5ba835b02ca30ac0fa8239041a095c19f864284af101429688d4847330ac3c781830b7507d66158345019e07d42c98641135d05965ba83bd05b205942c3819b002e22242ee88cc83370f3c12b416599320eba02dc05b0046008400b863d00ba014c615866d0f91001e09b800680b708e433081830cde08340308229132e016c27585450ade066c0b2466f86ea224a330c78f041a190e14e87ba8bc3102c2028567132916ee275854f0922224a2a8c229137112fe16a8014887f089c2718c8113de0c160ac8178851f0c740e48a088473190c31e805d04720a3c18284e306ea10143fa85e113fe0fdc21f89c70cc2272a182c0530cde1f9a160c25d161d0a3e14789910cea2232147c63d09de13ac27485ab0a9e157428c828f035a16ec0d0815903fa05e2147c87f058208341a48bc501960dac46480ef047908e6182863d00ba00443388551041a320420282390bc212fc4ff80a7119a26b41478661065908e63f582390fe515462a8863c8ce319c43398675841a16ee0d685ba8ce7222416a840b080a159c4484671931a21fc1068c0b06d6265c11482c11519190e008805d131e18f432180530fda19be012866d814e049c63c4643835a222c10685bb89d62bdc2a2804302e605921f2c1c1025a0f922a8c889097e1f2223bc47708350b3e008805080bb0b3c615863d059e0084011805d18920b642dc87c885230a444e843b38c86))))) (q (q (q (ReplayFast.packedGroup 6 0xb540fc823f0ba207bc12789cf08aa0ea42058b5715a5093e0ff81a7015a07bc006805107062b942058737062e12d4516856f14062b3c4e48b6b133108fe0ff81ef00a218941b3840b075209a439b831705f6165c50785fd09c228b42508471139502b6006805107060b5409b80530a3a08f455f824f04660b2c15b82af01162e0c056421f84ce28420ffc1a703de0034028838315ca25fc4bc897d08161cdc18b827d0b3223da0fcc23f00a1069e2dd805081cf26e426689b481bf251c4998b6b1295031e08f80c680a30034028832b03de023e5d4830b03f1014602888d700a2037c0068227132e07bc0478587002e069a047c28f138d014606f822900a2023c0f780e70392234a073cb9911b1023e464805181be08a40068051011e161c00b80e7034f331c174408f80a2037c0f78229096a13945d181c906a60a9a028c0df0452023c028800d0b0e005c0ff81a681cf0034029837080a307bc028899281bf25f445e800d12de07bc0738587002e037a107c20f041a18e2073c96f03de134c115823501ce087c1d5875a811f00341938c0705ca0fe404743ab92f2132c4bf437196ba2dd41b8836b079e097427b8b59025a2c4a1b8c0b3077a2dd41e7811885d332f44e442a7928e244c1328cd91432069400b8cd480a30144481428f99123304491424789962eda0c6c18d1a39069e4ca8b4b10fd03e62128c0680a3040425a899906e2263a006c28f01f2069c058838300a2102c0248247183a00345f38b7702dd0a3e174828f01f20a5c1d5881b05d20a3c1d5880101f22054153881f1982205a174c28f01f20a5c08086028523132c0a1428f85d20a3c14880f9075e069c2ed88f6834f0eec02b89f9034d0ba6147829101f20a5c07b8101096a11ac25c82e909ba25f2174cd2912fe0ba44bc44b992de28ec4cb446b917a232469488d6875f0eac454428f85220a3c4cb897d094a273a147c0f9052e0eac02882db051d0eae1da80f8851f033c11a813f051d0a4615380f8851f077c07b85f711ee240c147855281f303e4148883a855b09a466d429181f207bc2fa89b91376104c4c7428f8522331a028c28f052e03e44a180f9051e0a5c1d78050851f0a3c15680050006005c07c83ab12b2259c2358247116d11ae07c8959176225a416d86150c9d0eae147846b080a0eac4e2446b851e03e44da428f8c2e12e414784b7047e11aa25cc617055a001400180cf0c6e2ec425c46378c2e03e441d4617855a185c31b800500062ec44a680170c8624ca31bc0f91285185e15686170c92091c23546178c2e074c1568017190d185e2fa8405075625ea123c003048e0fe41d681a68beb03e44ba4403884a100a1d5c4250c2d0ab631b81ef055a251c1d58821106217d440180b10b6e208c4098b6b105d17d6660882287570eac4a6446b884a185c28843b789da24f2174c3b705d2157a1d5c345124e074c1d580b301623194473846b19a50eae2db89330cb2239a156c63703de0ab41d580b1016627244bc888f1226234c0118cd2875720fc1d585b712250eae4bc89931a52271a156c1ef055a02c41d584b9897221121d5c2ad016202cc0f78345075617d40e9846b1a12316c03588a888d7311c566846a8beb23dc24d806b10e90eae058897f11b222540e98023190d0ab631b82ad075512e641984b910110eae2db8602855b18dc2db86610c6e07bc15684b50bea33142ad8a0f09da0eac10145f5932e0dd44b742ad855a17d424284348cc318dc0f7897f0b6e266448c8d29139d196e011806b841a01aa320c265194918de07c86610c82196c4ac8829125618dc4ae464981f21922330c1ef01f2196c4ac88291256257c33088b30a7618944ae8b6b126d198625289368cb703e423f80f9076625d2324c8cf047e0142321c267194919063f68021128518f64598035118103e60f780f88c730844497420f90be083c43d4633803e223a318c7f5003e224a311c875003e1f8a03bc0771295183e32489328c07210c40c883501ee2c44419419d838e0672148c229052117de0a3812f0e990e3e190838e8beb249c01087e28523005c1488b0086830d0445745e9804622522f0ca790f2d17763de801b1129170e52a87ae8b3b29a43d5450998562cd226fca190523069466a40f98b8603e213dc4df104903e62ce8509009203e2092c1c704ce067207cc50901f209ec09283db0b9a12d42ed84dd132e266411482908bb7246448b84131205168600c87e6824b142407c801704f625fc2a385cd11ee038c4b783a9168607dc5018979159e0c5c09245478a8e1eaa284c5c30b4113760e3826515d2068c110855d09ba14d4096810b0a120ba61ce831705d104862da81210f91170e13d85bb8706302a2d0c0f9002e09ec187853b0c4a16242d08d29129600743dd45a18f5e007449945899606249a13dc27b10121624024827b0b3b131407c45938f8a00643c5458984f603e4419882506a6210a148c3a9145a1394622856f00fa280c567427b84f60a4407c858911ae005c1148cd5034a2c044644589917a09ee148804904f5160e3de80190fed09ee13d829119ae0f6c07c44558f961e1c00f879284f725fc1488049052209ec3dd80f90036224a13dc22b04f61eac07c801b0b06115442c458381f2151e00c87e2852303e4148846a8a3f08a40ad81630bb61242235c8af0046) (ReplayFast.packedGroup 6 0x9a41d38ad9064a08121cdc37b18d90c96192810a858b0a5c16d419f812a05d40cf807f03520b121ccc01d0f610e5e1b08398870727b44c9436780421fda199c00d13190cc60178952822304dc0884327874a00c41ad8a5d06960c1c2d28ca714d90c46015896084bf0ea4650830704bd0b6e01589468583318c17c4291896a189c43f425f800a002c13584f5180204220e9c02f12a1073e13389c8836703c43a54047814e009402341ab841a13820d3c37f083e1452015c4390055025e2e285bc8057048c17f8097047e0ccc0154099874a0c4204bc1ab05fe00ac0e989330a12025c3cc87890ca21e9204bc4eb09c615742eb850501320c840e78ca51632020c0ba825f012d026621181a6812f026404b832117ca06cc29c845883a700ac19989428357074c17f802b05820a444728367124a00440d58936852300ac17f82c103a60a44312840b04ca0b5463b84f10ae227ac1018567041d0b06127801112590a465ed894283a700ac17f89330a12014c0808bdb049e074c25f8c5f198e249a0e9c40b17b6250c16a8567124e0724663852915860b042884123805e030e0068940805700ac061894d104a09a449381d302461392061c2ff0186325411f402b8056239a127c24f12ad030e4a68509052101161d38b9f039e15742ad80450b52283c1a580c309c100ae017802b064e0b6c00b8331061e09f412783a30a7622bc1b38267143e197a1b3c86100361e6a193c2f3047e250216dc94d052324cc65b8926805700bc01582db05ae142409085af05210b6e4a78867047e006c3d0427d90ca006c3cf402b805609f4499402b805624dc16d895e80570bfc19382e5005624cc057838280570bfc02984bf171200aa17fc02f12810b3e5058d3e82872f3c2ba8ad281bf0dfc116856115b501a600c8ad2805f00bc03480b3068a251c4998c6511ce09944a5822b06fe050a034c947128a24cc03483671296037c11582cf11ce09940a1c143073610ec57440df805e317c06f8926859f218c0fa8c2913da0c5c61f894280d300bc034894701620a461c1893280d3251c0178069126503060608adc83ef0dfc1484069928a25341b3894b04ce0a4426584c318bd00be4a38933059e0bfc034802f072e073c23181f716460dac217853704ba1324258439784f618ea0fbc39d077a07dc1328624859f01a418e82ff129a209413382ce870722bc4a68cc1124d0dd600b866b061d0bc6211846305e20d5a17fc02f05b20bfc00b8015009a048217fc069005e0c7430e894d124e048c4fa42cd859a0b6420142db9256072416d417f85b205fa178c3cd08a5066e02a82d9077604dc1cb819b05fd0b6e1338a3b12b901a64a182db07ce048403442db8a1201a2017c02f128d07fe0088942805f2514017831d06ce28cc4a68647146100be49982db005e18940ff892a805f00bc1f388e70fba16d42778641104a01541b382f085b7250c2db801700d3249c00881c9196a2532017c947126600bc18e83670a122aea017c06912860b6c3ce882511ce073c191864104ca33142ab89fb0a0a00ba16dc2d700aa005400b88e709d615744f5892680d3250c03482da86e3099c14842db928a22bc1bc82db187e0c5c614894b045607d443142db928a22bc1bc894d04ce0a444a5406980d20b6a199c011124d0b6e16d837106662dea1b8c02b0b6d09f64a68643104901a613e82d70a3a005c034831715760d9e4a2830d86ee252a034c2d70a3a005c09b80571a4a2e6c0e08069160a2b0a13ec2d704f902f61d28019061a2df450685330aba02f21aac31f05bf071c0ba402f805e0b7a1a9c95f082625720bac01902e90cc619887a6805f00bc0414331803621c2188c11f00890ba613482e88617089c610837903e90bc62128c3285d30e9c29842cb8746330a157c1ad0ad908e62f784e08297052c01c40ad847200d412782f3015a0abc16589cf0746102c66142cb851e08e2157c01d051e1eea153c4f3094108e617980ad0b12102c127800d0472125c6614239881608e2147c51f06e909d622d8a8704e909f6015851c849f00344a2824f003a003405b8976849f0bcc056800d0f6908fe02480ad128602b44dc80ad1116083411f8035137608a45a7856918160bc42f1836b17ee12244da848d045d08fe0568974834f150c25b40e784ce065a056c049015a08fc0738121034e093c2d6894c849f04840d38c0b05ca0dac18b8a3306ea273a0d3c121001a02dc4a240e785aa039c2d781a6815b08fc0248c0b06d6102c00680ad006a0b544a582290ace2524309886281cf039c0248624847f102c07388f712de08fc4be800d12ee0b5443a820d0472125c4bf8267143e080c45e856b0b5e156456287e284730b542b38238847f012449341ff92ba24dc5b58958832f089c26f40e7832e07fc1dc883b1932039a0ffc19712e907e602683c507922fca0f7c4f11919065e1e88049032e326400689bd015a270c17283170b3227020cbc049032e0f4400689c3128a25dc4e0851f0559065e17282f105aa0cc42aa8196834f003420582f108d102b64bb8051806a2512006c05101620e0c00680ad19f20c441fa83cb06a902b605681ef03f2243a056c1a7015907e6006805107062b9407381ef83fe069c05681ef001a01441c18ae503f2245c48c8913045227d448141f9834e02b400680510162)) (q (ReplayFast.packedGroup 6 0x844325400987b6006400481c309d6153c04b83808387023c166806880130f6c00c800902e713ac2b78097139a22540fd8c7e812f13ac2ae814f04ce05cc6288d0b080e08440834009843e13ac2b7822f00d200245a48b43047a102404b81c2847b0b64072851d096a28b448b41c389d615bc27785ab02d2070c09889cd112a24642638b1c826313ac2ae84ef0c02099c1d1813115a901a642287fd00d22102117c4ed05ee26c210fc9b71376222c034c2671a6d014e0a780688013102400484eb0ade13bc2cd8b5b012e119410f80e500a612d4561859f16c9087e275854f09de17ac1138487197a273a072c8d711aa34b44284053800a04dc11e80e5069e0aec15b8052838712042b988d882d3270c4df821f1119025e5d5822f16ee106a00cc019012e117c16a8d26812f00640b485a1029e21fc006899108ce025c0c4cac7052e264c2128c07106a33244cb40978ef226643f38777131e0e8c56a84ef147e0f842d5859b0ae60be41af8309012d05a61ed846702d2053c14b81890fee1fc413381c914761fd20c4c29709d615bc0c482ca82d30f6c0a7806909d615bc233816903120b340e182cb938e104c4e441c3881a070c16542cd89da19444e741c3801a2b940e18cbe85972114165883a838700345728007070d0626275855d0a9e13bc2ec81c9144229bc561843d02f6101c0d781a904ce1e0c0c4416989d615bc00689c304ce28b44e0405d88520172082c2d9020902fe2df831a8033006405f81690fcd02fe0b483db16fe16ac275854f017e021e0438996817f2634018835b0006001400480bf0aaa0c1c4c98997008208a421b898f17620d9a0b4c3db09d600c40b4808704c20f2c0e141f987ba271a0e1c1f908b6271a0b4c0bf079600c205fc45f084614ac25e8a6d03f205a4678401980321f9c0a783db00d31fdc3e487630eca099c5618d0b16ca070c0e282090416292a00cc467029e170405f801905d20b6423085b3003213ac2b7898d00d20b344cb84b5145901a64c98779003213bc2c68777131e0edc1c180410b0a01a41ec830905da15f2174c14f08ce16fc277877710fe26344cc877913220ba4481831b131e109402b8634863713bc2d5857315aa0d7c18d83190afd02fe00c80bf029e119c20382d908c216cc275854f02e60e064e489e903f708a44e7417389d615bc277860104ce29d4561849f1a16089411181c30392041c105877d15d502fe00c8381029e119c2e285f3080e0064275856f017e225420988928293223421b8892817f13bc3008149017e13bc2f589c3139e0d7c1bb8229053a091424441498002145c27786010b5605240b989c3086e273a0b9c4eb0ade099c53a8ac3093e10520a5c1fb091102fe275856f000213f41338a751586127c6858225044605cc0e1820b017e052c57544159a16089411181c304162baa1c0c14f08ce171c2bb89a9082a269c20f888906be13ac2b784ef0b5609fc4d88ba3145a2ef456a83e10701105620a89b0883f26a44d385a7136107a600180051761001e16a81e90656001a20ac4eb0ade099c2768ac3145a211c0e081c919da275a178c0b3077a0f741784413845229d2047c329011d0c9619284e886a706541a94321863e0c844d54365844e15220cec19d0b262114146c4e909ce099c50785590bc906760ce82670fee160c14687bc85030e8c13381a10ada15742ad85a90bfa0d2c5de84a1071a0a041b284ba87fb0e8c13382030ada15bc2b58a030ab217ec69e82fb18a2128419b81c30ac50eee0de83ba8473173411c89028777108413a43b7931e0c744c9436793d226421a9c4930835019612e806485cb0e945418b4281a706f466b80d319a90b760da816c858b270467b883c851b14942a0428384ca0672029c0530519017e02f8ca0822302bc088424f801a093a0ffc367129907e62118ce2815318fc05440ad829e02b20cdc0af0335066601281f882470bcc11f405d88c20172082c4610b6500f6412803b82462514493803b12820b6c16a803d0aaa115a075c321038e329466384eb0ca2141c2eb8105088100f601d803d128102061148a17169d00f601e8011047e14244a58651126501fe57985ab18d500f601d8941007a253409181990ae62c7c2d5831709de0b94284403d928600ec16289408077048c4a28927007a01fc040831f00620d6c51883770075020618f894b082a14bc0e3893e80ff07fc01e8353005e01fc189828280ff00bc03f84ef07760edc4b6407f929a252c2098434807b048c4a28927007a0c7c4a483fd129500f60ff841e8077114c017403986d6088400084fd09ce295c04a803905ba00f401d817301de03ac03f40398442006400084fd012a05d40408173025a33cc01c43fd84520ff220fc41f005e0b5c09184650b65107e0918945083e252a229c2f712790d4e1a989368247048c499405d85b20172091c12305b2114c23185b288a7249c4a68413129510be45a800d1161107e4a684151285100e16c85b287f3069463843d184ca02f21cbc211072d07860f08842877716342f583ba8793178c30c43c588c20b320a1c31f02850eee1bb8c1f0c32133a17ac31f15a901961ce80010a02138c282809502ea01fc17a812d00ca047408a43258a66283c192415f8aba15bc101815f03410ee613383af89d62d942b7898487570e7426c4325944a) (ReplayFast.packedGroup 6 0xe40038041084612f401881bd03d501a60148193036a03940b8818f042d01060038ce9000e00a402080ab131901060038ce900d2001c0438041133201a4003808700821ddc4c88779003600e4233814f017d010600d80290081021e3d78059029e1ef43da8cbb07f901a6003802900d2025408a801b012e021a034c02901ce006c0208068812f0a3404b41158f161ef409287ae81cf1ef43ca80e70f5d044618f858d0b36146c2e4407f87b608fc03f4039807203ae0a68006812b0b6404a4039800e2f4c1f88207007206542e1864a81a7246429d88d881571ec464e89b08073001c014803917a60fc40de82071aa6094410d829301a6065407580ab00ca013c48740d397a60fc4128821b05120a4c10381bd0052013408380eb19ae233c0888065121d025605885d08073025400383f1032a2f4c1f882510436081c01480391832013c0698283098a0192069c5e10a8a206201cc02917a6081c1f8825104360a240de8293009a01cc183811501a6044401c4115968601945018c0f07ad00e62f0803881a700a40694107809a30da04ac09519d2001a04ac007012a2f4c1f881bd084603fc128821b08220a542194095800e0fc40be83bb012a223c0e48a6f0a96156462885dd082d025604a801b02e502560148095156e099c3de40ff88462d7a075ca670f65039601482dc81af0e940854099884a301c41f40978a8a211204ac3bb0f6d020e1838d3c81030b4c0db818c80cf00a40ca806680ff1fac00f8888800f001c03f8c4d0fcd01fe0038001004e021a034cb491191014e11383790175001e000802717e233ec0d28207000e014c3f881c901021fd2029c2370ada0974029822716920a14319405380a6007c08380810c61014e2a284eb04c2244c41f8bd111a5001e000819519f6001c029406584ca342a003c477000d015e01380570519014e00080531896015e0ca84ac80a70004013804189d60a342a7856f1446273a004cd0b0bbe2d92003c027032a33ec5df821b04aa106a000c0010f5e00240008007001a0f6c3c287b1008200140f487b30c760f743db4007801200041ed87850f6a001c020c78f1a3213ac4f7856f14461eea003c7850f1e0f6c02087b1000e1ecc14b87b70f760724663865116d61e543c580530f2d001e1ed878f0f0a01043d880070f6e072466380eb0f2a1e2c02980990f2d014e3dd822903f62ba2003c78f07b617543dc87bb04220d8432881d118221e2c3ca80070f2d010600184ef00821ecc21583ef0f750106275855d1a3227bc277858d0ebe1d8402987b7008228844f689e9061206bc0d4836d06e60894111858080a713ac2b784ef0bd616ac3af849508721eec114829d06ee1244516848b02f6082c10481e504c60f8c10a40098002002200cc2b5023100261ed87af0f7a099c275856f145a1eea000c0090002006402985a10311014e14b800d07b603e407b84eb09c6321c2a7855d0a0a05dc0bd8187045208940298843058a1fd4449877f0f020e5c2a081af033d002600080190012168404b400987b613ac2b7800900ae014c2a287fd1a5a210a02bc4eb0a9e0034162805300ae08441178d0b04ba0252029c8410ca2272a01cc859045e2452004c3db09d615bc00489b71116154463f4009801a00241ed84eb0ade014c211855d09de102c63b8cc3073a00e4275854f00ca041c586889280cb13ac2b7854f00ca08a463f80ff02f5019648b80831395014e4df888d1a5a270201cc32b1752181c13a4009801a0f6c275821f0aba15bc0b4805308160024034819d09da071c32a8a470a52019448c4009801a13ac2b78169043e330c00684eb0ade05a427785ab043e0e741d188ed112a273458e8c9f0105000600c800907b600e406b84eb0ade070c000823d022a084402bc7fd0ca2224a000c40f00ae30fc1df807f062e00043e482df0ff90006275856f18fe08441138d0b04ba000462e86571079035e1ed809701ca222406b885919b2224a06bc40f01ae30fc1df888d020e0c5c5608ac3160e2142072c0e5045e08f208acd0b053a099448b40e580aa103c06b83bf00fe020e10884eb1902342c12e8a8111a6234404a826080ff103c21587f3135a26fc5bf83ef139500e61ed80e509d615bc03f898f10fe26544c687e7106a084463f8bcf190200e4464407f89c61414275856f010604541088c1318fe320403f890f0fae22a4486881900722f3a08ac88b0f9222241aa87fc80ff108c271850501060844685825d0002052423183bd098212ba000c211053a138c28280010a2e01fc1b0839d185e033408e8115025a210c0e38d39053d0526592883d0fde05d41a189b2812b001400180010a2e01fc1b083aa81071fcc42089b7135a02540e3831f0105039607283db012d03961ed84eb0a9e15bc072814b029208bc5a18858829700140a5823d045e222c44488590c7633640fc423d922a33644e5414b829608bc44587c9111a0f4442c422f89d615bc1088c13053a245a0a5c7f3136e26fc1e889148293288c4e540e581ca05fc1c48b5c81cb0f6c27785ab01ca22444448893029211d414e40e587b613ac2b7814f045e052c1088c8101c908be1ed814f0296084468581fb84ba2f420a5c4ef0bd616ac4d689bf0b8a17cc4e58229053a0ddc0a584368387265443f8c7f0452265a004c0090b42006404bc99510fe))) (q (q (ReplayFast.packedGroup 6 0x2d940d28086811725d41de8177073a011c4b7807f92ee0d2c2d285590b2a0bec17c8317063a0c1c3328978803f007c43a4047811225cc00682d50116159c4bd8177076a08fc03f897710ea1eac108833f117a02bc0c4836b008d022e2058972811325cc63d8975015a022449382d5030d02264b98c7b047e0034057897710ea1eac45e8b3b12f9020e21184bd084e2f8423984d7062a03aa03ac62710f901ce07880c9164101be4938d2f0fc501b61fc8bf0801f003c2d74059832a2d9a023c4e90a322bdc5d980ca804b16e4007cce900da065c21c808305b20b5402c802d00de01d40538a07001e22f41c5823501aa1c04363862d0676027c2868611004a1c7422380a30e2d0096154822b09a1003e0cb806d00de281c0ec81d7014e020c16c83ff07f60b5c1fb80251736011c07d82d30496003c2258aaf085a01cc0e3857903321c2425588fa801f01bc0cb806d140e07640eb804701f60b4c125800f014e02345cd808307f600945fe80a1092604a45f68d03020d01be0368197001e0fec1fb802500de11740f6844e80df01bc036819707f60fdc044844f057e076a044c45b032d01be041806d032e0fec1fb845108960b1c0f8839103b60ac416482d905aa0864037838b01aa1b1c36d81fd0d7101be15e80e880db06ec044806d013a067c041800f07f60094053808b0276066403784d50142124c2fc8d03177609c2050c2d900e604d42bc821d01d901be044806d00de065c0cc82d505b20e140cf800f014e022c09d80e100ea027421c808307f60fdc012844d155e01cc09a8579026e1a9c382862b0e261b141ec81e709060752044c2d707ee01b4173819f032e10e404182d905aa0164016838b046a035435480a100ea029c04440a185aa0b6406a838b117a20cc097813f0cf5027616b83f700da0b9c0cf808305b20b54164809d117a1264419813d016d027607d806f808e06ea036c2d505ae06dc036819f032e10e4041800f00b200b40dd807501162bc409c806f0462022616c82d50716035431686c703ce027415285650a1901be1ff81b503860224657816880db004c036800f00de049c08c4089836a070c0a5406f833206ea036c2d505ae06dc0cf8025032e01b40938013001e0744089406d82020b5400783fb05ae0fdc02c80890566043c086861f00da01bc329828b04e60cbc03a81dd089a1aac25380a1050e1ab20eec3ff07f62f3421684aa83a30b54007806f01160bf20cfc2d505ae067c0dbc0a7065d067e0cb8449001e0fec012831500de0f54218419785aa0b5c1968083032e003c01280a7140e023415e81ed03b9065e0ef82d505ae0cd4419897501ee0c84351416985b20b540b4414b85b20ffc16a847d029504de16c857906d21c22076c20f0d6d02de097838b05b20b5406a867a8107020c05381b705b20b5402380fb016e03a409b838501da0b6416a82d71286269c4d989b9006a0ddc1e088ed0e2903b616c813705ae0fdc173801301da2ff41e088ed0e2a1c94365848300ee270419289ce81db0b6416a8495006a0494073894b128a09941d28a2881d30b6400982d5070a03b2023c0a70026011c12480e903a202de0cf8232810700f416b808308fe0eca041c03d031a0b5416b80b703c209ec41c8845032e020c41a41e185aa0a3c03b89af05ea273a05bc2d9189202da09ac3ff038e04d2039c2d907fe003c1b483cf07960f340398be308f5074600980fb049a03a20e3c3ff08fa0a5423c41c384b2096c02341b785b20b541c58235036e070c0db82d9046a234416c82d50716071a0dbc8d705b208d416a838b044e06dc36341c7919a0ddc11486c683870b6416a822d0d8e0dfc1bd89a8836f0b6446b89c105aa0de44d740e1814e003c0708498836b094c1288046833f003c15b82b90115067614b823e832f211441f81e11075064e2748a251a2a08ac23a8af6831f20cc0c6c001006a00f20c4c01b0831061e0278a8882ef0d6c018857882e70004008416b88c60f341ab416986d2052e1c5857901aa1c120a4c40f12ed05060008227007a0c141004125806a04560008932821300044a640ff835a136a075c3f507e6110a073c001128200d44d840e5803e0022055c14715ed01360538025009a0ea413580aa81a7103466140d182821ffa060c377086e034451883c90b4502fe24281548157090408e8109093a14cc0d285970581020e56a84ef09d60c5c2cd855d0106199204bc0010c49015602a83ad0601025620182fe800303ac00040418652191201cc7bd0f2a1edc66087ae800f0e9c29a85a901820422000c001111600e40038bd300820004103800d05aa102c2b38059029e21fc44a83fd1119010601c8007037a123c0204087879629b2020c0870002001c01480590081021e00381bd07e200e404380ff08220e52043c001000e021c444404190fe2254020888c810f21fc01c846105b20d14014889504ce065c62d85d10ffa0f1c08840418072119c0a783fd0bbe0a02000c041000206f4014816a808326e40008bd3040e010416a80390816159c11f809519ae021c014814f012e266411c88c8812f01641fe806501a5021e000804105aa00e42058567047e006c043409580520b5401c840b0ace00341eb8991051a270a000c041047e0002043c00d00521ebc3da80e70b9a0b943cb4041800e00a40de816b1372) (ReplayFast.packedGroup 6 0xf4a018c001007e00c401780070032089c1bc81f505c60c5c20040318032001c185822706f207d41718339068a033c05a80310726014c0d881010c0a01042b4856f05de29c44f785a90b1e0fac0bd834d0a7e0f7c155403f800e089c000841d007d01060038227088900fe003803d12820b6c0ce8ae5167a1e72018c007044e00641bc8bc51472168c2d5831714e227bc2b880dd02f60f940a04019807e00c408a8018807f011400c828f112500c600c8007006202cc006803f0082013442d862919a101360228041807e006400080c3006100fe01f856f009a13aa01fc03101660064000803f00822154597886e809b00640208007044e15a42b589ef0ab205e40be8019000200f401880b3000e033c002800b0a1203f409040418032001c1138041009a018c0dc85690ad627bc2ac817902a630d2031c22702ba055c61a89f102f101360038227187a06040a88b80808300fc01880b310b100fe02280190062000400682ff0166001c204803f19a2189201fc019000e089c0008031016601dc1bf836f014a311a00cc06b0032314c42f803f0b3a0224439403f97e233ec0d28207046e21ca00cc03100d602cc006803f00320bfc3cc804107ba24c2020c03d11c6001c0678269009a25d4020818b07d21f6a026c269007a0ea429887db009a249200cc0190f5200642ce808900c50066031801912dd018e05988f6803f007c19f403f8036001c018806b0166001449388f70eea1dcc01f87e300c601c40b6809302fa13fa038c005001601c2031c1a5187a25ba01fc01b000e00c40358081000a031c08f84e7040e0844104820b00e6140c0b8816f12f60d6c0d2817d08c2059c031803f08fa0a6404d82ed03e60d8c14d8aeb0b6102060068877001a24a4059800d11f225c4132800516862d9c55a81950f5901ae01880b300d6011442b406b81420114439405182c22862018c031010e020400380cf016a21a414788a28063014400380cf016a0204043822700620c444b2806b040a15a44f785e3090e258a043c08110f201444964081800225da035c2671271019600d822715f606cc5d18b8106fa04cc1508185017101160288045041a02cc01188f700ca25ba028c20d0046001c6588af6808b08340118c81000f001c022800118ca316c62b8081016200d432d89c2808b001c04080b112ed0066132800500b1001e003808100320144000823f0a1202bc312804505b6250c2048cdc808b02bc0008625047e02b40224051810202bc00c8173096a0004003829705b601444818859188e08340aa82af10322e243eb405180320004003829705b601ac05f8051013101ae00081730c1e2664156899680a3020400c8001000e0a5c16d8173015e12d45b589eb0ab6283c101820d112501166158035111601ac4dd401992de022c493808110ea02bc47b8007010e006414b840900a100660028b430a6a09944bc804512ea0e9451587e3003225f2022c9790816004c07c8833008a0b0c4bf80c512f5022e0408875015e23dc003820d12de099402d823704061f8c0d2856b0ae215640d1840b04ee31dc07b8b8912e9001e045800712dd027e3b38212811702040038115006a02bc148400781160204057809f11ee022c04f80070143053c24d887504ca143a003c08b013e0284493808b013e020405788f7013e001c005842b000a2d0c326897c8147298c1014007813e21d404f897f000a2d0c132800709d5028604580a10116027c4ba8081015e23dc04f800504ca0e945a18c8f0a6a13ac43a8c6106950286493809f8002020405786210002027c431803500f213e444a409f84ca0004313803d005e027c2548942813f00041328627074a0276514894a811b00044b9408b810202bc486888912e600040738941035618a459b4089800a17c2043c00503dd02060408083800222f2040c8af117a0a3c46b407f815a0a3c46d403f961600fa00cc07f12fe0bcc1a28177003101fe4b78ad112e60b541d2826b067a091c41985ff0c02174429a8a0309e2097a028cc7712e900664ba8bd3003225bc1038c1111ed00a60a6800112e62f4c103897d001a25dc4b780290eea25d404488f704ca2d0c10183a5182214d4501856b02160bec50f82f906ba15642bd81a2808f0b2416881db17f1007e23a801b0155004600880190062011c63d897d06ee1f8c1a28177003e2c6a023c011008d00c6008814900310046018800100220f740284011800200d40088031049e0bc40e9403180d200d40008011092a250c3ce812301ce00bc2048031129501a601a80011296000401a8495084600b403480e7005e1024018c22906ee03041b7835b0ad200c45a78475129101a60008011006a250c0c68543081625244a58509000213ac661856f073a064c5168b07115d00664ba804712de00641ce83bd02ee01fa00cc08700d22f8400c849b19d21672034c08704da09bc0348019093616740de8191010101a64ba808704ba022c45e826f008e00c41ad808312ee300c034849a811725bc023800f0b3a13bc00c8b651586166c0d281c114da0c1c57a8d41062e290441940878fc6007c045896f010e006643a897b0422011c21184ef09d2342c57b85ab0a320974110808d16ea05dc4bb8c2f019a0d24077811d06d6006460188bc803302bc00c408d86d2118c059816b095d021e0188be104ba)) (q (ReplayFast.packedGroup 6 0x125400082d9008a01342a38030800b0064199800b000e004c00c8089000a022c668800d078a2432002c005008d006600980070016007c000804f003210941898b9102e6089c01c8999096a2d8c4224039887e038c0ad8364803f001c009800b009e05cc0128303003e00e200cc0190079013e0288001009e10fc0b1816107da10d2027c1730002013a028c00102e607fc21f804f807a023c0174013800e004c027896f00a225fc20788f704ca01ba028c26700dd013e4b7800b0102001c027805112f2099c0fb897c80a30bcc026897f1066103c47b8c4112f1013e009800b05b2013c4bf8463081233f2027c267028e29d42b7802389d6005c02c85468027004c01280070016008c01e896f093630144bf82670c2a01d2011c14d000d004e003814d000e30144bf8013007a14244b7852310e9004e003808100260066181802e8027004c003801d080a25bc4bd8079078a23da009c007029a30144bf87a904ce1e64313878c800f004c003808080270064003800b044e013c0098005001a32f40734005806a003416c801d0046001425288988097003413f80928027013c0008007001a00f40128013001a000400380190016089c2758cc7197a15bc0258c7f10c9013e005822700020064003800d008e13ac663856f14ea012c63f8b9d10c9012e000800d009600d44aa81050661012e00689dd020a2762023c001001a02a200cc333000f001c4b7800b000e0064082812513260edc4cc80df132d006607a8114800f001c005801900960004023802f07ba25340008047005e1024113826714ea13941b285690ade15ac0e0817d13f6178c5018559034e095c4ae4047844e011c01a841d013d012e0008105005e00d400582270072011c21f804b004a07fa025c1050016012c01a85e8809700d40aa8cc71095011e13380511979006600c800707621eac019c05719f62fc44bf8207034a004411b88f680371014023802e803325d4003800b08c20414019846112ea25e43d5831d0c46009441980f700f60e3c28584f111ee02146628c51009e25fc12e812d077a0062003c00b000e006c082801f14d21184019c03112f1007e000860b005d006e003800b003600044bd803310e6084400f40338016001c00d800112f600cc5348047800200844bf807112f100ce000897b005a0f744bf802100020eec2a3402184ce000469b887480370ec4113860b022a006c29e860b022a00bc11383dd013e2e6453a8267038215bc50c8a0306a1006e305803b0ee21dbc436822700362bdc6688064800f002c0038975044e00840198183080a018444f403392b6219c00d8c828043002c082898f013233044da400b80fe233c45e80010a220284005805d119222f4000802f068201e4053400b80fe002c46988cf0042009c025805d06a60f74023402180ba1442005c8c9014210e403f806d010600bc0b0816302b60fb4010800b11bd00860108017009600cc0528c05090a231a026c975009a25fa052c18f102101b605280ab00da000441940ab887200bc45e81551011029621c8025014a009c0178851041a1f4403f805b0a22233c053c3c511510296012807f0096161c3e9890f187a06b4003802e80ff020c46480a5117a22bc03f82d9006a008c20280a708c200c430d40a78a4e2382052c8bd109a00d4429826709f20eba03fc8bd068a000403f842e81430034466409f80022294202887081372d944b74099928600d44dd409392e62d8c41c4091822a2492045c00d0c5d022600080c2810f00940904081801a25ca018c31d15a600c455d407d859e01c44bf403186d60e740184005800a034203dc005022101de002814280e700141ba4071800a18ea035c0050cb9018e00283e680a70014296404d800a11ba025c0050ba5011600285d0808300142e74025800a0092018c00506b1005600280148033001408d4013873209f2005c63d000f00044ba400580160064003800512f2004c1bc896f006200641a28007019e004405a403f806e23da018c97f06e225f2009c00b12fa002c00c801312fe00144bc800706f60dc44b74013801600644b9840b000e004c1d0897d12f6101449380490052151c0c94013801625cc11f89750f56004c003800b003225f40a380ad06f6287c1a685a30b5629c42f185711836036c2448201048603cc236824504f201ec2f64013801600644ba83a5002223da002c00b00320d14003800512e60a5c01884fb00260dec4be4031801600640028973033a167414b80d312e9001600c800b10ea001c00283790062004c4bf896f007e02ec146403f828e001a009c019001621d400380130aaa051c01f4031801600c44b7403f8c2625ea018c00b10ea249c293800b006200de008897e806300641a28ce1000d002e01880370a9e002c018800110c600dc0038019006a15342f38031112a0e6c44940378062001c113803702f6040c005c00b0002218c444888f033a30ac27540378062001c113856f0402000401b81788017001c1138001007e05ec0bc800b0ade080401bc15910c5002e0be81c1000e00641bc8227000a002c2c5852105c230a41f580db05d60c5c096807d01de00dc048804b0f1500fe003801906f2089c2a7854d0b1614842d48a0f05c230a406c83eb178a0d34100839306720f7c23a809e8063001c1138019007e0de4018854f13de) (q (ReplayFast.packedGroup 5 0x7140a280d68033004c01680190812142400881311299006600982f3005e001c11f801904ce099404b802b0f4601a40844019802600bc00382d5007a0bcc11f80730036072400c401b9586004a00cc02f000e0b5401e82f3047e01cc2748a0f145a259a00ac001061d004e009811512dd004e009800a801f3294419400b92de053c0b288f7093613ac005815e801b05840b1856c8017099c01b400792e602344a0800b006a001a005c08d128225cc01a898d04fe002c0128399075d002e000803d01ce005441c40078fd609fc2898888800b001c000800d000a25ca003c005001a26340038005001600344d887eb128225cc07f89ae800f0014005800d128225cc4d78229009600943d882a311110016002800700aa00f4000814d10660004005897f12de1dcc3ba87e304ce008c2ae856f0342068c53a8203034a078c0d781cb040e08ec0b88aeb002e008420340078016003c000897f12de001c082897b0776015c2a38020801f00140488927001600f416c8943129a252c1338229145a32f450c856f002e01cc5018587004a025c02f87dc800b001400782d9080a16cc230828f1395005624284ec801f10144bd846105b216cc002400b801600041ee800d000a25ca005c00b006a1014029897a8017118c0068094800b001c017800b001e00544b787ab000a0074202897b08c225e40188975033601e447b40158016001c0178015000e00bc01a800b0032272430687bc80330b64003800f001601cc1dc802e801f001c017800f006a006441a80f7108a099c51d88428033001c017800b001e02fc00ac7af10fe0a8c4cb400f8016001c017800f106625bc4bc8b0301ee010c32187e3180a25fa007c8330016001c017897512de2c0c03b801b08c225ea005c00b002a001c017800512de25e407b80430fc6018c00789750c4a126c03e401580160014003802f006a03dc00a84b509ca08841148843132e01ac4e34015800e002c017828f000a003c42187f5037e265a005c015000e00bc0058035004a006425a828f1a5e1fd200cc015000e00bc00580350b0e005c1d78609039d00560058007005e004e1478996801725bc0128007005e00143f18875041a0abc02d826711ee05fc4bf4007800a0b640008007004e2fc467d8015034a081c005851d11ee08dc4b7400b97e20694000883312de25e463883470c460bac0334007800225bc000814f05b225e43b987750f56001c4bf8267001601143f1854716fa2b0c6858b650ade00840f181cd035e29d4203823b15d5002e000897f12f220cc2ce8642800f00043d5897908c6001c41980f7064605d43f18c0512ea167403b400788c6) (ReplayFast.packedGroup 4 0xc000828f000a004c000800d075d0016009800504ce273a002c003006a0002001c00b0003005400280130002000c0a6897517a6081c3ba8977002e080c051856f0ad614d450185a9000e004447b8009064e00a44bd4007800a25d44bf84fb000d00261d28b950b96042c66f8c0f18aa0e342bd40038002000c00488750026009c00080e50fc5000e0008017000500260008016800f001400989770ab216542fd81a1034634f417d84a309420694183843b0966339c4bc40038002151c04d80010fc6000c2a387ab000a004c4ba877312ee2df405e856f0bfe23dc5618d0b040a00444bf84fb054e169a001c005002600043f187750ee625dc2128017001e001c00c85470f562df400484ef15862d94685856f000634cc0d781a9040a0fbc152823b17dd006600980010065003e0008017084a004c000829712f201246038547001d005e009826704ca00fa00ac927000a2514009803d002a250c0b9894d04ce109400b82970786251c4a5839d0392157a00bc015128600f425482fe802b0054179879d047e001c00b830d0eda1dac51f8abb1636045c1cf83190726164200bc0150f3a021c01e4015802600ec01e802d0032025c13283a50eda006c00b801500820274003401b802609942748cd1141a32e45ff8bfb025614cc19b838d07c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19356 : (runProg 6 (evenMask 217) (s19356,get4 s19356 0) p19356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h34 h50 h67 h74 h83 h85 h89 h98 h110 h111 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s19356 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z7053,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u113 Z2519 113),Z3872⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z7230 u74 74) u85 85),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u32 Z1532 32),Z3006,Z4254⟩,⟨⟨Z618,(R Z7422 u83 83),Z618,Z618⟩,Z1920,Z3372,Z4628⟩,⟨⟨Z991,(R Z7598 u83 83),Z991,Z991⟩,Z2214,Z3619,(R (R (R Z6563 u34 34) u98 98) u123 123)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7082 u83 83),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1360,(R u118 (R u113 Z2708 113) 118),Z3998⟩,⟨⟨Z377,(R Z7275 u74 74),Z377,Z377⟩,(R u32 Z1575 32),(R (R Z3130 u53 53) u57 57),Z4370⟩,⟨⟨(R Z694 u46 46),Z7487,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1993,Z3428,Z4702⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7665 u85 85) u123 123),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2307,Z3677,Z6798⟩⟩,⟨⟨⟨Z180,(R (R Z7134 u34 34) u98 98),Z180,Z180⟩,(R u32 Z1424 32),(R (R Z2813 u51 51) u53 53),Z4082⟩,⟨⟨Z477,(R Z7324 u83 83),Z477,Z477⟩,(R u96 Z1608 96),(R u118 (R u110 Z3192 110) 118),Z4462⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z7522 u34 34) u98 98),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u48 Z2048 48),Z3465,Z4971⟩,⟨⟨Z1148,(R (R (R Z7752 u34 34) u98 98) u123 123),Z1148,Z1148⟩,(R Z2347 u111 111),Z3761,Z6887⟩⟩,⟨⟨⟨Z267,(R (R Z7203 u74 74) u85 85),Z267,Z267⟩,(R u25 Z1472 25),(R u113 Z2927 113),Z4158⟩,⟨⟨Z544,Z7396,Z544,Z544⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3317,Z4546⟩,⟨⟨(R u50 Z902 50),Z7548,(R u50 Z902 50),(R u50 Z902 50)⟩,Z2146,Z3528,(R (R Z5991 u34 34) u98 98)⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z7813 u123 123),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u48 Z2406 48),Z3831,Z6956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7058 u34 34) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u25 Z1310 25),(R u116 (R u113 Z2602 113) 116),Z3876⟩,⟨⟨Z335,(R (R (R Z7248 u34 34) u74 74) u98 98),Z335,Z335⟩,(R u96 Z1546 96),(R (R Z3023 u51 51) u57 57),Z4276⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7431 u85 85),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1928,Z3388,Z4656⟩,⟨⟨(R Z1011 u52 52),(R (R Z7616 u83 83) u123 123),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R (R (R Z2240 u108 108) u111 111) u123 123),Z3647,Z6734⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7087,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u25 Z1375 25),(R u113 Z2719 113),Z4012⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z7297 u34 34) u98 98),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u32 Z1579 32),Z3143,Z4400⟩,⟨⟨(R u110 Z717 110),(R Z7492 u83 83),(R u110 Z717 110),(R u110 Z717 110)⟩,Z2019,Z3434,Z4730⟩,⟨⟨Z1098,(R (R Z7734 u34 34) u98 98),Z1098,Z1098⟩,Z2315,Z3704,(R (R Z6806 u83 83) u85 85)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z7155,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1432 32),Z2823,Z4110⟩,⟨⟨(R Z481 u9 9),(R (R (R Z7333 u34 34) u85 85) u98 98),(R Z481 u9 9),(R Z481 u9 9)⟩,(R u96 Z1644 96),Z3211,Z4494⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7528 u34 34) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3500,Z5001⟩,⟨⟨Z1161,(R (R Z7765 u34 34) u98 98),Z1161,Z1161⟩,(R u112 (R u110 Z2378 110) 112),Z3778,(R (R (R Z6907 u34 34) u74 74) u98 98)⟩⟩,⟨⟨⟨Z284,(R Z7208 u74 74),Z284,Z284⟩,(R u25 Z1485 25),Z2958,Z4178⟩,⟨⟨(R Z562 u67 67),Z7402,(R Z562 u67 67),(R Z562 u67 67)⟩,(R Z1817 u67 67),Z3323,Z4562⟩,⟨⟨Z926,Z7563,Z926,Z926⟩,(R (R (R Z2186 u74 74) u98 98) u108 108),Z3555,(R Z6355 u85 85)⟩,⟨(R u32 Z1218 32),(R u48 Z2410 48),Z3856,(R Z6981 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7067,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u25 Z1317 25),(R u116 Z2661 116),Z3880⟩,⟨⟨(R Z352 u67 67),(R (R (R Z7254 u34 34) u74 74) u98 98),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1556 96),(R Z3078 u52 52),Z4308⟩,⟨⟨Z665,(R (R Z7446 u34 34) u98 98),Z665,Z665⟩,(R u110 Z1959 110),Z3395,Z4668⟩,⟨⟨Z1029,(R (R (R Z7645 u34 34) u85 85) u98 98),Z1029,Z1029⟩,(R u48 Z2249 48),Z3656,(R Z6755 u74 74)⟩⟩,⟨⟨⟨Z158,Z7094,Z158,Z158⟩,(R (R Z1407 u83 83) u89 89),(R u118 (R Z2781 u114 114) 118),Z4038⟩,⟨⟨(R u65 Z447 65),Z7311,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1600 96),Z3157,Z4430⟩,⟨⟨Z747,(R Z7500 u83 83),Z747,Z747⟩,(R (R Z2027 u104 104) u111 111),Z3445,Z4743⟩,⟨⟨Z1107,(R (R Z7740 u34 34) u98 98),Z1107,Z1107⟩,(R u110 Z2328 110),Z3715,(R (R Z6839 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z7178 u34 34) u74 74) u98 98),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1450 96),Z2839,Z4130⟩,⟨⟨Z518,(R (R Z7355 u34 34) u98 98),Z518,Z518⟩,(R u96 Z1652 96),Z3236,Z4516⟩,⟨⟨Z894,Z7532,Z894,Z894⟩,Z2128,Z3506,Z5250⟩,⟨⟨Z1166,Z7778,Z1166,Z1166⟩,(R u112 (R u110 Z2388 110) 112),Z3820,(R (R Z6922 u34 34) u98 98)⟩⟩,⟨⟨⟨Z296,(R Z7214 u74 74),Z296,Z296⟩,(R (R Z1513 u85 85) u89 89),(R u50 Z2964 50),Z4192⟩,⟨⟨Z567,Z7408,Z567,Z567⟩,(R u116 Z1854 116),Z3328,Z4582⟩,⟨⟨(R Z934 u114 114),(R (R Z7569 u83 83) u85 85),(R Z934 u114 114),(R Z934 u114 114)⟩,Z2198,Z3561,Z6391⟩,⟨(R u96 Z1236 96),(R u48 (R Z2471 u46 46) 48),Z3861,(R (R Z6997 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7072 u34 34) u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1354 u74 74) u89 89),(R u116 (R Z2675 u114 114) 116),Z3980⟩,⟨⟨Z360,(R Z7264 u74 74),Z360,Z360⟩,(R u96 Z1560 96),Z3109,Z4346⟩,⟨⟨Z669,(R (R Z7452 u34 34) u98 98),Z669,Z669⟩,Z1978,Z3417,Z4686⟩,⟨⟨(R Z1036 u83 83),(R (R (R Z7651 u34 34) u85 85) u98 98),(R Z1036 u83 83),(R Z1036 u83 83)⟩,(R u48 Z2260 48),Z3668,(R Z6793 u83 83)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z7128 u34 34) u98 98),(R Z162 u3 3),(R Z162 u3 3)⟩,Z1413,Z2787,Z4062⟩,⟨⟨Z472,(R Z7318 u123 123),Z472,Z472⟩,(R u96 Z1604 96),(R (R Z3182 u46 46) u54 54),Z4448⟩,⟨⟨Z764,(R Z7505 u85 85),Z764,Z764⟩,(R u48 Z2035 48),Z3452,Z4927⟩,⟨⟨Z1138,(R (R (R Z7746 u34 34) u98 98) u123 123),Z1138,Z1138⟩,Z2338,Z3756,(R (R Z6845 u34 34) u98 98)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7192 u34 34) u74 74) u98 98),Z247,Z247⟩,(R u96 Z1457 96),(R (R Z2866 u52 52) u54 54),Z4148⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7361 u34 34) u98 98),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R u113 (R u65 Z1705 65) 113),(R u48 (R u32 Z3274 32) 48),Z4530⟩,⟨⟨(R u50 Z898 50),Z7542,(R u50 Z898 50),(R u50 Z898 50)⟩,Z2135,Z3521,Z5658⟩,⟨⟨Z1194,Z7793,Z1194,Z1194⟩,(R u48 Z2402 48),Z3825,Z6945⟩⟩,⟨⟨⟨Z309,(R (R Z7220 u74 74) u83 83),Z309,Z309⟩,(R u32 Z1520 32),(R Z2993 u114 114),Z4224⟩,⟨⟨Z591,(R Z7414 u83 83),Z591,Z591⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3337,Z4602⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z7593 u34 34) u83 83) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2204,Z3614,(R (R (R Z6455 u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1245 96),(R u113 Z2515 113),Z3868,(R Z7039 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7054,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u113 Z2521 113) u114 114),Z3873⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z7234 u74 74) u85 85),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u32 Z1533 32),Z3018,Z4260⟩,⟨⟨Z621,(R (R (R Z7424 u34 34) u85 85) u98 98),Z621,Z621⟩,Z1922,Z3375,Z4642⟩,⟨⟨Z992,(R (R Z7603 u83 83) u123 123),Z992,Z992⟩,Z2230,Z3620,(R (R Z6565 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7083 u85 85),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u25 Z1362 25),(R u118 (R u113 Z2712 113) 118),Z4004⟩,⟨⟨Z378,(R (R Z7276 u74 74) u123 123),Z378,Z378⟩,(R u32 Z1576 32),(R (R Z3131 u53 53) u57 57),Z4392⟩,⟨⟨(R Z695 u46 46),(R Z7488 u123 123),(R Z695 u46 46),(R Z695 u46 46)⟩,Z1996,Z3430,Z4706⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7672 u85 85),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2312,Z3699,Z6802⟩⟩,⟨⟨⟨Z184,(R (R (R Z7135 u34 34) u98 98) u123 123),Z184,Z184⟩,(R u32 Z1425 32),Z2818,Z4084⟩,⟨⟨Z478,(R Z7325 u83 83),Z478,Z478⟩,(R u32 Z1640 32),(R u118 (R u110 Z3201 110) 118),Z4476⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7523 u34 34) u98 98),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u48 Z2050 48),Z3467,Z4992⟩,⟨⟨Z1149,(R (R Z7753 u34 34) u98 98),Z1149,Z1149⟩,(R u112 (R u110 Z2375 110) 112),Z3763,(R Z6889 u85 85)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R Z7205 u34 34) u74 74) u98 98),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u25 Z1477 25),(R u113 Z2936 113),Z4162⟩,⟨⟨Z545,(R Z7398 u83 83),Z545,Z545⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3319,Z4548⟩,⟨⟨(R u50 Z903 50),(R Z7550 u123 123),(R u50 Z903 50),(R u50 Z903 50)⟩,(R (R Z2157 u34 34) u46 46),Z3533,(R (R Z6061 u34 34) u98 98)⟩,⟨⟨(R u32 Z1203 32),Z7827,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2407 48),Z3852,(R (R (R Z6961 u34 34) u83 83) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7059,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u25 Z1313 25),(R u116 (R u113 Z2604 113) 116),Z3877⟩,⟨⟨(R Z347 u67 67),(R (R (R Z7249 u34 34) u74 74) u98 98),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1547 96),(R (R Z3025 u51 51) u57 57),Z4286⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7433 u85 85),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R Z1948 u46 46) u54 54),Z3390,Z4658⟩,⟨⟨(R Z1015 u52 52),(R Z7617 u83 83),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R (R Z2241 u111 111) u123 123),Z3649,(R (R Z6738 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z7091,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,(R u25 Z1376 25),(R u113 Z2724 113),Z4024⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z7306,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u32 Z1580 32),Z3152,Z4408⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z7493 u83 83),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,Z2022,Z3436,Z4732⟩,⟨⟨Z1100,(R (R Z7737 u34 34) u98 98),Z1100,Z1100⟩,(R Z2319 u46 46),Z3706,(R (R (R Z6808 u34 34) u83 83) u98 98)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z7169,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u96 Z1440 96),Z2834,Z4114⟩,⟨⟨(R Z483 u9 9),(R Z7335 u85 85),(R Z483 u9 9),(R Z483 u9 9)⟩,(R u96 Z1645 96),Z3222,Z4496⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7529 u34 34) u98 98) u123 123),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3501,Z5061⟩,⟨⟨Z1162,(R (R (R Z7766 u34 34) u98 98) u123 123),Z1162,Z1162⟩,(R u112 (R u110 Z2385 110) 112),Z3780,(R (R Z6915 u74 74) u123 123)⟩⟩,⟨⟨⟨Z287,(R Z7211 u74 74),Z287,Z287⟩,Z1486,Z2959,Z4182⟩,⟨⟨(R Z563 u67 67),Z7403,(R Z563 u67 67),(R Z563 u67 67)⟩,Z1818,Z3325,Z4564⟩,⟨⟨(R Z931 u114 114),Z7565,(R Z931 u114 114),(R Z931 u114 114)⟩,Z2189,Z3557,(R (R Z6361 u34 34) u98 98)⟩,⟨(R u32 Z1221 32),(R u48 Z2411 48),Z3857,(R (R Z6992 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7068,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1333,(R u116 Z2671 116),Z3881⟩,⟨⟨Z353,(R (R (R (R Z7255 u34 34) u74 74) u98 98) u123 123),Z353,Z353⟩,(R u96 Z1557 96),(R (R (R Z3101 u108 108) u123 123) u128 128),Z4318⟩,⟨⟨Z666,(R (R Z7449 u34 34) u98 98),Z666,Z666⟩,(R u118 Z1960 118),Z3397,Z4672⟩,⟨⟨(R u116 Z1030 116),(R (R (R Z7648 u34 34) u85 85) u98 98),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u48 Z2253 48),Z3663,(R (R Z6762 u74 74) u123 123)⟩⟩,⟨⟨⟨Z159,(R (R (R Z7097 u34 34) u83 83) u98 98),Z159,Z159⟩,(R (R (R Z1408 u83 83) u89 89) u123 123),(R u118 (R Z2782 u114 114) 118),Z4042⟩,⟨⟨(R u65 Z450 65),Z7312,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1601 96),Z3158,Z4434⟩,⟨⟨Z748,(R (R (R Z7502 u34 34) u85 85) u98 98),Z748,Z748⟩,(R (R Z2028 u104 104) u111 111),Z3446,Z4904⟩,⟨⟨(R Z1121 u54 54),(R (R Z7741 u34 34) u98 98),(R Z1121 u54 54),(R Z1121 u54 54)⟩,(R u110 Z2329 110),Z3722,(R (R Z6840 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7187 u74 74),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1451 96),Z2840,Z4136⟩,⟨⟨Z519,(R (R Z7358 u34 34) u98 98),Z519,Z519⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128),Z4520⟩,⟨⟨Z895,Z7535,Z895,Z895⟩,Z2131,Z3512,Z5256⟩,⟨⟨Z1167,Z7779,Z1167,Z1167⟩,(R u112 (R u110 Z2389 110) 112),Z3821,Z6924⟩⟩,⟨⟨⟨Z298,(R (R (R Z7215 u74 74) u83 83) u85 85),Z298,Z298⟩,(R (R Z1514 u85 85) u89 89),Z2965,Z4194⟩,⟨⟨Z574,(R Z7409 u123 123),Z574,Z574⟩,Z1871,Z3331,Z4584⟩,⟨⟨Z941,(R (R (R Z7588 u34 34) u83 83) u98 98),Z941,Z941⟩,Z2200,Z3564,(R (R (R Z6409 u34 34) u83 83) u98 98)⟩,⟨(R u96 Z1238 96),(R u113 Z2511 113),Z3862,(R (R Z6998 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7078,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1356 u74 74) u89 89),(R u116 (R Z2676 u114 114) 116),Z3984⟩,⟨⟨Z365,(R Z7265 u74 74),Z365,Z365⟩,Z1572,Z3115,Z4350⟩,⟨⟨Z670,Z7465,Z670,Z670⟩,Z1988,Z3418,Z4688⟩,⟨⟨Z1044,(R Z7656 u85 85),Z1044,Z1044⟩,(R u48 Z2261 48),Z3670,(R Z6794 u85 85)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z7129 u34 34) u98 98),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u32 Z1414 32),Z2807,Z4070⟩,⟨⟨Z473,Z7319,Z473,Z473⟩,(R u96 Z1605 96),(R (R Z3184 u46 46) u54 54),Z4450⟩,⟨⟨Z767,(R Z7508 u85 85),Z767,Z767⟩,(R u48 Z2039 48),Z3455,Z4929⟩,⟨⟨(R u118 Z1139 118),(R (R Z7747 u34 34) u98 98),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2339,Z3758,(R (R (R Z6846 u34 34) u98 98) u123 123)⟩⟩,⟨⟨⟨Z261,(R Z7193 u74 74),Z261,Z261⟩,(R u96 Z1458 96),(R u118 (R u116 Z2867 116) 118),Z4150⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7368 u123 123),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1765,(R u48 (R u32 Z3280 32) 48),Z4532⟩,⟨⟨(R u50 Z899 50),Z7543,(R u50 Z899 50),(R u50 Z899 50)⟩,Z2136,Z3522,Z5662⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7794 u123 123),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u48 Z2403 48),Z3827,(R Z6946 u83 83)⟩⟩,⟨⟨⟨Z310,(R (R Z7224 u74 74) u83 83),Z310,Z310⟩,(R u32 Z1522 32),(R Z2994 u114 114),Z4232⟩,⟨⟨Z599,(R Z7415 u83 83),Z599,Z599⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3339,Z4610⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z7594 u34 34) u83 83) u98 98),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2205,Z3615,(R Z6489 u85 85)⟩,⟨(R u96 Z1247 96),(R u113 Z2516 113),Z3869,(R (R Z7041 u74 74) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7055 u83 83),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u50 (R u49 Z2531 49) 50),Z3874⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z7236 u74 74) u85 85) u123 123),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u32 Z1534 32),(R (R Z3020 u51 51) u57 57),Z4262⟩,⟨⟨Z622,(R Z7426 u85 85),Z622,Z622⟩,Z1923,Z3384,Z4652⟩,⟨⟨Z995,(R Z7605 u83 83),Z995,Z995⟩,(R (R (R Z2236 u108 108) u111 111) u123 123),Z3644,(R (R Z6721 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7085 u34 34) u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u25 Z1371 25),(R u118 (R u113 Z2713 113) 118),Z4006⟩,⟨⟨Z379,(R Z7291 u74 74),Z379,Z379⟩,(R u32 Z1577 32),Z3132,Z4394⟩,⟨⟨(R Z697 u46 46),(R (R Z7489 u83 83) u85 85),(R Z697 u46 46),(R Z697 u46 46)⟩,Z2015,Z3432,Z4708⟩,⟨⟨Z1095,(R (R Z7683 u85 85) u123 123),Z1095,Z1095⟩,Z2313,Z3701,(R Z6804 u123 123)⟩⟩,⟨⟨⟨Z187,(R (R Z7136 u34 34) u98 98),Z187,Z187⟩,(R u32 Z1426 32),Z2821,Z4100⟩,⟨⟨Z479,(R (R Z7330 u83 83) u123 123),Z479,Z479⟩,(R u32 Z1642 32),(R u110 Z3203 110),Z4488⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7524 u34 34) u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2083,Z3495,Z4994⟩,⟨⟨Z1159,(R (R Z7763 u34 34) u98 98),Z1159,Z1159⟩,(R u112 (R u110 Z2376 110) 112),Z3764,(R (R Z6891 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z7206 u74 74),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u25 Z1483 25),(R (R Z2942 u89 89) u123 123),Z4168⟩,⟨⟨(R Z559 u67 67),(R Z7399 u85 85),(R Z559 u67 67),(R Z559 u67 67)⟩,(R Z1814 u67 67),Z3320,Z4550⟩,⟨⟨(R Z904 u17 17),Z7551,(R Z904 u17 17),(R Z904 u17 17)⟩,(R (R Z2162 u34 34) u46 46),Z3536,(R (R Z6063 u34 34) u98 98)⟩,⟨⟨(R u32 Z1206 32),(R Z7830 u123 123),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2408 48),Z3854,(R Z6968 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7060,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u25 Z1315 25),(R u113 Z2613 113),Z3878⟩,⟨⟨(R Z348 u67 67),(R (R (R Z7250 u34 34) u74 74) u98 98),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1548 96),Z3052,Z4294⟩,⟨⟨Z647,(R (R Z7444 u34 34) u98 98),Z647,Z647⟩,(R (R (R Z1950 u34 34) u46 46) u54 54),Z3392,Z4662⟩,⟨⟨Z1027,(R (R (R Z7643 u34 34) u85 85) u98 98),Z1027,Z1027⟩,(R u48 Z2243 48),Z3651,(R (R Z6751 u74 74) u83 83)⟩⟩,⟨⟨⟨Z141,Z7092,Z141,Z141⟩,Z1380,(R u118 Z2774 118),Z4028⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z7308 u85 85),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u32 Z1581 32),Z3153,Z4416⟩,⟨⟨Z724,(R Z7494 u83 83),Z724,Z724⟩,(R (R Z2024 u104 104) u111 111),Z3437,Z4734⟩,⟨⟨Z1101,(R (R Z7738 u34 34) u98 98),Z1101,Z1101⟩,(R u110 Z2326 110),Z3708,(R Z6809 u83 83)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7174 u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1444 96),Z2835,Z4116⟩,⟨⟨(R Z484 u9 9),(R (R Z7353 u34 34) u98 98),(R Z484 u9 9),(R Z484 u9 9)⟩,(R u96 Z1648 96),Z3234,Z4506⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7530 u34 34) u98 98),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3503,Z5223⟩,⟨⟨Z1163,(R (R Z7767 u34 34) u98 98),Z1163,Z1163⟩,(R u112 (R u110 Z2386 110) 112),Z3782,(R Z6919 u83 83)⟩⟩,⟨⟨⟨Z294,(R Z7212 u74 74),Z294,Z294⟩,Z1502,(R u50 Z2961 50),Z4184⟩,⟨⟨(R Z564 u67 67),Z7404,(R Z564 u67 67),(R Z564 u67 67)⟩,Z1827,Z3326,Z4568⟩,⟨⟨(R Z932 u114 114),(R Z7566 u123 123),(R Z932 u114 114),(R Z932 u114 114)⟩,Z2191,Z3559,(R (R Z6363 u34 34) u98 98)⟩,⟨(R u96 Z1229 96),(R u48 Z2465 48),Z3859,(R (R Z6993 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z7069 u83 83),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,Z1348,(R u116 Z2672 116),Z3886⟩,⟨⟨Z354,(R (R (R Z7256 u34 34) u74 74) u98 98),Z354,Z354⟩,(R u96 Z1558 96),Z3105,Z4326⟩,⟨⟨Z667,(R (R Z7450 u34 34) u98 98),Z667,Z667⟩,(R u118 (R u110 Z1970 110) 118),Z3399,Z4676⟩,⟨⟨(R u116 Z1031 116),(R (R (R Z7649 u34 34) u85 85) u98 98),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u48 Z2254 48),Z3665,(R (R Z6769 u34 34) u98 98)⟩⟩,⟨⟨⟨Z160,(R (R (R Z7108 u34 34) u85 85) u98 98),Z160,Z160⟩,(R (R (R Z1410 u83 83) u89 89) u123 123),(R u118 (R Z2783 u114 114) 118),Z4044⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z7313,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,(R u96 Z1602 96),(R (R Z3179 u46 46) u54 54),Z4442⟩,⟨⟨Z749,(R Z7503 u85 85),Z749,Z749⟩,(R Z2029 u111 111),Z3447,Z4909⟩,⟨⟨Z1133,(R (R Z7744 u34 34) u98 98),Z1133,Z1133⟩,(R u110 Z2330 110),Z3733,(R (R Z6841 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7188 u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1452 96),(R (R Z2862 u52 52) u54 54),Z4138⟩,⟨⟨Z522,(R (R Z7359 u34 34) u98 98),Z522,Z522⟩,(R u113 (R u65 Z1701 65) 113),(R (R (R Z3260 u111 111) u123 123) u128 128),Z4524⟩,⟨⟨(R u50 Z896 50),Z7536,(R u50 Z896 50),(R u50 Z896 50)⟩,Z2133,Z3515,Z5411⟩,⟨⟨Z1173,Z7791,Z1173,Z1173⟩,(R u112 (R u110 Z2390 110) 112),Z3823,Z6928⟩⟩,⟨⟨⟨Z300,(R (R (R (R Z7217 u34 34) u74 74) u83 83) u98 98),Z300,Z300⟩,(R (R Z1517 u85 85) u89 89),(R u50 Z2966 50),Z4210⟩,⟨⟨Z588,Z7410,Z588,Z588⟩,Z1873,Z3333,Z4594⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R (R Z7589 u34 34) u83 83) u98 98),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z2201,Z3572,(R (R (R Z6411 u34 34) u83 83) u98 98)⟩,⟨(R u96 Z1242 96),(R u113 Z2512 113),Z3863,(R (R (R Z6999 u34 34) u98 98) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7079,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1357 u74 74) u89 89),(R u116 (R Z2677 u114 114) 116),Z3988⟩,⟨⟨Z374,(R Z7268 u74 74),Z374,Z374⟩,(R u32 Z1573 32),Z3121,Z4358⟩,⟨⟨Z671,Z7471,Z671,Z671⟩,Z1989,Z3424,Z4692⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z7657 u85 85),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,Z2295,Z3672,(R (R Z6796 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z7130 u34 34) u98 98),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u32 Z1418 32),(R (R Z2809 u51 51) u53 53),Z4078⟩,⟨⟨Z474,(R (R (R Z7322 u34 34) u83 83) u98 98),Z474,Z474⟩,(R u96 Z1606 96),(R u118 Z3189 118),Z4454⟩,⟨⟨(R Z771 u80 80),(R (R Z7510 u85 85) u123 123),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u48 Z2041 48),Z3456,Z4935⟩,⟨⟨(R u118 Z1140 118),(R (R Z7750 u34 34) u98 98),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2340,Z3759,(R (R Z6847 u34 34) u98 98)⟩⟩,⟨⟨⟨Z262,(R Z7199 u74 74),Z262,Z262⟩,Z1466,(R u116 Z2873 116),Z4152⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7375 u123 123),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1770,(R u48 (R u32 Z3283 32) 48),Z4534⟩,⟨⟨Z900,(R Z7544 u123 123),Z900,Z900⟩,Z2139,Z3524,Z5865⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z7795,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R u48 Z2404 48),Z3829,(R (R Z6949 u34 34) u98 98)⟩⟩,⟨⟨⟨Z320,(R (R (R Z7225 u74 74) u83 83) u123 123),Z320,Z320⟩,(R u32 Z1523 32),(R Z2996 u114 114),Z4234⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z7416 u83 83),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,Z1899,Z3351,Z4614⟩,⟨⟨Z989,(R (R (R (R Z7595 u34 34) u83 83) u98 98) u123 123),Z989,Z989⟩,Z2207,Z3617,(R (R Z6553 u34 34) u98 98)⟩,⟨(R u25 Z1255 25),(R u113 Z2517 113),Z3870,(R (R (R Z7043 u34 34) u74 74) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7056 u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1307,(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z3875⟩,⟨⟨Z330,(R (R Z7237 u74 74) u85 85),Z330,Z330⟩,(R u32 Z1535 32),(R (R Z3021 u51 51) u57 57),Z4270⟩,⟨⟨Z628,(R Z7427 u85 85),Z628,Z628⟩,Z1924,Z3385,Z4654⟩,⟨⟨Z997,(R Z7611 u83 83),Z997,Z997⟩,(R (R (R Z2238 u108 108) u111 111) u123 123),Z3645,(R Z6729 u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7086,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u25 Z1374 25),(R u113 Z2718 113),Z4010⟩,⟨⟨Z380,Z7293,Z380,Z380⟩,(R u32 Z1578 32),Z3135,Z4396⟩,⟨⟨(R u110 Z706 110),(R (R (R Z7491 u34 34) u83 83) u98 98),(R u110 Z706 110),(R u110 Z706 110)⟩,Z2016,Z3433,Z4722⟩,⟨⟨Z1096,(R (R Z7733 u34 34) u98 98),Z1096,Z1096⟩,Z2314,Z3703,Z6805⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z7143 u123 123),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u32 Z1430 32),Z2822,Z4102⟩,⟨⟨(R Z480 u9 9),(R Z7331 u83 83),(R Z480 u9 9),(R Z480 u9 9)⟩,(R u96 Z1643 96),(R u118 (R u110 Z3204 110) 118),Z4492⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7527 u34 34) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2084,Z3498,Z5000⟩,⟨⟨Z1160,(R (R (R Z7764 u34 34) u98 98) u123 123),Z1160,Z1160⟩,(R u112 (R u110 Z2377 110) 112),Z3776,(R Z6903 u74 74)⟩⟩,⟨⟨⟨Z276,(R Z7207 u74 74),Z276,Z276⟩,(R u25 Z1484 25),Z2946,Z4170⟩,⟨⟨(R Z560 u67 67),(R (R Z7401 u34 34) u98 98),(R Z560 u67 67),(R Z560 u67 67)⟩,(R Z1815 u67 67),Z3321,Z4554⟩,⟨⟨Z920,(R Z7562 u123 123),Z920,Z920⟩,(R u110 Z2168 110),Z3543,(R (R (R Z6195 u34 34) u74 74) u98 98)⟩,⟨⟨(R u32 Z1209 32),(R Z7849 u123 123),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2409 48),Z3855,(R (R (R Z6972 u34 34) u85 85) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7064,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u25 Z1316 25),(R u116 Z2659 116),Z3879⟩,⟨⟨(R Z349 u67 67),(R (R (R Z7253 u34 34) u74 74) u98 98),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1549 96),Z3075,Z4306⟩,⟨⟨Z660,(R (R Z7445 u34 34) u98 98),Z660,Z660⟩,(R u118 (R u110 Z1958 110) 118),Z3393,Z4666⟩,⟨⟨(R u116 Z1028 116),(R (R (R Z7644 u34 34) u85 85) u98 98),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u48 Z2247 48),Z3652,(R (R (R Z6754 u34 34) u74 74) u98 98)⟩⟩,⟨⟨⟨Z154,(R Z7093 u123 123),Z154,Z154⟩,Z1385,(R u118 Z2776 118),Z4030⟩,⟨⟨(R u65 Z443 65),(R (R Z7310 u34 34) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1599 96),Z3156,Z4426⟩,⟨⟨Z735,(R Z7498 u83 83),Z735,Z735⟩,(R (R Z2025 u104 104) u111 111),Z3439,Z4737⟩,⟨⟨Z1103,(R (R (R Z7739 u34 34) u98 98) u123 123),Z1103,Z1103⟩,(R u110 Z2327 110),Z3710,(R (R (R Z6819 u34 34) u85 85) u98 98)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7176 u74 74) u85 85),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1445 96),Z2836,Z4126⟩,⟨⟨Z512,(R (R Z7354 u34 34) u98 98),Z512,Z512⟩,(R u96 Z1649 96),Z3235,Z4508⟩,⟨⟨Z883,Z7531,Z883,Z883⟩,Z2121,Z3505,Z5248⟩,⟨⟨Z1164,(R (R (R Z7768 u34 34) u98 98) u123 123),Z1164,Z1164⟩,(R u112 (R u110 Z2387 110) 112),Z3783,(R Z6920 u85 85)⟩⟩,⟨⟨⟨Z295,(R (R Z7213 u74 74) u123 123),Z295,Z295⟩,Z1508,Z2962,Z4186⟩,⟨⟨Z565,Z7407,Z565,Z565⟩,(R (R Z1844 u34 34) u52 52),Z3327,Z4578⟩,⟨⟨(R Z933 u114 114),(R (R (R (R Z7568 u34 34) u83 83) u85 85) u98 98),(R Z933 u114 114),(R Z933 u114 114)⟩,Z2192,Z3560,Z6389⟩,⟨(R u96 Z1235 96),(R u48 Z2466 48),Z3860,(R (R Z6994 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7070 u85 85),Z35,Z35⟩,Z1351,(R u116 Z2673 116),Z3976⟩,⟨⟨Z359,(R Z7262 u74 74),Z359,Z359⟩,(R u96 Z1559 96),Z3108,Z4342⟩,⟨⟨Z668,(R (R (R Z7451 u34 34) u98 98) u123 123),Z668,Z668⟩,Z1977,Z3412,Z4680⟩,⟨⟨(R u116 Z1035 116),(R (R (R (R Z7650 u34 34) u85 85) u98 98) u123 123),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u48 Z2259 48),Z3666,(R (R Z6783 u34 34) u98 98)⟩⟩,⟨⟨⟨Z161,(R (R Z7116 u85 85) u123 123),Z161,Z161⟩,(R (R (R Z1412 u83 83) u89 89) u123 123),(R u118 (R Z2785 u114 114) 118),Z4050⟩,⟨⟨Z471,Z7316,Z471,Z471⟩,(R u96 Z1603 96),(R Z3181 u46 46),Z4444⟩,⟨⟨Z761,(R Z7504 u85 85),Z761,Z761⟩,(R u48 Z2032 48),Z3451,Z4923⟩,⟨⟨(R u118 Z1134 118),(R (R Z7745 u34 34) u98 98),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u110 Z2331 110),Z3735,(R (R Z6844 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7189 u74 74) u83 83),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1456 96),(R Z2865 u52 52),Z4146⟩,⟨⟨Z531,(R (R (R Z7360 u34 34) u98 98) u123 123),Z531,Z531⟩,(R u113 (R u65 Z1704 65) 113),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4526⟩,⟨⟨Z897,Z7539,Z897,Z897⟩,Z2134,Z3519,Z5514⟩,⟨⟨Z1184,(R Z7792 u123 123),Z1184,Z1184⟩,(R u110 Z2399 110),Z3824,(R (R Z6936 u34 34) u98 98)⟩⟩,⟨⟨⟨Z308,(R (R Z7218 u74 74) u83 83),Z308,Z308⟩,(R (R Z1518 u85 85) u89 89),Z2988,Z4212⟩,⟨⟨Z590,(R (R (R Z7413 u34 34) u83 83) u98 98),Z590,Z590⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3335,Z4600⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z7590 u34 34) u83 83) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2203,Z3613,(R (R (R Z6453 u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1244 96),(R u113 Z2513 113),Z3866,(R (R Z7000 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7081,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1358 u74 74) u89 89),(R u116 (R Z2678 u114 114) 116),Z3996⟩,⟨⟨Z375,(R Z7269 u74 74),Z375,Z375⟩,(R u32 Z1574 32),(R (R Z3127 u53 53) u57 57),Z4362⟩,⟨⟨Z676,Z7473,Z676,Z676⟩,Z1990,Z3427,Z4698⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7660 u85 85),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2306,Z3675,Z6797⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z7133 u34 34) u98 98),(R Z165 u3 3),(R Z165 u3 3)⟩,(R u32 Z1419 32),(R (R Z2810 u51 51) u53 53),Z4080⟩,⟨⟨Z475,(R Z7323 u83 83),Z475,Z475⟩,(R u96 Z1607 96),(R u110 Z3190 110),Z4458⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z7511 u85 85),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u48 Z2045 48),Z3460,Z4936⟩,⟨⟨(R Z1142 u85 85),(R (R Z7751 u34 34) u98 98),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2341,Z3760,Z6885⟩⟩,⟨⟨⟨Z266,(R (R Z7202 u74 74) u83 83),Z266,Z266⟩,(R u25 Z1471 25),(R u113 Z2924 113),Z4154⟩,⟨⟨Z542,Z7376,Z542,Z542⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u48 (R u32 Z3284 32) 48),Z4542⟩,⟨⟨(R u50 Z901 50),Z7545,(R u50 Z901 50),(R u50 Z901 50)⟩,Z2140,Z3525,(R (R Z5989 u34 34) u98 98)⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z7799,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R u48 Z2405 48),Z3830,Z6950⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R (R (R Z7228 u34 34) u74 74) u85 85) u98 98),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u32 Z1531 32),(R Z2997 u114 114),Z4246⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z7420 u83 83),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,Z1919,Z3352,Z4616⟩,⟨⟨Z990,(R (R (R Z7596 u34 34) u83 83) u98 98),Z990,Z990⟩,Z2209,Z3618,(R (R (R Z6561 u34 34) u98 98) u123 123)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u113 Z2518 113),Z3871,(R Z7044 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19356 ok19356)
