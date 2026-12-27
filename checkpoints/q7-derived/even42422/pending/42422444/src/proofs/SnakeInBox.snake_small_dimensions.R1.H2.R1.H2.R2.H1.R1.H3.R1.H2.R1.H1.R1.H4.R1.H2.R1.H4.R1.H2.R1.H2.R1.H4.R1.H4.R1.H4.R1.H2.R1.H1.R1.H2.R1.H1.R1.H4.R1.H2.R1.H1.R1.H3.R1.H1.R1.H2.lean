import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s31684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 11879653513) (lf 6862900443329807499280) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 738668412871671822) (lf 13490512069) (lf 13490512069)) (node (lf 16175161517) (lf 6567788565847425204238) (lf 16175161517) (lf 16175161517))) (node (node (lf 43432789811215) (lf 954852741401444376) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579237) (lf 7895990175650529263644) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965261) (lf 945864784204152902) (lf 7583965261) (lf 7583965261)) (node (lf 16712114393) (lf 7453223280784909303834) (lf 16712114393) (lf 16712114393))) (node (node (lf 118209782161559) (lf 1134999476013858856) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341811) (lf 8855419026968287068190) (lf 4228341811) (lf 4228341811)) (node (lf 14967038103) (lf 7453223270889304653832) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 7453376409769309945894) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550765582) (lf 981894680869027912) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516129) (lf 9372026969911710318676) (lf 516129) (lf 516129)) (node (lf 1826911) (lf 111061680865316) (lf 1826911) (lf 1826911)) (lf 3391803))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (node (lf 3154436111) (lf 6641530511643681980440) (lf 3154436111) (lf 3154436111)) (node (lf 120410416455883) (lf 747680010172940310) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574767) (lf 7748542316153569624078) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 783713206245908618) (lf 927831143905607708) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339772796967) (lf 9371783744745506291740) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 134148204118049) (lf 1728595) (lf 1728595)) (node (lf 138004481663163) (lf 7305793443383040573466) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 14563877001) (lf 927848737299611694) (lf 14563877001) (lf 14563877001)) (node (lf 1126004373065261210) (lf 9297996778346138517550) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 7748515291257270468616) (lf 14564384969) (lf 14564384969)) (node (lf 3424537) (lf 882803390882021426) (lf 3424537) (lf 3424537))) (node (node (lf 270365) (lf 1144027565989544014) (lf 270365) (lf 270365)) (node (lf 1548449) (lf 725162012505718792) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 11946278962) (lf 17114587351) (lf 17114587351)) (lf 3457353))) (node (node (node (lf 22541666230281) (lf 878294295977984016) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 7600842268271616311320) (lf 3288719401) (lf 3288719401)) (node (lf 14027432133) (lf 1125988427864424474) (lf 14027432133) (lf 14027432133)) (node (lf 66528305913909) (lf 6567779563046216957974) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 936836693155233928) (lf 878300893987373086) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12282388647) (lf 8043537107742221467678) (lf 12282388647) (lf 12282388647)) (node (lf 12544308438262711230546) (lf 115457848393736) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 14093889002893577404478) (lf 7453232293481722200100) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 102815008792731) (lf 1080962877555081268) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 9371864822732938641460) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 91268994875406) (lf 67626341195803) (lf 67626341195803)) (node (lf 3440927) (lf 7748542345840383574084) (lf 3440927) (lf 3440927))) (node (node (lf 1315079681179164676) (lf 1117024659922944112) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 46734143692805) (lf 10066599958) (lf 46734143692805) (lf 46734143692805)) (node (lf 106390194915959185433296928) (lf 134153975529546) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293523))) (node (node (node (lf 900812294115631236) (lf 734172511369134104) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879653521) (lf 8043492070646436053020) (lf 11879653521) (lf 11879653521)) (node (lf 122609439695047) (lf 91270270533670) (lf 122609439695047) (lf 122609439695047)) (node (lf 16711868599) (lf 9002812831175090257942) (lf 16711868599) (lf 16711868599))) (node (node (lf 116560313385092) (lf 1134996726899245086) (lf 116560313385092) (lf 116560313385092)) (node (lf 8120639529) (lf 7600878300367170224158) (lf 8120639529) (lf 8120639529)) (node (lf 12617996333166656897046) (lf 5682272789415183171592) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2105585) (lf 7748542328248197529636) (lf 2105585) (lf 2105585))) (node (node (lf 10478164998020239958042) (lf 1144021519950659638) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228243487) (lf 9150566947541339553850) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 115458787917846) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244331) (lf 9224317903835385970762) (lf 3244331) (lf 3244331))) (node (node (lf 10846928735012546469894) (lf 7895891089861657165840) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5839118407) (lf 17248600134) (lf 5839118407) (lf 5839118407)) (node (lf 909351) (lf 9224047654872394416142) (lf 909351) (lf 909351)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 3959791627) (lf 8043492064049366286352) (lf 3959791627) (lf 3959791627)) (node (lf 119310502125705) (lf 882783596853862414) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980517069) (lf 7748380186566983991310) (lf 16980517069) (lf 16980517069))) (node (node (lf 81604190059559036492267526) (lf 1134996726496591896) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11363716799950966136868) (lf 8043591149838238384156) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965201) (lf 1126008766681628705) (lf 7583965201) (lf 7583965201)) (node (lf 68727731871803) (lf 9224110711864247484442) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 117659959230615) (lf 819749701120606252) (lf 117659959230615) (lf 117659959230615)) (node (lf 8254873651) (lf 9372026940224896368670) (lf 8254873651) (lf 8254873651)) (node (lf 5973401685) (lf 6567788562548890320904) (lf 5973401685) (lf 5973401685)) (node (lf 3260687) (lf 7748542329347709157414) (lf 3260687) (lf 3260687))) (node (node (lf 105014032031887) (lf 927853684363739212) (lf 105014032031887) (lf 105014032031887)) (node (lf 466993) (lf 9298239996915272777818) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 97867675353126) (lf 6376087583) (lf 6376087583)) (lf 3408193))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 7600761203478323494936) (lf 61026049777679) (lf 61026049777679)) (node (lf 8043708269824413548682) (lf 1157559254720086038) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 9224317870850037137422) (lf 7449731119) (lf 7449731119))) (node (node (lf 927837191354310794) (lf 981874339434151964) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11437260579666835947542) (lf 8043708243428550230044) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 185823505580115) (lf 1126034055449444385) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372081034554964132026) (lf 7453376403172240179226) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50029859676187) (lf 1080959579020197934) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 9150512897748741242926) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 7453376393276635529224) (lf 16711885013) (lf 16711885013)) (node (lf 3244315) (lf 891810590136778802) (lf 3244315) (lf 3244315))) (node (node (lf 1319069) (lf 1117009266760155220) (lf 1319069) (lf 1319069)) (node (lf 2105529) (lf 891801246032773128) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 111063828348996) (lf 17114587295) (lf 17114587295)) (lf 3260747))) (node (node (node (lf 79791760605864921497911300) (lf 878300893047848976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288702993) (lf 8043744270026546003992) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556295) (lf 882795691481792545) (lf 61028197556295) (lf 61028197556295)) (node (lf 1675407238955171892) (lf 738672809643114518) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10537345157) (lf 900809546275553310) (lf 10537345157) (lf 10537345157)) (node (lf 12819292311) (lf 7527046288075924013086) (lf 12819292311) (lf 12819292311)) (node (lf 14295916741) (lf 5534662808028219293704) (lf 14295916741) (lf 14295916741)) (node (lf 17114816735) (lf 7453286336677250744356) (lf 17114816735) (lf 17114816735))) (node (node (lf 120409073885339) (lf 837769597188259894) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091061) (lf 8043618185729653817398) (lf 16980091061) (lf 16980091061)) (node (lf 67626072629275) (lf 111060204470286) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178789) (lf 1098986069003452484) (lf 3178789) (lf 3178789))) (node (node (lf 6641602578041397330052) (lf 1135043456478969976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1459212463857246212) (lf 10805788698) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1826977) (lf 137453047332946) (lf 1826977) (lf 1826977)) (lf 3408215))) (node (node (node (lf 1812062219) (lf 756694357796782104) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 9371657643955939688476) (lf 1466419) (lf 1466419)) (node (lf 999913480378728646) (lf 1157536166854606898) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16644751542) (lf 9224254824853300346902) (lf 16644751542) (lf 16644751542))) (node (node (lf 47830836387863) (lf 878297596123529256) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 7822257243650597011486) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 7305586267904576503816) (lf 119311441748119) (lf 119311441748119)) (node (lf 3252619) (lf 9224317882944665042980) (lf 3252619) (lf 3252619))) (node (node (lf 103364831715482) (lf 927848738104918074) (lf 103364831715482) (lf 103364831715482)) (node (lf 12819325103) (lf 9372026955618059157562) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331803290) (lf 91269800181786) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3457327) (lf 1098993765584846930) (lf 3457327) (lf 3457327))) (node (node (lf 100067236438178) (lf 7379400270195359711248) (lf 100067236438178) (lf 100067236438178)) (node (lf 118211393167559) (lf 1319022) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081577) (lf 7305604285601620901902) (lf 16712081577) (lf 16712081577)) (lf 3285391)))) (node (node (node (node (lf 106663500660868) (lf 3277179) (lf 106663500660868) (lf 106663500660868)) (node (lf 1417261) (lf 8043618164838932889616) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 909815644944941070) (lf 14027399305) (lf 14027399305)) (node (lf 138554573144268) (lf 7305712371992677990414) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 113809185431691) (lf 756694358065217564) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702859460787) (lf 7527109337371195686940) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027448465) (lf 111058056986657) (lf 14027448465) (lf 14027448465)) (node (lf 1702428837122097210) (lf 7748380193164053757978) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10330573015638421454856) (lf 1080958479508570156) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 138001394393267) (lf 9372062974519473537064) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385289) (lf 747672312316477448) (lf 5973385289) (lf 5973385289)) (node (lf 3457297) (lf 945847188595556390) (lf 3457297) (lf 3457297))) (node (node (lf 122606218043535) (lf 1135019267223158860) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788214909369626001440) (lf 9372081028500401651824) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 115459861659686) (lf 8523604047) (lf 8523604047)) (lf 3522881))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 855780697969049742) (lf 9371648634557661675544) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679437) (lf 801729254693158938) (lf 1679437) (lf 1679437)) (node (lf 1657395039200477232) (lf 7231817313704694988822) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 10035389090458612408334) (lf 1134996726765027356) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639155) (lf 9150566931048665137180) (lf 12416639155) (lf 12416639155)) (node (lf 117661972979906) (lf 82472499068936) (lf 117661972979906) (lf 117661972979906)) (node (lf 114852675792889672658288700) (lf 9224263834251578359834) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738740763) (lf 819754099167117364) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074925) (lf 9298140893534214635566) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 7748542312855034740744) (lf 16711884953) (lf 16711884953)) (node (lf 3375389) (lf 9224281861844227407922) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 1080981569252753494) (lf 1368227) (lf 1368227)) (node (lf 9445588753034933305504) (lf 1157540562082611208) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 137452107808836) (lf 778321) (lf 778321)) (lf 3457357))) (node (node (node (lf 110510650499205) (lf 927831143100301328) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703057) (lf 6198817663272125448220) (lf 7583703057) (lf 7583703057)) (node (lf 61028197523471) (lf 90167335747617) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664330421) (lf 7305658333195195957270) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670937) (lf 927831144039825438) (lf 14295670937) (lf 14295670937)) (node (lf 3825655861) (lf 8855211861385427648542) (lf 3825655861) (lf 3825655861)) (node (lf 16443416773) (lf 6567680476157833232392) (lf 16443416773) (lf 16443416773)) (node (lf 2105473) (lf 7305793448880598712356) (lf 2105473) (lf 2105473))) (node (node (lf 120409073868939) (lf 927848737836482614) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564735) (lf 8043744286519220420662) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 137448483930126) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326245) (lf 9002920943954426413126) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 5756068777307456864272) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 11141390374) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105553) (lf 5682272792713718054926) (lf 2105553) (lf 2105553)) (lf 3391835))) (node (node (node (lf 5033385995) (lf 878297595049787416) (lf 5033385995) (lf 5033385995)) (node (lf 168229171789875) (lf 7379472334386467536924) (lf 168229171789875) (lf 168229171789875)) (node (lf 999913480378695822) (lf 1157559256599134258) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1693423836756607032) (lf 9224263832052555104278) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 47832447049751) (lf 900812295390167080) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416524441) (lf 9297996769550045495326) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 7305604282303086018568) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326211) (lf 7748434242956652068902) (lf 3326211) (lf 3326211))) (node (node (lf 52228882915351) (lf 981891933633462330) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292319) (lf 9372062994310682837068) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 111061009776666) (lf 8389369947) (lf 8389369947)) (lf 3277107)) (node (node (lf 10920724719606218145800) (lf 7895909104260166680592) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 117661570228418) (lf 17248977012) (lf 117661570228418) (lf 117661570228418)) (node (lf 16644964520) (lf 9224065669270903930894) (lf 16644964520) (lf 16644964520)) (lf 3482023)))) (node (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 5829873772398985314328) (lf 1433647) (lf 1433647)) (node (lf 50033081294923) (lf 88520216395790) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554572898476) (lf 7453367389375915655182) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 96217938911371) (lf 878304192388087836) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622757) (lf 8043618171436002656284) (lf 12416622757) (lf 12416622757)) (node (lf 16174948553) (lf 1126010968322555978) (lf 16174948553) (lf 16174948553)) (node (lf 139105067032763) (lf 7305712378589747757082) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10268893321) (lf 837765199141748782) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109979) (lf 9371756733043346669614) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973286937) (lf 7305712368694143107080) (lf 5973286937) (lf 5973286937)) (node (lf 3227927) (lf 9224471006431507546150) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104910) (lf 981897979403911246) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 137449759055994) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 107764085456946) (lf 14967070927) (lf 14967070927)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 878287698908119056) (lf 4765048839) (lf 4765048839)) (node (lf 855780697969049742) (lf 7379409281792660979736) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1495245659191222346) (lf 891797397272313882) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 16174948529) (lf 693636813369327638) (lf 16174948529) (lf 16174948529))) (node (node (lf 114908697059465) (lf 774708756708950046) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015642841255) (lf 9372080982320913285148) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972369477) (lf 97865662087176) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980598973) (lf 9002956948562189631514) (lf 16980598973) (lf 16980598973))) (node (node (lf 10404369013426501156891) (lf 927840490224205876) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8389107757) (lf 9372062977818008420398) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 1125974681821495304) (lf 51133398278171) (lf 51133398278171)) (node (lf 3490077) (lf 7453376426261984362564) (lf 3490077) (lf 3490077))) (node (node (lf 24741763391493) (lf 1080983768276009050) (lf 24741763391493) (lf 24741763391493)) (node (lf 1728707) (lf 1125988426656464904) (lf 1728707) (lf 1728707)) (node (lf 761889) (lf 134153707094086) (lf 761889) (lf 761889)) (lf 3162451))) (node (node (node (lf 110512261177481) (lf 981891930814890000) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686383) (lf 7379409283991684235292) (lf 16174686383) (lf 16174686383)) (node (lf 100949364644900102929432590) (lf 891803996489564198) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136355885252788) (lf 9002758787979561713686) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 14295670917) (lf 981874339568369694) (lf 14295670917) (lf 14295670917)) (node (lf 3825639465) (lf 7822203200455068467230) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587159) (lf 7748272096877392019464) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056881) (lf 7453376408669798318116) (lf 1056881) (lf 1056881))) (node (node (lf 981886983818403978) (lf 1080963977066709046) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8523341883) (lf 8043699252721969889338) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 97866601611286) (lf 138003676356763) (lf 138003676356763)) (node (lf 3457321) (lf 1098987168515080262) (lf 3457321) (lf 3457321))) (node (node (lf 2751782919) (lf 6420151563962208682000) (lf 2751782919) (lf 2751782919)) (node (lf 1630279) (lf 13154656324) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 7231799294908138962958) (lf 1925283) (lf 1925283)) (lf 3375457))) (node (node (node (lf 13624369291) (lf 878304192119652376) (lf 13624369291) (lf 13624369291)) (node (lf 100067639189666) (lf 8855211860285916020764) (lf 100067639189666) (lf 100067639189666)) (node (lf 5436465225) (lf 1126007667640188996) (lf 5436465225) (lf 5436465225)) (node (lf 2040053) (lf 1098960780236013590) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279848181766) (lf 963862690173468712) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33539064487963) (lf 7896134291938117009438) (lf 33539064487963) (lf 33539064487963)) (node (lf 118211661586583) (lf 6125057697579801018376) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 7453367402570055188518) (lf 3482023) (lf 3482023))) (node (node (lf 86440483642843358226989070) (lf 1144016570873266234) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 17114325151) (lf 9298239990318203011150) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 91270471270436) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 11879653543) (lf 6198817656675055681552) (lf 11879653543) (lf 11879653543)) (node (lf 99135164195684672269221896) (lf 725164211931660302) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2056427) (lf 7305649321597894688782) (lf 2056427) (lf 2056427)) (lf 3277173))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 12416524425) (lf 7379409277394614468624) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 747686058359308302) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980467917) (lf 7231871352502177021966) (lf 16980467917) (lf 16980467917))) (node (node (lf 43433863553039) (lf 963859940656201752) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661834789) (lf 8043564128240474112028) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 108859033698337) (lf 5436448785) (lf 5436448785)) (node (lf 2056315) (lf 7748371185964799000602) (lf 2056315) (lf 2056315))) (node (node (lf 118209782210711) (lf 1144006675268616232) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576115739) (lf 9150566932148176764958) (lf 34638576115739) (lf 34638576115739)) (node (lf 14430036119) (lf 7748371176069194350600) (lf 14430036119) (lf 14430036119)) (node (lf 3326217) (lf 891803993067012134) (lf 3326217) (lf 3326217))) (node (node (lf 87421577519247) (lf 1117002669690388552) (lf 87421577519247) (lf 87421577519247)) (node (lf 499769) (lf 9372081013107238862932) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 115459727441956) (lf 6376087639) (lf 6376087639)) (lf 3506491))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (node (lf 7449468967) (lf 6862891440528599253016) (lf 7449468967) (lf 7449468967)) (node (lf 113813212455051) (lf 882787998994300950) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856700463) (lf 909805197436993550) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927828394321764490) (lf 927848736091652124) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339772796951) (lf 8043681221830785957916) (lf 31339772796951) (lf 31339772796951)) (node (lf 50033618231379) (lf 134149076582510) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144052860663447770) (lf 7748515301152875118618) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 7969822190145161576584) (lf 954858789453594670) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126003273486450842) (lf 9371783754641110941742) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711885015) (lf 882780301137838088) (lf 16711885015) (lf 16711885015)) (node (lf 3473689) (lf 9224254840246463135794) (lf 3473689) (lf 3473689))) (node (node (lf 270361) (lf 963886879429279828) (lf 270361) (lf 270361)) (node (lf 2105533) (lf 725164211529007112) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 134152364916786) (lf 14967038111) (lf 14967038111)) (lf 3490121))) (node (node (node (lf 40133852274697) (lf 878296495001272336) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 7896026202248525037592) (lf 3288719377) (lf 3288719377)) (node (lf 114362968260804) (lf 1157562553523453978) (lf 114362968260804) (lf 114362968260804)) (node (lf 68727329169461) (lf 7231862349700968775702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936845490254913678) (lf 819744752982736926) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12282388631) (lf 6641602572536254922782) (lf 12282388631) (lf 12282388631)) (node (lf 12544308438262711230532) (lf 9127706632) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 14093889002893577273406) (lf 747687705479266340) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 120407194837147) (lf 1116991674574110772) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091067) (lf 9371873829932193398836) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 97866064740366) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473695) (lf 909834884250943556) (lf 3473695) (lf 3473695))) (node (node (lf 1315079681447600132) (lf 1135039058432458864) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 46734412128261) (lf 10805755926) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827033) (lf 137452510462026) (lf 1827033) (lf 1827033)) (lf 3342675))) (node (node (node (lf 900812294652502148) (lf 878287699444989976) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174686377) (lf 8855148809891132719132) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 1157559255793827878) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114521783) (lf 7305793441184017317910) (lf 17114521783) (lf 17114521783))) (node (node (lf 116560313417860) (lf 1144003926154002462) (lf 116560313417860) (lf 116560313417860)) (node (lf 8120639513) (lf 8043600158137004769310) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656798742) (lf 6051207670890045292552) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3162371) (lf 909817292064899108) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239958042) (lf 900822190994817082) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341871) (lf 9298140900131284402234) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967331868874) (lf 10067230742) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260715) (lf 1098989367538335818) (lf 3260715) (lf 3260715))) (node (node (lf 100617059377319) (lf 5829873768000938803216) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834057990151) (lf 13557309514) (lf 47834057990151) (lf 47834057990151)) (node (lf 581671) (lf 6051225688587089690638) (lf 581671) (lf 581671)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 163830319906826) (lf 8855148803294062952464) (lf 163830319906826) (lf 163830319906826)) (node (lf 13490512009) (lf 1157532865903755278) (lf 13490512009) (lf 13490512009)) (node (lf 16980517037) (lf 747675610851360782) (lf 16980517037) (lf 16980517037))) (node (node (lf 81605370723245044522893318) (lf 1144003925751349272) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416622771) (lf 6863008536317934354460) (lf 12416622771) (lf 12416622771)) (node (lf 14027448525) (lf 1126008767151816774) (lf 14027448525) (lf 14027448525)) (node (lf 69827243499579) (lf 6567788572444494970906) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 117659959279767) (lf 837764099630121004) (lf 117659959279767) (lf 117659959279767)) (node (lf 67623924949019) (lf 9372080983420424912926) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401673) (lf 7231871349203642138632) (lf 5973401673) (lf 5973401673)) (node (lf 3375377) (lf 909818391576526886) (lf 3375377) (lf 3375377))) (node (node (lf 122606218076303) (lf 954875282128011340) (lf 122606218076303) (lf 122606218076303)) (node (lf 466977) (lf 9372026973210245202010) (lf 466977) (lf 466977)) (node (lf 6376054863) (lf 107763280150566) (lf 6376054863) (lf 6376054863)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 7895909108658213191704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8634004080183119200394) (lf 738675003700289562) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438094895) (lf 1098956382189502478) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1187857) (lf 981891931620196380) (lf 1187857) (lf 1187857)) (node (lf 11437260579666835849238) (lf 8043735265026314502172) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 185823505596499) (lf 1126034055919255668) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135045110511911098) (lf 7748524308352129875994) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 50031738724379) (lf 1116988376039227438) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 9298086850338686091310) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 891787500392595464) (lf 14564368537) (lf 14564368537)) (node (lf 3277083) (lf 9224263847445717893170) (lf 3277083) (lf 3277083))) (node (node (lf 1319065) (lf 1135023665269669972) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 909801896485855240) (lf 1450145) (lf 1450145)) (node (lf 9371950412022486253726) (lf 115461874925636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293515))) (node (node (node (lf 79791760605869319544422404) (lf 819744752043212816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7583703085) (lf 9372026936926361485336) (lf 7583703085) (lf 7583703085)) (node (lf 43435743043599) (lf 891802890870751265) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028053) (lf 9224110709665224228886) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12147990681) (lf 900827138461597726) (lf 12147990681) (lf 12147990681)) (node (lf 12282290327) (lf 7600833264370896437278) (lf 12282290327) (lf 12282290327)) (node (lf 16443416787) (lf 5682236760618164142088) (lf 16443416787) (lf 16443416787)) (node (lf 17114816703) (lf 7748434241857140441124) (lf 17114816703) (lf 17114816703))) (node (node (lf 102815008776331) (lf 900819991971561526) (lf 102815008776331) (lf 102815008776331)) (node (lf 12684992669) (lf 9371783759039157452854) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 115458251046926) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227941) (lf 1126007667170328644) (lf 3227941) (lf 3227941))) (node (node (lf 774711505958748292) (lf 1144050655733727352) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111747322053) (lf 17248239642) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 16375513198) (lf 1777873) (lf 1777873)) (lf 3424599))) (node (node (node (lf 122891) (lf 774708756306296856) (lf 122891) (lf 122891)) (node (lf 32439284441139) (lf 6862945485923151052828) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 1157540564901183538) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654621479094) (lf 7748524306153106620438) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 47832447000599) (lf 810740302842593320) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622761) (lf 8043618172535514284062) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 7453160220494521352200) (lf 14564384967) (lf 14564384967)) (node (lf 3260675) (lf 7231925408891845099558) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 954865386523361338) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 9372080998813587701818) (lf 12819325087) (lf 12819325087)) (node (lf 1126020317460381850) (lf 97866870046746) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162419) (lf 1126015363751723090) (lf 3162419) (lf 3162419))) (node (node (lf 1384489) (lf 7526974222785304559632) (lf 1384489) (lf 1384489)) (node (lf 963883583378350274) (lf 1056878) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16174882985) (lf 7453178238191565750286) (lf 16174882985) (lf 16174882985)) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3309947) (lf 1089541) (lf 1089541)) (node (lf 3288703013) (lf 7896134284241535614992) (lf 3288703013) (lf 3288703013)) (node (lf 14564270217) (lf 945844441963970574) (lf 14564270217) (lf 14564270217)) (node (lf 138554573144236) (lf 7453286324582622838798) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 96217938927759) (lf 783715955829489692) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170917) (lf 7600896313666168111132) (lf 12148170917) (lf 12148170917)) (node (lf 14027432137) (lf 111061479833674) (lf 14027432137) (lf 14027432137)) (node (lf 1702429936633724986) (lf 747682207921127450) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10330573028833030774806) (lf 1144008874291871788) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138001394393243) (lf 9372080988917983051816) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 9002758780282980319240) (lf 8120901717) (lf 8120901717)) (node (lf 3490065) (lf 9224317884044176670758) (lf 3490065) (lf 3490065))) (node (node (lf 7010483411371519295630) (lf 1144026466477916236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564861) (lf 9372081032898448162936) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 11140972582) (lf 6375989279) (lf 6375989279)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 734170311808974864) (lf 4764852231) (lf 4764852231)) (node (lf 104465417232550) (lf 6346391613663047041048) (lf 104465417232550) (lf 104465417232550)) (node (lf 44535388921925) (lf 1157522971104264218) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974481) (lf 7305604289999667413014) (lf 1974481) (lf 1974481))) (node (node (lf 82209907429036952849072136) (lf 1144003926019784732) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 9298140883638609985564) (lf 101717107859607) (lf 101717107859607)) (node (lf 119860996235458) (lf 84671522357256) (lf 119860996235458) (lf 119860996235458)) (node (lf 14020102025499227422780) (lf 909811794506760218) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50031738707979) (lf 837768497676632116) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094074909) (lf 9371927869829187059758) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 909801898902110216) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3391773) (lf 945853785665323058) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 1117010366271782998) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 88519813742600) (lf 1614019) (lf 1614019)) (node (lf 778273) (lf 111063962566726) (lf 778273) (lf 778273)) (lf 3490125))) (node (node (node (lf 92919001325701) (lf 954852740864573456) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702701) (lf 6346391615862070296604) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330831) (lf 141298250924068) (lf 61029271330831) (lf 61029271330831)) (node (lf 138555110105300) (lf 7453232285785140805654) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 12147990661) (lf 954852741804097566) (lf 12147990661) (lf 12147990661)) (node (lf 3825655849) (lf 6715398556030482104350) (lf 3825655849) (lf 3825655849)) (node (lf 1098997070630109380) (lf 7231763262812585050120) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1056895) (lf 7453367401470543560740) (lf 1056895) (lf 1056895))) (node (node (lf 837756402579759242) (lf 954863187500105782) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228341815) (lf 9372062982216054931510) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 84672461881366) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 9224281872839343685702) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 5829855753602429288464) (lf 30239724216359) (lf 30239724216359)) (node (lf 918844288368394372) (lf 17248337958) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1712289) (lf 6051207674188580175886) (lf 1712289) (lf 1712289)) (lf 3440987))) (node (node (node (lf 614411) (lf 810737553325326360) (lf 614411) (lf 614411)) (node (lf 168229171806259) (lf 7600833263271384809500) (lf 168229171806259) (lf 168229171806259)) (node (lf 999912930287337614) (lf 141300398407748) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872528070710125068344) (lf 7748542320551616135190) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 47832446984199) (lf 918826693899681832) (lf 47832446984199) (lf 47832446984199)) (node (lf 16711622825) (lf 9371783745845017919518) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 7748326140072920563720) (lf 14967038163) (lf 14967038163)) (node (lf 3350935) (lf 801732000519438374) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915343) (lf 1080966176089964602) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325175) (lf 9372081008709192351820) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 10335666202) (lf 6241869853) (lf 6241869853)) (lf 3309875)) (node (node (lf 92919941079177) (lf 8043483056850111528976) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 16778535034) (lf 1646665) (lf 1646665)) (node (lf 16107765928) (lf 6125057700878335901710) (lf 16107765928) (lf 16107765928)) (lf 3506545)))) (node (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 3288719399) (lf 6198808653873847435288) (lf 3288719399) (lf 3288719399)) (node (lf 1486230763086635018) (lf 78073983516686) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8523751535) (lf 882783599672721422) (lf 8523751535) (lf 8523751535))) (node (node (lf 113810124955787) (lf 900809546141335580) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443154597) (lf 8855274910680699322396) (lf 16443154597) (lf 16443154597)) (node (lf 14027399313) (lf 115459526344786) (lf 14027399313) (lf 14027399313)) (node (lf 140204578791643) (lf 7453286331179692605466) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 14563877015) (lf 900815593925050414) (lf 14563877015) (lf 14563877015)) (node (lf 855787295844221082) (lf 7600878309163263246382) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901657) (lf 801715507845021704) (lf 8120901657) (lf 8120901657)) (node (lf 3277079) (lf 7305793456577180106802) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843072142) (lf 1080977171206242382) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105535) (lf 10805641224) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 108863597101106) (lf 17114587355) (lf 17114587355)) (lf 3342661))) (node (node (node (lf 1122313) (lf 734173610343907344) (lf 1122313) (lf 1122313)) (node (lf 104465350049934) (lf 7600770210677578252312) (lf 104465350049934) (lf 104465350049934)) (node (lf 114912724082885) (lf 909815645750247450) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007157) (lf 9002704744784033169430) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559503) (lf 878296495940796446) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642841239) (lf 6346436652957855711262) (lf 105015642841239) (lf 105015642841239)) (node (lf 51132995625029) (lf 107761266884616) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153060609606975676) (lf 9224317877447106904090) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10404369013426366930954) (lf 954862087988478004) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107741) (lf 9372080992216517935150) (lf 8389107741) (lf 8389107741)) (node (lf 51133398212635) (lf 9224470989938833129480) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522845) (lf 891820485741428804) (lf 3522845) (lf 3522845))) (node (node (lf 29139809902597) (lf 1117012565295038554) (lf 29139809902597) (lf 29139809902597)) (node (lf 1613893) (lf 9529729038) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 137452242026566) (lf 729121) (lf 729121)) (lf 3195219))) (node (node (node (lf 110512261243017) (lf 1080953530431176720) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686313) (lf 7526983236581629083676) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 909818394999078950) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554908508340) (lf 9224119716864478986262) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 98966516727940) (lf 981891931754414110) (lf 98966516727940) (lf 98966516727940)) (node (lf 3825639449) (lf 7600869293167915466782) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 639585921259388936) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105599) (lf 891802893555384356) (lf 2105599) (lf 2105599))) (node (node (lf 981886983952621706) (lf 1116992774085738550) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228309039) (lf 8043708259921224646714) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 107762206408726) (lf 138003407855819) (lf 138003407855819)) (node (lf 3506473) (lf 1126008766681956422) (lf 3506473) (lf 3506473))) (node (node (lf 3691372583) (lf 6641512492847125954576) (lf 3691372583) (lf 3691372583)) (node (lf 47834058006599) (lf 17248583748) (lf 47834058006599) (lf 47834058006599)) (node (lf 1597603) (lf 7305586271203111387150) (lf 1597603) (lf 1597603)) (lf 3408225))) (node (node (node (lf 111061010333835) (lf 900809545872900120) (lf 111061010333835) (lf 111061010333835)) (node (lf 102266662445218) (lf 9297933718055750565916) (lf 102266662445218) (lf 102266662445218)) (node (lf 7583965263) (lf 909835981346619425) (lf 7583965263) (lf 7583965263)) (node (lf 16712114393) (lf 1125982378402889750) (lf 16712114393) (lf 16712114393))) (node (node (lf 10256777044239291965446) (lf 981877088682983464) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 67624059232307) (lf 8043708244528061857822) (lf 67624059232307) (lf 67624059232307)) (node (lf 14430134423) (lf 6567779555349635563528) (lf 14430134423) (lf 14430134423)) (node (lf 3514795) (lf 7748515307749944885286) (lf 3514795) (lf 3514795))) (node (node (lf 86441664234464075638292494) (lf 927851485340483656) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 9371806279240076607646) (lf 9372026966613175435342) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 97867541135396) (lf 8389369933) (lf 8389369933)) (lf 3359031)) (node (node (lf 12416524455) (lf 6346391609265000529936) (lf 12416524455) (lf 12416524455)) (node (lf 12101460473106039095304) (lf 693632416597884942) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925323) (lf 7453223274187839537166) (lf 1925323) (lf 1925323)) (lf 3342709))))) (node (node (node (node (node (lf 141837671120900) (lf 3473785) (lf 141837671120900) (lf 141837671120900)) (node (lf 6789194545579406164104) (lf 7526983229984559317008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 747675612126429198) (lf 14027399367) (lf 14027399367)) (node (lf 16980467885) (lf 7305658328797149446158) (lf 16980467885) (lf 16980467885))) (node (node (lf 43432789794823) (lf 981874339165716504) (lf 43432789794823) (lf 43432789794823)) (node (lf 64324987412517) (lf 8855220867485170778140) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965257) (lf 108862456578118) (lf 7583965257) (lf 7583965257)) (node (lf 69827377979483) (lf 738675008666370074) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100066162573463) (lf 783720904101576748) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228341787) (lf 9298140884738121613342) (lf 4228341787) (lf 4228341787)) (node (lf 8191327264458147414166) (lf 738665113061720072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 9002902911963730853926) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031895) (lf 1135017068199903304) (lf 105014032031895) (lf 105014032031895)) (node (lf 499761) (lf 9372026971011221946454) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 11006754852) (lf 6376087631) (lf 6376087631)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 7379400274593406222360) (lf 7449600047) (lf 7449600047)) (node (lf 120410282221707) (lf 945844442500841494) (lf 120410282221707) (lf 120410282221707)) (node (lf 8523735119) (lf 9224281842053018107918) (lf 8523735119) (lf 8523735119))) (node (node (lf 927837190414786698) (lf 963859940924637212) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 34638307680295) (lf 8043699236229295472668) (lf 34638307680295) (lf 34638307680295)) (node (lf 1522266157846528083) (lf 141303619682414) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144052860663447738) (lf 882790196742488090) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1269787) (lf 963865988708352046) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 9371864819434403758126) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564384921) (lf 9002893888271801679880) (lf 14564384921) (lf 14564384921)) (node (lf 3490073) (lf 7453376416366379712562) (lf 3490073) (lf 3490073))) (node (node (lf 270353) (lf 981901277938794580) (lf 270353) (lf 270353)) (node (lf 1515697) (lf 747686057956655112) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 137450899849266) (lf 17114587343) (lf 17114587343)) (lf 3539273))) (node (node (node (lf 40134926016521) (lf 783715955024183312) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 8043618169236979400728) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 747687700647411745) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768820) (lf 7305649325995941199894) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7674638256168252850312) (lf 837759151492251678) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015642742935) (lf 6862963501421172195358) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368595) (lf 134149546344456) (lf 14564368595) (lf 14564368595)) (node (lf 115457138711704186097745982) (lf 9224119724561060380708) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 102814874558603) (lf 1135006073083625524) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685058221) (lf 9372026952319524274228) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 107761669537806) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490079) (lf 9224281871739832057924) (lf 3490079) (lf 3490079))) (node (node (lf 99517413531813) (lf 1144046257687216240) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459208065542299652) (lf 17248206870) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827025) (lf 14093762642) (lf 1827025) (lf 1827025)) (lf 3391829))) (node (node (node (lf 900812294652559497) (lf 734173610880778264) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686353) (lf 9150296715071022415900) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 1157562554328760358) (lf 122609439694991) (lf 122609439694991)) (node (lf 17047683286) (lf 7453367393773962166294) (lf 17047683286) (lf 17047683286))) (node (node (lf 1237015) (lf 774711505823563816) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 7379535385880762466334) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 6124994647185017716744) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 9224281854147646013476) (lf 3195139) (lf 3195139))) (node (node (lf 1279072875734892573) (lf 918836589504331834) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 8523341855) (lf 9371927876426256826426) (lf 8523341855) (lf 8523341855)) (node (lf 999919527894007962) (lf 134150485868566) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 1126010965705211978) (lf 3309867) (lf 3309867))) (node (node (lf 95668787273890) (lf 6420169578360718196752) (lf 95668787273890) (lf 95668787273890)) (node (lf 5839052807) (lf 14094180434) (lf 5839052807) (lf 5839052807)) (node (lf 196819963920422) (lf 6125012664882062114830) (lf 196819963920422) (lf 196819963920422)) (lf 3539297)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 163831125213194) (lf 9297870661063897497616) (lf 163831125213194) (lf 163831125213194)) (node (lf 14027399365) (lf 891790796242821134) (lf 14027399365) (lf 14027399365)) (node (lf 16174915757) (lf 9002758783581515202574) (lf 16174915757) (lf 16174915757))) (node (node (lf 87420906365067) (lf 734173611149213724) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025331) (lf 8043600157037493141532) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448521) (lf 945866983227408458) (lf 14027448521) (lf 14027448521)) (node (lf 1702429936701104186) (lf 7305658335394219212826) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1253401) (lf 927836092177694764) (lf 1253401) (lf 1253401)) (node (lf 8254873627) (lf 8043618178033072422952) (lf 8254873627) (lf 8254873627)) (node (lf 8120901719) (lf 7305658325498614562824) (lf 8120901719) (lf 8120901719)) (node (lf 3408145) (lf 9002920926362240368678) (lf 3408145) (lf 3408145))) (node (node (lf 122608365592731) (lf 1080976071694614604) (lf 122608365592731) (lf 122608365592731)) (node (lf 1056825) (lf 9372081016405773746266) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 108862791794726) (lf 8523604055) (lf 8523604055)) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 97318524477583) (lf 8043483061248158040088) (lf 97318524477583) (lf 97318524477583)) (node (lf 8634058123378647646346) (lf 738675009941438490) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200722992) (lf 1125977980356378638) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 26939175854089) (lf 1080971123422527516) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107957927) (lf 8043744272225569259548) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410953392339) (lf 1157562559563251828) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144052309766652090) (lf 891797395997245466) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 32437673615371) (lf 1135002774548742190) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124061) (lf 9371873826633658515502) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 9002902895471056437256) (lf 16711885001) (lf 16711885001)) (node (lf 3293467) (lf 7748542335944778924082) (lf 3293467) (lf 3293467))) (node (node (lf 1319057) (lf 1144030864524427348) (lf 1319057) (lf 1319057)) (node (lf 2105521) (lf 909815644542287880) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 13154238532) (lf 778333) (lf 778333)) (lf 3342667))) (node (node (node (lf 84122371432581) (lf 837759150552727568) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288670225) (lf 9372062965723380514840) (lf 3288670225) (lf 3288670225)) (node (lf 52232104534031) (lf 909817289648668705) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104933028021) (lf 6567788570245471715350) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295474329) (lf 918823944785068062) (lf 14295474329) (lf 14295474329)) (node (lf 7010591510958326464662) (lf 7822194193255813709854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368581) (lf 6051171642093026263048) (lf 14564368581) (lf 14564368581)) (node (lf 17114587327) (lf 801730901007810596) (lf 17114587327) (lf 17114587327))) (node (node (lf 120407194820747) (lf 918834390481076278) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091053) (lf 9371864823832450269238) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 9530359822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260709) (lf 7748542346939895201862) (lf 3260709) (lf 3260709))) (node (node (lf 810740302977712260) (lf 1144052854756982908) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117111747289221) (lf 11007172644) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105561) (lf 16778215534) (lf 2105561) (lf 2105561)) (lf 3178841))) (node (node (node (lf 5033287691) (lf 878296495538143256) (lf 5033287691) (lf 5033287691)) (node (lf 1378133375436881971) (lf 8043537106642709839900) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 936862535504150670) (lf 97867340300338) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17047404726) (lf 891795196973989910) (lf 17047404726) (lf 17047404726))) (node (node (lf 30238650327047) (lf 819747502097350696) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416622745) (lf 8855274911780210950174) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 675614718278418440) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 7305712385186817523750) (lf 3293443) (lf 3293443))) (node (node (lf 17044242358287) (lf 963872585778118714) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 9372026963314640552008) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 107762474844186) (lf 6241869909) (lf 6241869909)) (node (lf 3195187) (lf 1126034055449444462) (lf 3195187) (lf 3195187))) (node (node (lf 26940786663461) (lf 7600761199080276983824) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263121064130) (lf 2105454) (lf 113263121064130) (lf 113263121064130)) (node (lf 16711753897) (lf 7748326143371455447054) (lf 16711753897) (lf 16711753897)) (lf 3441009)))) (node (node (node (node (lf 2483101701) (lf 3342715) (lf 2483101701) (lf 2483101701)) (node (lf 4094009381) (lf 9372026932528314974224) (lf 4094009381) (lf 4094009381)) (node (lf 7969930299079227113608) (lf 1157540562485264398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957100478636) (lf 801718806379905038) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 113810124972175) (lf 810737553593761820) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702322573477) (lf 7822257242551085383708) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948557) (lf 141300801060938) (lf 16174948557) (lf 16174948557)) (node (lf 140204713140443) (lf 9224119719063502241818) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 84628054252200188107210760) (lf 810743601377476654) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001528610995) (lf 8043618180232095678508) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 9224119709167897591816) (lf 5973385241) (lf 5973385241)) (node (lf 3522833) (lf 1098969576329035814) (lf 3522833) (lf 3522833))) (node (node (lf 8191075032088930599054) (lf 954876381639639118) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564857) (lf 1319041) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 134151559610406) (lf 8523603999) (lf 8523603999)) (lf 3178821))) (node (node (node (lf 2617434119) (lf 878285499884830736) (lf 2617434119) (lf 2617434119)) (node (lf 96768768655502) (lf 6420178589958019465240) (lf 96768768655502) (lf 96768768655502)) (node (lf 51132458688581) (lf 891797393312587802) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974449) (lf 7453178242589612261398) (lf 1974449) (lf 1974449))) (node (node (lf 10035389090458612408328) (lf 756694358199435294) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12416639143) (lf 9371927859933582409756) (lf 12416639143) (lf 12416639143)) (node (lf 119861130453186) (lf 90169080578056) (lf 119861130453186) (lf 119861130453186)) (node (lf 14020102025498824769596) (lf 9224281848650087874586) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10404224882845128286218) (lf 900818892459933748) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8389107765) (lf 9150666020136072118318) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 9224281838754483224584) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 9224317890641246437426) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 1135024764781297750) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1098966828892192776) (lf 1630403) (lf 1630403)) (node (lf 761945) (lf 115462009143366) (lf 761945) (lf 761945)) (lf 3359055))) (node (node (node (lf 92919001391241) (lf 963859940119330832) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702697) (lf 6420178592157042720796) (lf 11879702697) (lf 11879702697)) (node (lf 100948774286038799349235726) (lf 882796790993436705) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138555110105268) (lf 7748380190965030502422) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 14295474309) (lf 954870333990141982) (lf 14295474309) (lf 14295474309)) (node (lf 3825655833) (lf 7379481342685233922078) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 7305550239107557474312) (lf 1761367) (lf 1761367)) (node (lf 1056893) (lf 882795694300626980) (lf 1056893) (lf 1056893))) (node (node (lf 981871590655615114) (lf 963870386754863158) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341807) (lf 9372080996614564446262) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 90170020102166) (lf 138003676356811) (lf 138003676356811)) (node (lf 3309863) (lf 945864780781600838) (lf 3309863) (lf 3309863))) (node (node (lf 3154452519) (lf 6198790635077291409424) (lf 3154452519) (lf 3154452519)) (node (lf 954873085387358340) (lf 11946696754) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1153043564894748832) (lf 6124994650483552600078) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3490139))) (node (node (node (lf 10403045515) (lf 819744752580083736) (lf 10403045515) (lf 10403045515)) (node (lf 102816619602099) (lf 7895981168451274506268) (lf 102816619602099) (lf 102816619602099)) (node (lf 1712209) (lf 1126007667169984545) (lf 1712209) (lf 1712209)) (node (lf 1693423836756377656) (lf 9224281846451064619030) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 10256632915856673923078) (lf 927833893154439208) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16711622809) (lf 8043681222930297585694) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 693629116787933192) (lf 122609976631447) (lf 122609976631447)) (node (lf 3416479) (lf 9224173768856100552742) (lf 3416479) (lf 3416479))) (node (node (lf 52231030431771) (lf 1116994973108994106) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 8855419053356566134862) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 134150754304026) (lf 6241820749) (lf 6241820749)) (lf 3326259)) (node (node (lf 11342766245) (lf 8855139796094808195088) (lf 11342766245) (lf 11342766245)) (node (lf 48933166964805) (lf 17249026170) (lf 48933166964805) (lf 48933166964805)) (node (lf 16644636840) (lf 6567779558648170446862) (lf 16644636840) (lf 16644636840)) (lf 3539313)))) (node (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 3288719375) (lf 6346382606463792283672) (lf 3288719375) (lf 3288719375)) (node (lf 1486237360156401674) (lf 1157559254183215118) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 7584210991) (lf 7748524301755060109326) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198697611) (lf 900827138327379996) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002857885867424759972) (lf 9150422815860589019164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948497) (lf 141301337931858) (lf 16174948497) (lf 16174948497)) (node (lf 140204578791611) (lf 7748434236359582302234) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 119307280507017) (lf 918829992434565166) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004373065261234) (lf 7600896323561772761134) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 103972048106303450790821912) (lf 7305793433487435923464) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3375385) (lf 7453367409167124955186) (lf 3375385) (lf 3375385))) (node (node (lf 1318945) (lf 1117005968225271886) (lf 1318945) (lf 1318945)) (node (lf 1548473) (lf 17248092168) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 111062620389426) (lf 14967070879) (lf 14967070879)) (lf 3342663))) (node (node (node (lf 13745036271623) (lf 878288798419763216) (lf 13745036271623) (lf 13745036271623)) (node (lf 1450033) (lf 7895918115857467949080) (lf 1450033) (lf 1450033)) (node (lf 14027432139) (lf 945844442769276954) (lf 14027432139) (lf 14027432139)) (node (lf 68727597867093) (lf 9224065673668950442006) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114910844559497) (lf 783715955963707422) (lf 114910844559497) (lf 114910844559497)) (node (lf 12819292339) (lf 6641584558137745408030) (lf 12819292339) (lf 12819292339)) (node (lf 64327135158341) (lf 108860778528776) (lf 64327135158341) (lf 64327135158341)) (node (lf 2089087) (lf 1125984577426145306) (lf 2089087) (lf 2089087))) (node (node (lf 10404369013426501148682) (lf 963869287243235380) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685107381) (lf 9371765743541136310324) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 82472901722126) (lf 67626206978075) (lf 67626206978075)) (node (lf 3359007) (lf 9002902928456405270596) (lf 3359007) (lf 3359007))) (node (node (lf 29140078338053) (lf 1135026963804553306) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 10805690382) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056849) (lf 115462277578826) (lf 1056849) (lf 1056849)) (lf 3227987))) (node (node (node (lf 756688309946753156) (lf 1116982327450206224) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879686289) (lf 7600770212876601507868) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 945847192018108454) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114800343) (lf 7305712376390724501526) (lf 17114800343) (lf 17114800343))) (node (node (lf 116558702772356) (lf 1080953531370700830) (lf 116558702772356) (lf 116558702772356)) (node (lf 8120639541) (lf 8043591150937750011934) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 9002650693891923230728) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105597) (lf 9002902910864219226148) (lf 2105597) (lf 2105597))) (node (node (lf 1286173) (lf 1135007172595253302) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 8855364999165921312826) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 108861718052886) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522857) (lf 9224471024023693590598) (lf 3522857) (lf 3522857))) (node (node (lf 3154436103) (lf 6862873421732043227152) (lf 3154436103) (lf 3154436103)) (node (lf 5839069255) (lf 13288128545) (lf 5839069255) (lf 5839069255)) (node (lf 15705063586) (lf 7453160223793056235534) (lf 15705063586) (lf 15705063586)) (lf 3440993))) (node (node (node (lf 1171471) (lf 918823944382414872) (lf 1171471) (lf 1171471)) (node (lf 102266796662946) (lf 7379481341585722294300) (lf 102266796662946) (lf 102266796662946)) (node (lf 5436465169) (lf 909835985037639750) (lf 5436465169) (lf 5436465169)) (node (lf 2040025) (lf 6567779565245240213530) (lf 2040025) (lf 2040025))) (node (node (lf 100615985504407) (lf 1080956280485314600) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124059) (lf 8043735266125826129950) (lf 4094124059) (lf 4094124059)) (node (lf 14967038151) (lf 7231862342004387381256) (lf 14967038151) (lf 14967038151)) (node (lf 3547567) (lf 882796793812254758) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798358) (lf 954873083104755784) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516157) (lf 9372062995410194464846) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 107763145932836) (lf 6241755165) (lf 6241755165)) (lf 3424567)) (node (node (lf 11342766217) (lf 6420178585559972954128) (lf 11342766217) (lf 11342766217)) (node (lf 12101460473106039078920) (lf 1157509776159227918) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16846250187) (lf 7748371179367729233934) (lf 16846250187) (lf 16846250187)) (lf 3252619))))) (node (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 3959808045) (lf 7822131135164449013776) (lf 3959808045) (lf 3959808045)) (node (lf 14564270279) (lf 1157516373229092878) (lf 14564270279) (lf 14564270279)) (node (lf 15772262573) (lf 7453232281387094294542) (lf 15772262573) (lf 15772262573))) (node (node (lf 43433863667727) (lf 1116982327987077144) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136882) (lf 9371729701549977747484) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436416017) (lf 1098987171535028294) (lf 5436416017) (lf 5436416017)) (node (lf 69827377979451) (lf 9002749782979330211866) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117658348617879) (lf 810742501865848876) (lf 117658348617879) (lf 117658348617879)) (node (lf 3959840795) (lf 9371927861033094037534) (lf 3959840795) (lf 3959840795)) (node (lf 1777753) (lf 9224110701968642834440) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 9224263840848648126502) (lf 3244303) (lf 3244303))) (node (node (lf 122606218076311) (lf 1144024267454660680) (lf 122606218076311) (lf 122606218076311)) (node (lf 499745) (lf 9372081014206750490710) (lf 499745) (lf 499745)) (node (lf 8523604059) (lf 137449960325156) (lf 8523604059) (lf 8523604059)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 7526974227183351070744) (lf 7449468943) (lf 7449468943)) (node (lf 129206375243915) (lf 88520753266710) (lf 129206375243915) (lf 129206375243915)) (node (lf 8523735087) (lf 945833994456023054) (lf 8523735087) (lf 8523735087))) (node (node (lf 927837191354318991) (lf 963877533110681628) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 30239992635415) (lf 7896134290838605381660) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823237144659) (lf 141304022384750) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144052860663316666) (lf 9224254827052323602458) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 32437673631771) (lf 981880387217866798) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 8043708253324154880046) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 9224254817156718952456) (lf 14564368585) (lf 14564368585)) (node (lf 3522841) (lf 7748524321546269409330) (lf 3522841) (lf 3522841))) (node (node (lf 1319071) (lf 1080980469741125716) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 1157532865501102088) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 108864805060676) (lf 14966972575) (lf 14966972575)) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 810737552788455440) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 7896134288639582126104) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534087) (lf 801730896981164065) (lf 52232104534087) (lf 52232104534087)) (node (lf 1675405039931916340) (lf 7453223278585886048278) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 936845490254913672) (lf 878304192522305566) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12819292327) (lf 7379472335485979164702) (lf 12819292327) (lf 12819292327)) (node (lf 134704470319301) (lf 137448081276936) (lf 134704470319301) (lf 134704470319301)) (node (lf 14093889002892771967038) (lf 7305712384087305895972) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 120407060603019) (lf 1144013272338382900) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685058205) (lf 9372080995515052818484) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 108861181181966) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522847) (lf 945863681269973060) (lf 3522847) (lf 3522847))) (node (node (lf 95119098552453) (lf 1144046259834699888) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459212463588810756) (lf 10335035418) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105567) (lf 134154512400466) (lf 2105567) (lf 2105567)) (lf 3359063))) (node (node (node (lf 1138699) (lf 878288798956634136) (lf 1138699) (lf 1138699)) (node (lf 8855234388183685070992) (lf 9297870667660967264284) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609439662223) (lf 891810587452260385) (lf 122609439662223) (lf 122609439662223)) (node (lf 17047683254) (lf 882787997719232534) (lf 17047683254) (lf 17047683254))) (node (node (lf 30238650343447) (lf 783718705078321192) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639145) (lf 7527109338470707314718) (lf 12416639145) (lf 12416639145)) (node (lf 14564384979) (lf 7231799291609604079624) (lf 14564384979) (lf 14564384979)) (node (lf 3227907) (lf 945846089083928612) (lf 3227907) (lf 3227907))) (node (node (lf 12684861595) (lf 927843788759089210) (lf 12684861595) (lf 12684861595)) (node (lf 12819325111) (lf 9298239979323086733370) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967331868826) (lf 137449020801046) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326251) (lf 9224471026222716846154) (lf 3326251) (lf 3326251))) (node (node (lf 100066833784994) (lf 6862891436130552741904) (lf 100066833784994) (lf 100066833784994)) (node (lf 12027664488512367419398) (lf 17248698450) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16712081609) (lf 6567734522651896659982) (lf 16712081609) (lf 16712081609)) (lf 3424615)))) (node (node (node (node (lf 1597579) (lf 3244411) (lf 1597579) (lf 1597579)) (node (lf 163831125229578) (lf 6715398548333900709904) (lf 163831125229578) (lf 163831125229578)) (node (lf 13490495625) (lf 891801246435426318) (lf 13490495625) (lf 13490495625)) (node (lf 16980222125) (lf 9224119712466432475150) (lf 16980222125) (lf 16980222125))) (node (node (lf 96216999387275) (lf 878288799225069596) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058227) (lf 7379535384781250838556) (lf 12685058227) (lf 12685058227)) (node (lf 16174948559) (lf 1157540566511796298) (lf 16174948559) (lf 16174948559)) (node (lf 13946306041455445753914) (lf 7453232287984164061210) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 10330428900450345598984) (lf 963864889196724268) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 9372026945722454507560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 7453232278088559411208) (lf 5973401625) (lf 5973401625)) (node (lf 3440913) (lf 9224281855247157641254) (lf 3440913) (lf 3440913))) (node (node (lf 105014031999119) (lf 1117004868713644108) (lf 105014031999119) (lf 105014031999119)) (node (lf 401441) (lf 9372063014101892137072) (lf 401441) (lf 401441)) (node (lf 6376054815) (lf 111061815083046) (lf 6376054815) (lf 6376054815)) (lf 3506497))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (node (lf 105015105872015) (lf 8855139800492854706200) (lf 105015105872015) (lf 105015105872015)) (node (lf 8634058124478159274122) (lf 747686059164614682) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323012656) (lf 6125012669280108625942) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 44531361898505) (lf 1116982328255512604) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957911) (lf 8855419025868775440412) (lf 101717107957911) (lf 101717107957911)) (node (lf 981902380739748034) (lf 78074452492296) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2072701) (lf 9002902905366661087258) (lf 2072701) (lf 2072701))) (node (node (lf 50029859659787) (lf 1144009973803499566) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107771) (lf 8855419035764380090414) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 9224263824355973709832) (lf 14564270233) (lf 14564270233)) (node (lf 3326235) (lf 909824988646293554) (lf 3326235) (lf 3326235))) (node (node (lf 1351843) (lf 981902377450422358) (lf 1351843) (lf 1351843)) (node (lf 2105505) (lf 945844441561317384) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 134153572876356) (lf 778329) (lf 778329)) (lf 3391821))) (node (node (node (lf 92918464454789) (lf 900809545336029200) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703081) (lf 9372080980121890029592) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 945846087204503585) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641074869) (lf 7231871356900223533078) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295441541) (lf 918841536971112478) (lf 14295441541) (lf 14295441541)) (node (lf 1515577) (lf 8043555122140730982430) (lf 1515577) (lf 1515577)) (node (lf 16443449557) (lf 6124958618387998687240) (lf 16443449557) (lf 16443449557)) (node (lf 1153061709118423230) (lf 9224173767756588924964) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120409073901723) (lf 927841589735833654) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 9371900852629469298742) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 134149948997646) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309861) (lf 909835983762571334) (lf 3309861) (lf 3309861))) (node (node (lf 810742502000967812) (lf 1144052856904466556) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284611965122) (lf 17248321572) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1777825) (lf 137455329034356) (lf 1777825) (lf 1777825)) (lf 3359067))) (node (node (node (lf 221195) (lf 783715955561054232) (lf 221195) (lf 221195)) (node (lf 168228903354419) (lf 6862963500321660567580) (lf 168228903354419) (lf 168228903354419)) (node (lf 999913480378728590) (lf 141299190448178) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 2039929) (lf 9002902903167637831702) (lf 2039929) (lf 2039929))) (node (node (lf 47830836371463) (lf 837761900606865448) (lf 47830836371463) (lf 47830836371463)) (node (lf 16711622837) (lf 9150422816960100646942) (lf 16711622837) (lf 16711622837)) (node (lf 14564384919) (lf 6051225685288554807304) (lf 14564384919) (lf 14564384919)) (node (lf 3318163) (lf 7453286337776762372134) (lf 3318163) (lf 3318163))) (node (node (lf 34636696870935) (lf 981886984287633466) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292335) (lf 9372081006510169096264) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 108861986488346) (lf 6241869901) (lf 6241869901)) (lf 3227955)) (node (node (lf 22542605918217) (lf 7822122127965194256400) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661167575234) (lf 16375881844) (lf 117661167575234) (lf 117661167575234)) (node (lf 16644964552) (lf 693632415322816526) (lf 16644964552) (lf 16644964552)) (lf 3457393)))) (node (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 103365905588388) (lf 9372080975723843518480) (lf 103365905588388) (lf 103365905588388)) (node (lf 1663051) (lf 78072707817486) (lf 1663051) (lf 1663051)) (node (lf 138554170245292) (lf 9002812826777043746830) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 113811198713999) (lf 837759151358033948) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443154611) (lf 7896044218846057807900) (lf 16443154611) (lf 16443154611)) (node (lf 14027432081) (lf 1157559258209747018) (lf 14027432081) (lf 14027432081)) (node (lf 140204713140411) (lf 7231925402294775332890) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10330573028833030774792) (lf 819750800632234030) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 138001528610971) (lf 7896134299634698403884) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 7231925392399170682888) (lf 8120901705) (lf 8120901705)) (node (lf 3211543) (lf 1125991174495911974) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104918) (lf 963883580894396494) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564849) (lf 134151224172660) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 137450094542886) (lf 14967070935) (lf 14967070935)) (lf 3260741))) (node (node (node (lf 4764917767) (lf 734172510832263184) (lf 4764917767) (lf 4764917767)) (node (lf 104465417232526) (lf 6862900447727854010392) (lf 104465417232526) (lf 104465417232526)) (node (lf 12249052440094493458500) (lf 891801247240732698) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16174948529) (lf 7748326147769501958166) (lf 16174948529) (lf 16174948529))) (node (node (lf 97316511015049) (lf 878294296917508126) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639127) (lf 9372026939125384740892) (lf 12416639127) (lf 12416639127)) (node (lf 1744981) (lf 91268592222216) (lf 1744981) (lf 1744981)) (node (lf 16980599029) (lf 945840591525789722) (lf 16980599029) (lf 16980599029))) (node (node (lf 10404368998033204142090) (lf 918833290969448500) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094009373) (lf 9298239972726016966702) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978131) (lf 1098953083654619144) (lf 67626206978131) (lf 67626206978131)) (node (lf 3473693) (lf 1125997771565678642) (lf 3473693) (lf 3473693))) (node (node (lf 29140078370853) (lf 1144031964036055126) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 1157559253780561928) (lf 1663171) (lf 1663171)) (node (lf 761937) (lf 13288456262) (lf 761937) (lf 761937)) (lf 3457359))) (node (node (node (lf 110511187435657) (lf 981874338628845584) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702673) (lf 6862900449926877265948) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929465358) (lf 891803990382395425) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982617780) (lf 747680008897871894) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14295670941) (lf 963859941058854942) (lf 14295670941) (lf 14295670941)) (node (lf 8120639543) (lf 7527055295275178770462) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587207) (lf 7453124191697502322696) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056889) (lf 9224254832549881741348) (lf 1056889) (lf 1056889))) (node (node (lf 981886983952629915) (lf 981884785264377910) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341791) (lf 8043681238323460374586) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 91269531746326) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424553) (lf 9224317901636362715206) (lf 3424553) (lf 3424553))) (node (node (lf 3691323431) (lf 6346364587667236257808) (lf 3691323431) (lf 3691323431)) (node (lf 954875284410613892) (lf 13153894433) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925315) (lf 6567716508253387145230) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 13624270987) (lf 837759151089598488) (lf 13624270987) (lf 13624270987)) (node (lf 837769598330101922) (lf 8043555121041219354652) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 5436465229) (lf 1126007669787672644) (lf 5436465229) (lf 5436465229)) (node (lf 13872528070710125068344) (lf 9224317875248083648534) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10256777031044749778950) (lf 954855490918711336) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1531963) (lf 8043699237328807100446) (lf 1531963) (lf 1531963)) (node (lf 14430134471) (lf 9224065665972369047560) (lf 14430134471) (lf 14430134471)) (node (lf 3449251) (lf 7305793449980110340134) (lf 3449251) (lf 3449251))) (node (node (lf 52228882882575) (lf 1135009371618508858) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 9150666037728258162766) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 137449289236506) (lf 8389369941) (lf 8389369941)) (lf 3391797)) (node (node (lf 97318121824393) (lf 9371648630159615164432) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 1157507577135939598) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549610152) (lf 7231862345302922264590) (lf 136355549610152) (lf 136355549610152)) (lf 3178869)))) (node (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 6420169582758764707864) (lf 7449485359) (lf 7449485359)) (node (lf 1486237360290619402) (lf 738672804677034006) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 69826572574799) (lf 891790798927478798) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198828687) (lf 918823944650850332) (lf 113811198828687) (lf 113811198828687)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 1126015366369067090) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204578660539) (lf 801725403449671706) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12416393353) (lf 927837191689322542) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 8043618181331607306286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384981) (lf 7453367386077380771848) (lf 14564384981) (lf 14564384981)) (node (lf 3408153) (lf 7748515314347014651954) (lf 3408153) (lf 3408153))) (node (node (lf 270367) (lf 1135020366734786638) (lf 270367) (lf 270367)) (node (lf 1548465) (lf 725157614459142152) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 115460666966066) (lf 14967038159) (lf 14967038159)) (lf 3424585))) (node (node (node (lf 13745036271621) (lf 756694357259911184) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288719405) (lf 8043492068447412797464) (lf 3288719405) (lf 3288719405)) (node (lf 13758980293) (lf 88521021702170) (lf 13758980293) (lf 13758980293)) (node (lf 68727597867061) (lf 6125057705276382412822) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 792721505079378056) (lf 810737553727979550) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 100617327796375) (lf 6862945487022662680606) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544200349672429731908) (lf 111059801817096) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69827243663455) (lf 7305658340891777351716) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 87421711769739) (lf 981883685752750132) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685107373) (lf 8043618184630142189620) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 90169483231246) (lf 52232909905995) (lf 52232909905995)) (node (lf 3408159) (lf 9224263857341322543172) (lf 3408159) (lf 3408159))) (node (node (lf 1315075283132653572) (lf 1144034163059310682) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 42336097181701) (lf 17248141326) (lf 42336097181701) (lf 42336097181701)) (node (lf 663585) (lf 13556891722) (lf 663585) (lf 663585)) (lf 3277139))) (node (node (node (lf 900803498022609028) (lf 1144003925214478352) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686381) (lf 7895918118056491204636) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 91266847391777) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114800311) (lf 801723204426416150) (lf 17114800311) (lf 17114800311))) (node (node (lf 116560313417880) (lf 1116982328389730334) (lf 116560313417880) (lf 116560313417880)) (node (lf 3825541145) (lf 6863008537417445982238) (lf 3825541145) (lf 3825541145)) (node (lf 103366625961301253300994070) (lf 9224011622776840503304) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105593) (lf 9224263839749136498724) (lf 2105593) (lf 2105593))) (node (node (lf 1279072873855819802) (lf 1144014371850010678) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 8523341879) (lf 8855419042361449857082) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 111060741341206) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162411) (lf 945866979804856394) (lf 3162411) (lf 3162411))) (node (node (lf 3691307015) (lf 7600743184681767469072) (lf 3691307015) (lf 3691307015)) (node (lf 4899528711) (lf 13288874054) (lf 4899528711) (lf 4899528711)) (node (lf 909383) (lf 675618016813301774) (lf 909383) (lf 909383)) (lf 3473761))) (node (node (node (lf 25840603766799) (lf 927831143637172248) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 7600842270470639566876) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 945864778902454305) (lf 5436448841) (lf 5436448841)) (node (lf 2039993) (lf 7305649328194964455450) (lf 2039993) (lf 2039993))) (node (node (lf 118208171548823) (lf 1116985077504344104) (lf 118208171548823) (lf 118208171548823)) (node (lf 67624059232283) (lf 8043744273325080887326) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976533143) (lf 7305649318299359805448) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 9224254833649393369126) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550798350) (lf 963880282359513160) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516153) (lf 9372081009808703979598) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 108862657576996) (lf 8389369885) (lf 8389369885)) (lf 3522871)) (node (node (lf 11342749833) (lf 6641539514444890226704) (lf 11342749833) (lf 11342749833)) (node (lf 119310502125765) (lf 738668406630522894) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175161549) (lf 738668411596603406) (lf 16175161549) (lf 16175161549)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p31684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421c28b8b6d0a1a2e142d7871f210a292c16e87890e7e1b745c8833b03421b445e280ff02022c2437b835d0722060412680ad161e016c5ce50878db61b8436f8b8f05ba1b745c8863f0ffe1b4433b442388460042842c2dd0342146c0894f718dbe1b6c7b847598fe21d62833c1a320cd420e40187208f171e2c1c850818dea1ffc33b502fa05e0e42815c1a3022e02d4800c72110061c3a5fecb8101ae2d125bdc6dd0db61b845c886df171e18f431f8b8101a22d123bfc80905561bf43bf477b904e1dea0b1d00102c5108e37086db0ba20ebc1d683a30886109403b807908462e2c061816920562dec50a8ab7161202040948bfca0ff0b8c339811720fb201c83dc7e30e4941e603b8010a0ef04047eb5075867605925a9c63f16a541ce36f86dd0ca541c62e080b10df21f7a837c73d0fb141b62e087118e42200c3ee46f98df21c42835c7eb0e7b209c39e5069829a0042828c3b320a1419e08b905f02c941960ff905a96e70ecc5b94b718dbe1b745b85061875a1b8436e83a30c324184831c29b042d41762a39044a0b706bc0e64ca581ae194a631c6e10dbe17442e684150bdd2dce268905096e30a5c32a4b41881e0f4a4b0c3c912c2070238ac6fd0e292c9637086df03ea17c20e2cb250dba1b8430c86df038a416a592d05d0dba1b6c4c986df16e22dcc5a090610c7e416c0e681f5194a1b6c1d6839b0466318c1118b24a0b71b74370905b0c31418636f86dd0ca9417e399881b0e3d1fbe37c87eea0bb1b7437086190042416e1d683a3042d416636f90578db6199a82ac8050f431fc43d050538f3e200c3f6475d8dfa1d72828c02307ad413e03c8010a097144c33b4cad8ffe19d2638c251091218c25a9c3350d692d3e19d857f0cee1ad45a6c7ff1033206c40c4b4b8dbe1b842f849618e9e1e663eb87988def1bdc36d895f12c2177259ec6fd0e4d1de612786308def1b6c36f8b530dba2d544af86d1209606d40108b4b167a073c31f833505ba181c1448b4d0ef215ec37b881d0d692d2e8258cad0bf217ec36d86df16a61b8436e8b550ba20e8c1cd8293063a2d2c638863d169e41348098619038b07142f8504d8dbe1b842f74cad8dbe1b7414d865498e332b41848c70a0971b6c36f8b530dba2d5437085d1075a0e8c10b86130c3217ec2f784430796194c5a7863d17e141260d9831904f9411e036841aa08b0c247cd504380ea056a820c31d02b540fe25587bf800a1efc3f486eaa07b0c640a9503b8306055237fc80b0dfd40e627c83f0a06f01d400850358a8612a2819c6db0b4a1752818c36b0296066253dd031065e0cac53d503194de0ce454f502fa0061e2a80bc493202d40b68008164a0570e6c2e381989ffb05140084147828e0042261c5c11ffa130a813c5c1204e1b0a814c5c11f96409e41287d8a02b06a480a502386de408a812c36f0cd920061c8878b0dee200433a502384aa40860f18238a03f06a41a08367076140761b7827b2009406e2588564a033020c0408a34a02f0f2c20a50158b321752805c3b3091a166480585d50842149c1eb50138796110a520ca3b00fe2902808c7890721402e246900b0ba9403e1d983d49ff33fe41c8500d835e06c4102500b87fe11aa526c6d30dae2932804c30904e5401e37e87e4a00b078c1664b118da61b5c58850038dee2002800c5c10e66206c3ed4fff835205a27fec7db0f8b206c3e247e18df61f842e047b38fc61eca09ac20702693fee1c88fcb1ff31e1c412c82710493fde29380e08e2f203438b4ff5840a07a60d881e89dd33ba42a28ee48eef206c3bb4ff389521ff609e87bd0e531ff439443158bf2185a15cc315057209f25e7c25b068a07145e78bcd07613fc612d8345038a085a7f7c1ab1fae17341d84fed90061de27f5c34505393fa617580da9fcf17e42ee4193834e064a7f2c2271de53f8e1b3831a9fc30ed40084fbf87663efa7d3c4ab1f4e1c5a7efc72b1fbb1fa43b14fdb8526036a7c1cf8304193f660d5852f02453f5e0d581229fab004c0084fd3883a3f463d387bc9f9f17846d04fc986763f227e6c7fd0e0d1b1e369858d0d8d0fae1da83ea9f971b4c3634fc98daa15fc1c881650f123f1e40d87329f8b1b647e1c62f1f830e443f787f10f193efe26484b29f7b1ef4407c7fd101d3eee41387c69f731fac3dac8270f690fc61da83f09f6f0a6c0e7471b8fd21c6a7dac6e10dba1b6c5bf862116f13ece1d6839b04653ec62e883af075a030a7c6cf8d083d3ebe03786ef1eed1b9e37380049f5b01cc20f8f83041d1d9e0358221041d1bce37987668ddf1d94376c0050dde1bb27d5c41f1f063dda382c80d0e093ea601080109f4f20343dd47a78ffa1e9a7d2c01903851d8600c86e98ec206fc374874a8ea31bcc3a84fa38e921d7a7d0c7950f713de60028f7903853e7e1388f999f3212a23e0c7d70f813e763f487be9f3712ac1398f998f821f5c3b94f978ed61d2640587489f2b0a141384f93804613240714f918fd21dc27c7c41d1f1b00143d38f8b8ffa1b9a7c4c07308393e1e00c81be9f0b1b7c36e82950ca93e0e3b287ab8fae1eaa3cac80b0f293e0636f86db09ee19927bfc6e10db62cbc599861f083d3df60e08f7b800a3de63a4880b0dc53dde037820e9eeb1ff43b04753901a1d4a7b9c06f0446083a7b8c2c10ccd3dbe242824f0c5d) (ReplayFast.packedGroup 6 0x7ac3928c1d180e302c015801700961c0c3c2879b078e12f45b58c148e4b1b8436f82e10be210041f98721021a2c240da802703d6035436e86db0dbe2e4c1d4839b17b62fc400b804b0e061e143cd83c5078e10c43208a15179e2d1a390c6dd0db62c242e883ad075e2adc0628a17149e010458981f50db61b742e883ad075e2adc0628a17034a292c07286df1726146c17181130e42200c38787250fc61fcc056848904a21b441cd862f0cae08e459d822917a5292e58486db0dba17441d683af156e031450b81a505c20f642e685c707520e6c091819b149e2c2c021804116de2c4c5bd83e916fe292c0408bf701ce40845aa4b7b8dba1b6c36f8b930a360b8c5c380e90b1e044c38e8b6d904e1f1c2714b09956e0b8436e86db0dbe2e4c1d785cd07522db40918a4f0a360b8c5844b6d96da2dc6200904c96db2d145b5c4f908492d165d380d5176e1b7436d85cd1762134c25e8b82961302b436d86dd0ba20eb41d78ab7018a285c244825120552ade170840b20990b861d6839b0db61b742e883af05c2031450b85c708e208dc52545f78f261e92170c5f716122d1436d86dd1f62285c0d2803b05c21f8c38980b485c31b6c36e8fb1142e17dc584803b0dbe2e4c3ad8ab703a207f458982e103e12da62bc9066968b1b7436d80ad075e17441d684890186285a584c0ad0dba1b6c12782511626016450b45f78db61b745848a4f0dbe1b842fb81fd00aa285c55bc5d10b8e0eb41cd8ab69613043400d8fb100bd2ade238823914971b7436d8a4a939f1fcc354c7e30e25195e12884890161109636f86db0cc9035606a9061156e109400d86dd0db6273c268840f07a9109603d86dd0dbe2c2463140d5a0c22dc42e8865709a2110c30380d500f62d1206ac6dd0db60ebc2e383a3073601dc2128079063606640b48b6b0d52035455c46578dbe1b741d683a320c6195a5a2c6dd0db627344e780110046006c6314b0f8dba1b6c4e689cf00211bee2bf86fb20e901ee36f86dd00f6418455b8b0989a2194a55bc5d1088617ec211407b80f60ed41d683a3042e2ad60d78fa89543208439cc7e30e711e263c48ab5154204c453447898f122bcc0948b648e8f0ed42ee46fd83660a5c13d46778dba1b6c2e385690bf21a92213c6fd0e8d035636d878918860c24619407b80f601dc06a44238dc21b74309407b88461b8436e867700f62854213861294972cec5bf8083177d285637086dd0c31271e7e086308f1304ac0938b068cef0eb41d18217164a0e8c1d682171f0a108c1cd831b0db601ec2fd86e10dba184421286a9046e19da37ac30d041919de36d8bbf17a62fd45e58221061a2c8a211c07901ab1744830844309a241ca069c40300bd02b633b8bf10dea1b6c37080ad156e271436e89c70dbe034c06a84230cad035636d86e1015a2adc06b907281a71b7c36e80d301aa195a37accad0cef1b6c37080ad156e1b745c886df171e18f431f8bfc815b1b7436d86e117221b7c5c785d1075e0eb41d483a3073602b40728789018e3fbc50a8a4b0cee2e740208b0f20c22fc431f8b450d433fc430c46778db61b7c3708b8f075a0e6c1d183a9015a03943c48fef14960b8c28d85d1075e031c50a86770dba2e4419d857f161218f45c086a120262db402186f496131b6c36f86e1171e0eb41cd83a3075202b407287891fde292c171851b0dba2e443688b4e8f131b6c370803b0f12292c36e8b910afe0cec35086df171e146c61446f583421bd23c4c6a10dba1b6c3708b91067615fc0d086d116f51a8633b80ad01ca1b8436d85c7075e0e6c09281971612049c0948b69171615a43508788995b41845f84c2983420b8c37ac11720be058233bc6db0dc21bd433b8079138a271c399c01b00211bd637086db0cee049436f8b8f075a0e6c1d183a9015a03947f78a4b05c6146c36e8b91067615fc0d086d102c21ccc37a8cac978b085c3094b858046004233bc0ad01ca1b8436d85c7075e0e6c0cb8b090cee2e2c0948bca8cef1b7436d86e117220cec2bf81a10da22f1433b8a4b16f72dec0b086fb8e721bec41086b48cef2f1436d86e10736171c05680e5075e065c58486dd17221b7c5c780e9170a19dc6148b81095a159c2fe86a498530b8c28d833b0afe0684368863d02c242043994bc58db61b841cd85c7015a03941d781971612049c5b486778cee1e2636d86e1138a271c2ee46f7867615fc3588b4d0ce519de1d1839b0bfa0c82056c0ad0dea1b6c37087330dba2e4419d857f015f06840b240ad8db61b840d086df171e1c7c0568a4b0a360b8c08940ad8db61b840568b450ffe1b7c5c783ad07520e8c1cd80af1fde03445c08513178a0b84587805b209902be36d86df0dc217441d783ad015e2854063805500ae17da057c6db0dbe1b845c78789170a14343ed873f0dba2e442bf81a10da219dc1bf82d70dee03f408c8b090b1e17040c080af173919de3ff86db0dc21b7c5c78789170a143433b4bc58db61b7c3708b8f0cef1b445bd86768f131b6c37080ad168a1ffc36f8b8f0da2040437b82d716f603448258b80815b1cfc38f86dd0db61b845c881a10dbe2e3c2e883af075a18fc8428a4b210e16bc2868513170a2e043c480ff02022c2437b835d030201f406180ad14291e2637086db138a271c61480cf20c2108e2688422815b1b6c37086df171e)) (q (ReplayFast.packedGroup 6 0x546914c43896e12a2619c40107d906fe0f781be9853007c8074c1d802a2e1a60ac4d517e9302e38b80fa97fb1d141c84bf7836617725fac40107dd2fc617b815297b7046400d806297a70a141374bcf8f2a00125e5c27f05ee09da105c22104152efe0f981c8976f1c6c3754bb1804e1bb25d3c6ed0ee609ba5cec6f10f5a106a18bc313062e0ec25c9c53101c11ffe3ff88190d612e4632387db0ed506fe00a81be971f0a7c0f44b8d883e2e2e26a8b89888a0fc2401c54507da0fbc22284d5083e3f443fc41c38dce00147ba8749041a070c17b8802970f00a437646e983d2079c10c81eb0dd11d2e5bf81c3053e1d2c0f48f750432082a5c1c0730a8a1fe418387bd1f363dd414f820f043207a25c0c3f3088a0fb2374c6e904152dfe1378f970385202e039880a96fb0c1c5a24b6983d608640f24b53876617725a7c307148309c4106827f0422073a26fc36109bd209e18c827a9037129c7d083c8901b06bc2ee480b8a8a0c1c20f82730eea1eb2401c27f04f51fe62a284aa8fef1fbc3ec47f1834240b237bc6d50ded0b860d182e08df7068437d47e98daa2d3a3f3c6d720fd1f96173901c8fc714545b447dfa03229023ebc1a11f910fe623f83f88e071b5438147d58dae2d4a3c9c2e7200919d636b86748ce31b5c3384161834205820afc1a102bd1b0e36986c28d8b1b4c36246c18da61b02339c6d70ce502d60d280b481630694058462d8db218b2318c6d90c61045e0d181168223068c08841138346044a087c1a3021d04560d181148d631b5435846b58daa1ad2359c6d50d651cee3c9873a8f471f8c3ea47858fc61e8a3a2c7e30e891bc63c286f08eeb1e143ba472f8f0a1cba396c7d70e591ede3f887b68f631fc43d847698fe21da22f2c8030bc91f2e40187ca8f3f200c3cf477d90061df23e8c81b0fa11ebe40d87ae8f03206c3c047cf904e1f3a3eec7e90ff11cae3f4872a8e032034380451d901614723edc80b0fed17963f385e48b831f942e047d98fbe17023e6c7dd0b811e3e3ed85c08f1b1f642e0451d8f9a14721c8c78f07211b8e3c68390800b1b8c00246f18de20012372c6e5000905ee0cf817a82fb067c0be417f833e05fa0bcc19f02f102ce0d280b28303067c0c04779890a1de2390c5a30e411c4636e8710942b06b450a4713835a1c4a1eac02507a907360d781cc875f0cd41d74b7b80423eda32bc1a50cad2de636c8c7096ef149c80b4b6f834e40c25b5c49320250ae60d882b896bb1c9c7da40c7835a031a060c1ad018102fe0d680be818b06b406243d387660f4a061c1ad018510ae1db842a8337069c0cd4197834e065a1e8c3b307a10f5e1d983d689630ee425844af877212ba5aac6d91edd0f3e1d983ce87df0ed41f743ed876a0fb2259c3b9096512d61dc84b4885f0edc21741e583620792214c3b7085110b61db842c84fb06cc13e41e78362079a0e5c1af039507260d781c8839f06bc0e74279836609e213bc1b304ed09ee0d9827a832b069c0ca4199834e0662367c6db0d9d1aee36e86ba8f8f06b43e3466b876619aa5a3c34b1ffd1d5e4018756968b09cc3b8820c8f230e442e090070f211e1e3c3839096830e443c98790967709cc10787719fba1dc2239c183014511b60c19042847711cc2e2846c846b08d41cb823a8e0f01a43834b29853e09ca375c6eb00092c8e05686e10dba2d743438b789627032408248118fd22042587c6e10dba02b45c4868716bd2c2e0388549083d2c265be8b290c422dda55cc0731f552ade3498fbd0955293e0c1810a94971a2c34480d4942f1b6c06a8b330d122c8a393c62b0c4602b2383c16d005e022c0028f8b0e0d17de2fb87268ef31b643bc4a1584ba030a15dc1b3057609f41b581048f8f127413280c48e4b124c2ea462f8db218ba390c1ab01fe066a389c49b01851c4632886ba8e070cec35946d18e7a1c72335c01f16811736290859f091a175227cc5e70bd2018226fc19f08ee021c212c5c120de06021fcc511077a0fe20e6c021039905960d2857d02c90ebe36a85770c861ad21d4c3b9099612ca170c2e30a361704388811282d3015405040d585c2006c2e881690752110c06a8077161d0ea636e82e10dc20eb41d18619042e07fc5a542e18db61b742e883ad075e031c50b81a501aa01f41d480ac82d31b6c36e80d500462c3c03a83a3075e05a455c85d1075a1b7c37082e1018e285c05681a100fa0ea63688c710fe61f8c389865685c3103c2f74123842e110c30c40d5977e0b8436d86df075e17341d4904d08160354091842501fe03f4335442585c2413420583af0db61b742e883ad018a285c1cd8b0b00fe2cec11c86dd0db62c2c82682e10ba20eb41d7840b018a285c0408b7f07d20ea42e680d50246042c03f8b3b03c62d2a06ac6db0dba17441d683af05c2413420580c5142e100438180d50b9a0ea41d18a4f084a2d1426980410e422c4c14e8f710409109636e86db0dbe2e4c527851b05c60b84826840b0ba20eb41d780c5142e06941ec85c70736128421280e509f240e40898b87020e1c740cc88270f8e137c2c18b8d0aba11ba212c6db0dba17441d683af05c2413420580c5142e171c1cd819b161602045bf83e908491c8636d86dd168e035436f8b93170619045f84703a09a1c840868a4b16120b8406a86df0dc20fcc59284010be2) (ReplayFast.packedGroup 6 0xd840c050bb890615d43e64435886610d43e650b985c619ca85bc5a9033542d62a384a8a167149c28f83eea163129c7d0cfa1078d1c461a48710a15f01dc231842aa15b17f42ee50ab858a07a2854c4dd094d429e24d85f2a14b07cc00e901d20b6071c03dc1e706de0b9403d50a385d2079a708ce112146113c2288f24a1473cbc2258f28a1430de42d481989c270dcc3674e119c2a38442248e12a13b095c04b80c2a0bf0fb41f88f998b2e3e6282cc5a32121415e2a18f8aa09b00740f981cb068a416a5dfc01d177d41162d286cea03f0bc408250158a863e02805c5990b3e12d27edc55b09693ece0fe81e49f3314843924f83889e107a7c0c41f1fa212aa7bfc7a7208d329e1738c96993b0dc408185a30335325e12d833f064932560d681ab003a07cc02e4c8f804206a40d58fda98e71f0c2534c6f80d61bc2635c31d02a5291e01180dc947b06a40d580dc93c306b40d381ab148e27840408a3c98d3006c02e4c658b460652629c51f180f167c1d84bed8ab610b25f0c4fb09612dc61a982d120212d9e2bf88191f8e1acc18681609543058455086b296bb0b7431f86729697029c05285a302060dc403a8196966f10fc84e4b3584ca031a599c5210a5e0422597c50307e12cb682f811283f707ec15a81e680f701ec826455180f6154218bc07b062d1c9603d87248b9b01ec2e64b2b80f6402a594c07b2029175603d901e876301ec2ea432580f60ec2191c32307260c9250bca1716092a7e0948a9e964b16541b2902696430d943624acf904a1b12552caa515ee049c5ac4ac58abe0552529ca53159e04ac5624b1f895a159258ec5d90d46053c3524b198e720582587c1610cae1be439b4b0984322ca2579c7c10951108e20f844508460fc2559c30d041d292e26483d688e701d42394a1796c6049c559496186122cea401c74903811d862a284a88e4f01c420f43c580320f12370c4bd078d1b7e7c8826e8dbb01cc7c18f888db71a1457946a180e2200a33bc02307a5174641286c2838f00740e3416383420cdc0b145c782fa109c2e0442389aa12aa20dc0190791078e37c8742838f07cc0e5407b8dbe1b842f8807b038e078c82b43ad9f42129a1d1c1e304650e6e3ba8f94838f3ecc03d41c58dde083a0a8c1b10bb9048e00c896080f701ec2fd8b5d076a0eb42ee40d580d21bb2056c92f0c3e24a203dcb71024602b403d8b5d076a06bc2ee85f90bc22c9463240ad80f62dc45ae83b50dba1b6c64a8ca718e617e435282f7015a203462940ad80e602b421182110ec20832056c1eb169501ee5f681c700f61a0c5ae83b50ba2171c056846f01aa1c9c0e2815081ab2d7403d85c70d061b8436e80d50c3e2cdc342839b165d03565ae85d10b8e071c056846f0d062dc41da80d516390e6e7c08562838f01ec34186e10dba0e8c1cd83210cee071c525868516ce188459041c78dba2c3c310841b163d02b605681b316ba0ed403a8011038b2dc406a407b96ba3e04341839b0746285c19080ad0d4209d42e3856303662dc45ae83b500f601d400880d58dc21b742e884430246071c30c407b81aa2dc45ae86db0ba2171c2378b0905822cac5998b19165a110c03d863f038a106464b4b3190321e3a350c0ad16e209e45a586e10dba174422186a08c372de44e786568837188459840ad8d060e8c1cd831d16ba1b8436f86dd0db6171c50b8f8120b219942b1829f09aa106c6348c8f208a1a14056861b166d285e3418b5d0b8e3e042b180ad142d106e5ae90590db61b7c33284d5053e3e0437086dd00e62cd464e8c6b06122cec5a282730e4e08443b986190f5610c420d4b3580e6150c8228c6f09561ef43d3841f0e4e3dfa584cb350dc21b7c36d8b088c3b150c255441b80e6106a056c6270c3a02b25b8cb7116b92cc63438b30978b10842b141c7838e2d2a5bacf9904dd2d765f685df17c12cae1138223180d2c9e3f7882c875b1b8436e83ad074606bc2ec8bc4964707cc0f2415196ba1b841d1839b0c421a144cd8b2302a22dd258ec6dd16561b6c596891f07460e6c3438685163a2c9c0a8c32102a2004259ccf75041d2cd639386e10dbe1b6c59a861f1671427e2fc880c82471b8436e85d1075a0e8c091509d8bf610aa84dcfff068e038284cc3411ffd425e04f9090a12b148c2f75093846a08dc12a81e6a1230dd40cc508f8152028c846c257018d422e10c8b8ea1130cbc358881920213e5e14f8f96a10f0a7c0f350858dde0832840c1f5203a079c83fc219053e2cea3d1c29304f51e0e187854b0f461e0a83ac55f096941ce19e831aa0df0ee481b50638dd61cac09b50618abe1ab2826c34504a60ec25f3cbe717ca0ec2328c6510d55192625e8648a097400c33950398422072a13bc29f04ed40c624783ec9ff33fe4362502d852a09e255ac075156940ae0ff840b0be5408625383f309aa0fba80ec1f503c92ca659481e8a0330c1c59d4c29881e30a280bc01700521b9a809c6e71f561e9c5c0500784e640167c886ea9fdf0dbc11b4fdd860e09ca7e4c40507d9100e20183ee9f8314d42188f88979f2f3c1e44fb78abe12ca5c0cb81083515462a885d49f6b131c2584fb1802e32d27d5cbcf07893ea60fd82b303cd3e5e13f826e9f17107c7c2cfd10951318e00c8c629ee307e40f24f6f869e1aaa656c0271bb131c67e8841e98c7))) (q (q (ReplayFast.packedGroup 6 0x294c3068af70c162c1450b832d0db61c0c410873902c90b860d3913702ea049c1968a3f033a06a41d082e10b5e143c28a851b0a322bfc57e8ab115ea197489487891682449c34191110c961aea170c1a7226e05d40938a3f03520b8416a82e305b62b8c5588add0cbe1e241c48a17160a44443818817104a1b0c2c6866115fd0e261d0864d06ff43ec35d42e1835a069c89b8175024e28241968a3f033a06a4371901107221fbc89082e1223e0dfc1c48791160a15f45528609138e2aba1c4d13702ea049c0d38ac115ea0e2431785eb155d0e2603e81a7226e05d409388d911b617240d485d30732114c57d847107d22bfc2c68b0c86ff06740ba832d20220b840d681a7226e049c3f48a0885c306b40d3913702ea049c504832d0352120c2448aa5155e18245b38a1682eb44dc0d681a7033a06a40d58aeb148a28448a7837f07121ec455886d70a3605d487b913f0f120d9417087d716bd1fa637187358df202c20bac1ab148a1ec455886d7035a28440d38aeb12de25c489b819d07421fa45af81750e691fa60d38aeb12de25c489b85c903520e643f48365161b1e243facfe70d9d1fa60d58a450f622ac428d838906fe453c0d68a11033a1f5e36b87e90ce62d8c404860b1682092458a47b187120dfc8a781ad142206ac5229137033a44ac33c8b97138e2d7c2f485e7161a01940208bb487130dfc8a781ab148a0e3417182db15622cfc1c4864d0df6285a1c4c1ab148a0b8c55882df161a0e244b78971074217a47f38b5f0d761fd450b437f92de25c41d0863b06fe1cd65b184399fce1aea1bfc1ad142210e458a8249035629140d38aeb226e15fc39a8ab10a360b8c3eb816f06fd1cd60d68a1108722c5412487f516be1b548a781ab148a44dc0ce912b0bd2179c5868b5705be44841c84439a29e06b450881ab148a069c575913722a2285c36a857f08720e241268251161a2d7c2f4860d15622d6428d8483015e1fc439a81712106044a21cd151142e15fc0d68a11034e2bac2e485d30fea2d7c3068b5909062d2437c87b1016210e403e808116b52d260d68a1122a2285c3fa8b5f0c1a2d648a7873702c91fd62bf86d5229e06b450881ab148a069c5759137033a06a40ba8489156244ac5bc87f30fea1fbc3548b4116920b545868a8b0bda197c5ab87890a3216543ec5151a29e182c3078b5f16b215f48a88737015d45460d68a11091209442e485d30df21ec43f78657087218bc03e844f16b7105c2378b5aa29f0cdc19d8b63162a18144b789710bb92cc635a84831661271e1288489138d2d863048af08fef12243fb8b789603120c3c787af08711dde0d381a9226e43dc89f878914c20d5c51f863b033a0bfc888830b0c9a2a2416d90110eee0a1a557c1a703522abc0938b009693010405a4ab1a26e2ac45b04a17a26e069c0d48a1695bf0d643614ab1834e06a45584a8ba26e069c0d48b4915be04a4545514d83623f9a61bc5df186d452e27b84b4a28f06b40d39146a29309443175147801e028a5bdc1af16f545160d681ab2287103c02f513580ee06b40d39134a28307fc0e5513f8b920e64367513d8cf217ba89dc6790be144e66178b07858207a2400c2e30a36200236dc6db0d121a1c58346db8db62baa89bc1a70352055c5e4513584320282813c19d204d44ce0d481a703562864287851b14be19745325131967a045a897c489090e2bb42f38ae49643165459042e184a20e44354907b0cae05b4089417584a2146c171833b05c205d40b8912d872241ec08942e1867615fc24482510a360b8c3c8816f05c144ae0d38aeb03520d941ae87890cbe2d22890d07b0a324482894c1a705be17b4560512790621b0a892c65f0f11447e16f911ea2470eac1cc8232a243010c08b511f808209345968116a23b1f3488dc7cb09c144660d381a915de04a454e4a9f834e06a454f4b03834e06a40d58a23025228da558cab1024e2c0a582c1270afe2c1251fc1a7035206ac51f81271459445e37c86e2a22b1e1c3bd82aaa227039c16a8bfd030144460d381a90d161a1c50b4af1834e06a43428a9f953e2bc2887c3ed07e20fcc26a90b0841701ac105510d834206940cf89e300ae2962885c5970a09442608185a3032d441e03486f0a20b10fc216510380de1bc2880c3ef091a0fc287fc00102da03d287ec34d04a6085a87dc5f90d591ff686385470ff943e6216848b085d43de2fc86b70d5543d6013844f1f1943ce3b787bd04e212a413f84b701c540ee003903a994f0d9c0e78ca720b5314e24584b518a612ca1eac3b307a93ef62548fbd0d2143c62cc842ca1db435487690ef8bbe2fa2876d0cd00ce43845ef50eb834e06ac28181069477069c0d58a3b01d62be2874c29d01bd439e0d381ab05960412872c4dd054e3e6a871c3f321a143860d681a721bf118c05150dd87e6017a86dcc59190b178c2ef8c6098b332142f08c58982301cc0358c10a1b3178460c4c3b80e601bc61d50d78cf2195286ac07317c5434e0b0817d0e7a1cc2868c1eb0be92cb6841878a86ff0df41bf8b2d015d433e2ca836502fd43360358bbca19702845de509d89224272864c2eb05ca079a58fc597163d431e2a384aaa18b102c1f64f7f8066112c7bf86e6a1870b9482d50c180c60174290849b076142fe12884890c5d4006171851b022a400405950bd80fe) (ReplayFast.packedGroup 6 0x2a7c54886030352226444b85dc849b06b40d48175226e0bfc09489e7049a2a6c2c480651606146c36b819d0fed09360d48175226e0bfc094858900ca2c0c28d86d7033a15041268a6b07d2170459e81ad0352279c58182e30a36045c02182e087d305d489b82ff025206a41268a6b035a279c24382e18bd62a3a126d13702ea04a42a081ad0352279c2c4806516060b8c28d86d70b92069c0ce839907d2120c5488609153e0934341868505c1093609481a9035a279c0ce8b030b1215041f484831522182454f860d14f60104126837f0d6605bc40e9083022915060d485710ade2a7c3048a9087d30104126817382e6170438a80b286ff06b40d489e7033a16dc2418a910c1a182453d8a9f1682208c35942ff80ca44dc0ba8b0305c6146c0d681a70352280452b857305fe2afc02083e906fe120c2448ae715da10e63068a53066e419a1f4c1a705fe2afc0d68a0100ca05d489b85c907320fa4241848915ce2bb436785ff0c121aaa1f4cb03034e06b450080410352295c2b988c7118a0b8c28d86d7033a0e8489888230b8215043818439153d0bfe0ba81a70352295c2b981ad1402019489b8b0305c6146c36b819d05fe1e242c3838904522b921bfd13702ea069c0d4878907d2161c52b857300ca2c0c28d86d7033a0e843f088210e060dfc54f43e987421a0c35d8af08453069c0d68a01033a17ac11443898086121c182d1310b810bfe0d388c7118a043a114c7f715d9043e2e483990fe901960ba9137035a069c0ce81a90356019409485730256280451b8aef021e17b42f48ae5225e2bb428c86d916f21fcc89087e105aa161c8928a8a821f05d489b80650252069c0958abf226e05d4032812b0356069c0948a37035a2804020824d15de44bc05a81a7035a280489781ab146e010412682df0e1e1aa484187f30c622bb42f3838915c901960ba9137035a06a418282ff04522c0c4f38065021e12242438a9b0bce2a3a087c1ad0352279c5358041049a0fa40594065835a06a44f38a6b00820b7c0d38a5700fa05b40408a9300ca2a6c5bc87f320f6043a032c5c9035a174c0d585e700ca11c45d084538a060fba1f4c1ad0352279c5358041049a0b7c38786a921061fcc3188a9b0bce2a3c1c4c519022d08a60ba9137035a069c0d481ab0262278c50c838914a20b7c126804107d2298c2f3806514b22ecc28c848708a61d6c0f8822901661c3c11cd083022d08a60e881a703520eac1cc807d045208e452a4453835206b40d389e3090e06ac50c85190b92174c354878501660fec03e83d908a211c452e43e9834e06ac0d4913702ea04c450c81ad13c601045bc87eb0fe620941f491330f121a2c56f43e9a0f60b7c08b42ffa26e05d418282ff0bda114c0d681a91606279c54d83e9151d114e0ba9137035a069c0d481ab0262278c50c8a6314b20fa6128848916f2010c3f986a901690e260ba9137034e06a42c385830f12197452f4305834e06a488c813114c90bfe0d482ff0bd22a7217fc175226e069c0d481310bd229920bac17505fe44dc0d48a99035a27cc1288aaf049229dc30088a9115617720b9c16d02e641b408a42ff834e06a40ba85bd060a06a40ba8a99226e069c5308357035628b40ce83a107121a0c17f86bb0c7644fc3c486d30eee2ac428d82e320961e2a1c4c1a902ea2a6489b82fd035606a40ba8a2d060a06b44f98389008229b40218aa30bda2ac417186d71532069c5308357115222ac0ce878b20063f9c0d581a902ea28b45368aa30bda2ac4171851b07421aec31d8672871306a40d6817513e6114c059870b104a1aa454c81a714c20d5c0d58a2d226e0e24558900101ce03a40b88a8d155a1b0c331878887130c140d481751532069c5308357115222ac0ce838907d20e441958a770c0a17721f4c1a902ea22a44558fe717310e260d581a902ea28b416a82db151a2a2432f8388860b114c0d48175153244dc0d38a61025a0d5c0d689f3142e16bc2d6857b0aee2a94555830507d21e2435386db0f6202cc2e8870a8f6306ac0d48a2d035a27cc021803f007a2a8c7d58739879631da36dc1a7035205d42deca61035a27cc1d5839900fa01fc11b8a8287d306a40d3817514c206b44f988ab0b920e641f4807f1506448c8a686ce87d305d40d485bd1552285c2d785771556069c89b857b154a16b454c832f0daa114c5308357035628b40d689f3033a444c546865f15620b8c37183910df21d1405981810076010c0748aa3155a0fa45bb45bd835205d450b85af0aee2aac0d391370af62a942d68a99065e1b542298a6106ae06ac51681ad13e606740409113151a197c55882e30dc61be43db80b30076010c5518b6b16ee105c1ec84548b5f285c2d783058d0617241cc81a7035244dc50b8175060a2a622d7c1a902ea2a6419786d5034e29841ab81ab145a44dc0ce86b3102e208c4128b4105aa0b8c5468ab10cbe1e242ca86c288a706a40ba8a99034e29841ab81ab145a06b44f99137033a16f42db848309122a94557860d0c12285c53d84530d66208c5a082df05c629b42f48ab088a744dc2e481a703520e6434183058d0e0b86367878882eb44dc0ba8453172a0c141704453835a069c89b8175024e28242e481a9073209241288a53155e180430584530d561b3a229c1ad034e44dc0ba81271412094455781a90492)) (q (ReplayFast.packedGroup 6 0x6ac1d081a9074e43a23adc57d0eb5448e2f08f0c9deb3bd42f08f36a24300a4666420b8dda082a88fc5e11b6d446677791138bc23cba794c5e11e51444679485e11dd91cde3b48736a21304f40788272a20f1cac09e51058d4200a42058d12a1c3102c35050df860e3dca861c36f046142ee0b68ff2a17342e41e447d788721f5a59ec7c30f362cf285cc793095142de0179106a14b00bc63750878cd241fe1b99044a0db101c27583ee8faf42bc23187d6952b01c454a506786d6065a82fc7f907c2107a5cccb9904e5412e26e87f88ee30c1c5cb87711f29409e184820e972f01bc5cb5021841209c27e9c0710a8a3f4c80fc4bd0ec140462ef8dbea00300646c04f8f8bbe3d8a7c2c5df1d093dfe25e83de9e93177c6e24ea787e6018a1f2c5df1e410f7e1f283df2161375e130837e993f0174389806298ef14d42164c738bbe36b2629c2851521302e2ef8eb6980f177c7994bed8ac210ba5dacb09041d082e3b2820a81ab00cc06a4bb39d4e0c1c7914ba1854e09ca5cccc0b0ed92e5e183820c97130c1c5c0c1fd03ce41fc0f243ad875a106a3ddc2b503d104b63dd8f9b0e2e04b407d4b798596079a5b8c5df1c352d9e0fe908696c73b6c2f08ebe902b1dd440a4b618f8612a2533cc1d14cd2d7e01b84dd14ad2a2e1fb84bd15160f1a3c4c54500e21e225adc25706492d662ef8f4896af0dd40cb4b4f806e1efc8544b498b3215a259fc7990f562e041e24b3da0420f1a59cc5451f0a3e2259ac4d5142d2cc621785970acd2c9670684bd1c112c563678666961b0a741a380dc960b057409d4b03806e1bb2580c33d053903ce1838775220603cc139472797121c9a57ed00504e12bee2ef8dee95ef0fdc7d54af588220182578c36706492bbe0fe81e695830d9c560440988120fba576c4e5216612c2571d0450ccd2b7e21790f9180d2b76159901f03cd2b061b481e8957f16740ca4ab19bd637bc2248de8955f375c1838dd0955b06ac0d480da8e9b095c11b46df83821b7c3a64aab86ee1b3a404c42710112aa610c8b388d7b1af43334aa58ea21dd45444aa38a8a1a8425483f31f412a7e1428a88953b177c7134a998a8a0c1c7cf4a958a8a1072548c74f151b1dcc544ca8903812a2e3cb8f9d21512a260f5908704dd2a0e2ef8e2a94f70b0413c4a778f861e6c25383dd078d29be70585df1c0929b65368e0a94b329646f94a6d8bc6387a535c40709da0fba533c74f03812986269852b01b5296e2f08e1e94b317846ff4a5794ae1f0c3fc4a5780e21bc2529c5450e4d2916086804a947f111486245af8ab616bc629842e92e325c41374a1788160fba508c54500e23e3a4e3c06f060e40147ca4971853e19a246dc4d5053e19bc33448ab8cfa199244cc7730a6a1e6421688018862106a3fbc56700791fd614287e98616151c7cf47e784b208c23c9c5350f251f5e82f842e8f6300dc26e910318e51e4e218842c8f131efc254477780de2d3a3adc1a516011ce60d191128e0706944e346fb83462002371c06d1efd1b6e0cf8b2482c715f40b1417386a605ca354c1a5217518161948b708c030cec37d45ff83461f9a170c25105c1043e122810e8bd70b9c861415f8afa057a01fc51b007d17462fd91048b7b008c268900e8b6f01dc86f45af8bfa2fb22a0c36f0f2514f61b89108887301dc87043e986f242da1c4cc9521490e1624e8b3486ff12440614151876a0542182c397074a0b32170c4890162273c8a4424d859607a2114c253046105d6122862e82e70ca416886e2821f188c31740658b361b3a01fc2e30ce900f60d381a9226e00fc3c48175007a04ac098888d111e043a01fc065226e05d401e812b034e06ac0d4813114320b8c28d81ad13c61b5c0ce868b0b0e0d6401f8a670ae20cbc359882110461f845a084830912092452d8a630c1a294a01fc03d06b205d403291370256069c0d581a90262286417181ad13c61b5c0ce803f0ade296c304860f14c6294c19589c6807f44dc0ba803d025604c401f83590b0e1a2c03281a7035606a450c851b0dae409a01fc1a9035a069c4f184830912296c3048a62807b019436b8175226e06b40d3819d03522c0c28d82e3049a43dc01e81290ae6280489f87890b0e0e240ba81a7035244dc12690f7007a04a489f87890b0e06b450085730c760194581851b0dae067401f84830fc2201c85c403f82ea44dc01e8129034e06a412690f7227e1e242c3857300ca2c0c171851b0dae2b9c01f8439034e06b4500819d15da1224182403f834e2b940d68a010a361b5c0208229157d00f612690f7226e05d458181ad034e06a44f38a57025e05cc021803f007a2a3c170856f0ada14f45488fab0e722a52170c175226e069c0d48a57035a279c581824d21ee44fc3c483650b1218ec03282e30a361b5c0ce82e105fe201c40487e11682120c2448a91153618343048a7a85ff146c85c42e1835206b44f3913702ea2c0c0b98043151e010453582510bd62a6a0b9c1a7035244dc12690f7227e1e240ba8a570b1206b44f3863b00ca2c0c171851b0dae067417082ff153605cc1c2824914de18343058a9116622a7a0b9c1a9033a2c0c0d689e7034e295c2c482ff15360d940b9848306fe2d8454842ff84a212240b942e1a26e093487b81750a7a14e41d48c9e849b06a40ba913705fe04a412685710ade) (ReplayFast.packedGroup 6 0x1af434741c7896e205209cc30b216a1f0c3ba8273054e3632057c1391b9a04e40e381d10616151c5a284b7097a205418585471946328405787650ee6204c2f286f51eee09c41398693047e0cc41b182a30f15071e0e38f4f1e160a9c82e84d5142e34cc00b9108838f0c2c2a381c7096e12f425d81f9102a0c2c78a82a700de2cec55b822109aa45cc71541f9902a3d620e3c30b0a8e42d43e1877504e60a9c78181c71c16118c8628d1100de47120e3c30b0a8e01a485d4139827212dc25e8225038e1fc464c8f670cf245848e181fb23960d24163832503f2079412c913a8e6f06c439b41c7838e475c83c916122b645ac034802f2312006414d8f52a3131bac7c891c8a2d71784707515b88c610e489583ed20da10141d850798bc23c62112c139097a12dc2a3830b044a20546e04f0fa18a102c0fe801b235520568b091c304fe1abc13888150d21322e0d88c89876e41e2112c2250fe306c41d6c3b70e6d089618585e10a8e12dc072826922d61354112867922c219a433282e522b5089625e84a11e0a285c8b98d13164a005c0349016838f17847874139875a04e426a8003044a004c00c80170f2a285c0e38d068f2b3b7c1c48d2e844b1fc426d84d919163224037830701e61f0c3cd84a907920f1c29c847f0fb21e841fd8b870eca1dcc5cb8f7704e609c4198823f044a4622001c4db09b2151c18590b50fd23ef43de87b90f861b5419a87290f2a1dd413980f1000504e609c83ac8eef004c3bb51d78bc23c1a7a9c5e11d8904e626a85e102723c1c50b8d15002e1fc60798b3c8273151c18590b50f7a3dd440786930c4e2aca001cff30272000c2bf83c9078e11fc3f843ad875a0edc1da916b1ea50eb68eb83aca3b301dc3eb51d7a3aa129a1d6c5e123be47642ec800d075a45ac78743ad824a12848eb83ad086210b421585990acd477e25387c30eea1ef47ba91dd80421dda8edc30b01d947662f087371e1e3b042a3830b0fd21fd47de827f1e1a1abc86b51d78bc245ac76250af9e0a42bc70643158d6e0c528d8d1b1079147563e08bb4a163006485851278bfa449a5f6c5fd17d9474e38d813101f504b601b84dd025a12aa8cdd19b1e552ee61f9866f0be9071e0e38bb900f529067ba8f911481474628f8668a39f0b1c11781e8a39b067c0d180f4990f321c782468d8da61b5434651cb83d2199c33485a115554726183913f04e245c478c51c785364194697519b8bbe3cda5a2c06f23351cde2fd85dc82df178c2ef8f14815f151c3e084a90976431c037872d027a04ec0b6816f01e22cec5a2823f066e08ac39b80aea0732d140ff9038a38b005c80b51c38cf2194a8e0d13f1e093dce7c888111ee609c28ded1bd1eb1321e76e8c8700f546fe07890c6a37b17847824f739ee61a4237ac06f0de946ee3de87c30e5245dc8814ab780de151c18690c70ffa2adc3de816f02e21ca47ba8fcb0276083441483371f8e02ba8dccf4f0bc23c028dbc5471ea546d635b8610a36701b46ce51b1842246be2188616a35b12f47c551ab83ca427403051a984c20312401c8030f71469e01791a580da1bb28d1c30b226d46861839136881313b4204519f861200bc8cec22700d607125dac06f1769466e85a87c1176944ce00c84bd22662cf25c5cc65032a11841f8480b8a8a0c1c4058b8b1f35466601580171719465e2b2803ca32b17846a04b87802e2e1a8c9c16d027944de01a9136971301bc5c4513f806a44fa8c8cc1d176b1dcc3b28bb4a2133d94699830b0a8e01bc80bc029202e1bac81f87291f2244228c7d17104e1443e2a28b8c9f173e2c887518d8a862e363788b8ca317285c862854300e613542228f80a3130a8c3c84b8da07e1eb45c6518788661e42803c0730612401a8c2c62b0d25460e2a1918186123eb254cc28515311fd625e87f4a2ff19e483f51518a8612ac55b87bd0f4e189420f512983b609ca3fbd1290fed3e86018830900d645423fbc4bd1f42407a18fc39907420c7c3fb50f580da43d28bec5451e1d3e2e2a184451f152ace0378ab2a2f716843675123a2463d8a8bcc5e11ebd45de077813ca2eb1784784517388c60fc28b6c069005e05b48b686ea841701ac105517184fe45828b7c6af0d21441e034802f02da441c3755087a10e19928b6c71b01f545ae1868547218e2adc3de8f750c4e3dda8b4cf7504222e5a591c765164510a62e284930ace10a236ec3090db9071e64a81c6a2cf438467c51659f9606048b1c4271061458633c8658a2b31ef48ac87c2a09b19e43324ee38bc23b8a591c7730eed10762a4841c838f413459181f3038e079c82d825306de4324192515f86123a5203dd01d03ea416c03d81ca81db04f40768272a2bb00a401a8d0ea2b70dcc166507f8cd2199483f83f0a2b33dd43ba87769ee71abc13f865a8e0f113c38346ef80de3dcc01a86eea2af17847aa51558bc239b2105c0310415454e1bb9044953312f454c4ab9860e15145c184d507e21114405908b157143a60d583a103520e9c2e784d321d145463778766976b0c1c5da514f8d9e19b28a4c2a7174d3b9e2f08ee6a27f01bc1839137854e401a82ac67520aa0fea899c7510eea2a7a401c1eb10051c1e1138706a263089c107512f88ce117c1d8512b89fa119c1f8512987e61a82393c5450f861eb43fc84d50e4d449e2b0842ca24b)))) (q (q (q (ReplayFast.packedGroup 6 0xc1c138876f1eea2e5a0e3c0030266178c00984dd076e05bc0d790ad0bbe3c5c8ac90c682df178c00c816e837f00646bc416f8bbe3b0a099c00302de04be03787b1060e2c0c25b8773231d04b601b84dd054e06fc0968133025e2e620dfc2a7006e1374375903f23a644da0b7c00302de12f43d84171876e06c485640f39ef606fa057c3b50e65000e07280af000603cc0e381f9002e2ae42a2817083f3071c0798003015e151407281f9157205c20fcc67900e200a45c38a570f121dcc26a84b70cd23e5c8b04171836212847f386b70016470c0b884b7053e1a3c0f381fd0605071e07981b1000602bc0fc80130032005c15181c706072ea403d8cfe83f303cc00181f905f306c4151c3b51fcd07e60798003015e07e415181b103a215140388fe70016321c46d901e83f3151403881f8854703cc05781c7153234b20e3c1fd03ca079c10c829f027301c480c40f3800602bc07980130032005c09c82a3038e0ed484f9166838f151415381c685470a8c1538ebf086a3432151c545038f1adc0b8d1c321ae12dc13f8b74827303cc00b8019002602bc09c82f90a8a01c40e3901f0f7a1f043d38b23083e28fc67c413981e6363415380170032004c0578139203e0a8c3e1413980e23b7469681ff039608445be40f3800602bc07981390dea2a8a09cc0e5015e000c0798171005200d409c8ebf1a1a07fc00e829b20b505c633c826914ae1e2426a84b70cca19a48b086cb05ca0b3209cc0f30006039437a84a10d1d03ce05780f30fee1514038813914ae135450b817103f30c1c80b4171a27e344a09cc035220903ce05791c1097a1e2401a8d8c800702bc0798ab901e602bc09c81f9002e05c4001830b06060f0a21ac29b20c90f0e18585450ff212a426a84b7142e458414d8d0686071ef43e18f750f4e1dd42a28302861715144b84171815e03cc0fc81390a8a407c3de87c31eea1e9c3ba81710607005c038841f088a43143bb8d0682e3407c3e1877506162e840b8400380063c6417cc2a71015000e2a280710616000c1e18a950f521cac7c88f9d027a46fc1394003800641741538d9483f304e42a280710fee0be40fc84b722c2205413f880105363b1217cc435227e3c6209cc54500e2006417c81390cf207e425b9161102a09fc40083031a2a00a45c3889914ad0c0e50b840b09aa17d440187f883f307e43c480350052438468a42f980321fda09cc01900e204e425d84b9086a32ac6548f19006a0a9c89b880114ae1bb418182f90502135426d874f0eaa285c69d81ef037e078411f9187142110d62a28071061644dc80b81c7a1c2344a09cc54500e212a43c487bd0f8600d4394877523b63c62079c0af0a8a1fd407981d10272005c3ca830b02e2071c6dc41718a8a0c2c03884bd203e3f4c7de80030fd23fcc3dc83bf0daa18fc82e9151033e05c4073851d0bca10d209cc0f30a8a01c409c881b0d2612dc8b0881505363b7a349c1f90f1200a43ca41398a8a01c425e901f0f121ef43e180290e521dd48ed879481e715140798013002e04e4349897183f212dc40a4693a38e3b7a09ccdb9097a407c3e18775027209cc1858dba82730a9c09c8f0681e71514038869301e612f480f87890f7a1f0c01a87290eea476c78347f5815e151403880190fea2a6440d8971096e458413f8815060e405c1388d2f0ede07f455481e492e3151403884a911b70c1c8dd8b82913313543b9897090373d7418590171a5a07f40f3829f20ba09cc3b9872d22ee1bb23fac01900e21fd407986938a8a01c434984b722c209fc4008f07102b0c2c40a4801806a4522349c1f90d251fd600c84bd0fea1a4e3c480351e0d03ce7ae91a31e0902be05780f30d26200444c806f060e42046c048019132200400b88db103612dc25e86bd2245236e1da909f1d81206e18382a70bc209cc3b987c1094e135450b8d329003226446d880110362cf425b9161227e0a6c76048db897a2cf43ba8307227e440c1388ec122ba09fc0e64899876a453400c8899167a12dc25e86bd1001226600c881ba16e41b489f910318b6381c8ae912f2189200603791a11e191a4e05780f30d263b644008f01071234a400b802900de0c1c3738f751eee086480e4801854e01bc183913f0026005c81c8d288d2702bc07980e509421a4c7a886b70d1e12dc8e1468f8bf21a3a349c019227e3c0418384bd050a3e544e387730ed600a43cc87db1a520f1c32381fd177109be25e82850c8e129c46d826e85471dd47ee42258f861e6c85c415184fe038a079c2250bfa0edc2ee8151054603cc34947d78bc23612079c5fd076e177400680190dea17f459e872f0eea01bc18380f3220610c463b80ec85470a8c349c1af1b0a17846bc42a3824a03942fe87d7171600342508019054612f411a913f1e2a2c940b6822711790a8e00c85fd167a0a8c34947d7801a1f5a349d0b70bfa44fc0798431215d08961db85fd0bba06c44068b63044a1a4c37ac4b70d7b1adc8e146938bfa089407284a10d1f19e435b91c321ae09fc1e4829f0cce19a4364851f0a090f2600c826f16fe1dcc10887991002185a079c3c9103603cc3cd42a3860e0a147cf88991f2908962fe83b70bba06bc0d891bd1b1a00d45b18019138d07360ff81cc838f071c0fcc6790616151c85a87e90f7a1f0c13f880f0eea435c13986af053e) (ReplayFast.packedGroup 6 0x27ec0db83d5837a1ad2143c2e90b720e2c1c38217072e094c35a881d1fda0a1c1348d2c83e7032c08c813502ce006c17481a5033e16f441d883d0e3627ec0f9805b20b63ff487e8217072e1c620f9c1a5033e16f438d89fb019a281c41e883b0196046409a8167003616fc2dd803b14060ff41ea905b03e63afc7fe80750fca183c4fe8c0914090ff610b825f04b6183c50589f90ef228143f983bd0f0a0ff238dc1a5033e16f441e883b026a006c7fe80f88e13177c62840f984220694066819f140e032c4ff883d1076046409a801b03460a7c5008207041227f43f289f9039206dc60f8ebf028e01d45048bff005e0224384871b01f2135425184af189d16f6066813502ce006c174819d033e015c3948137118216f40a281cb116d16f60ce82e91182015c02a81210232006c1e88497076216f40ad83671a5a06cc45dc011076e0ecc45d45bd8ab21aec2ab85bd1175072e0cf814500f2403c5eb88bb039523061b78b5a826f015c02a80cd0b7e16ec1c7838b033e00ec09b807900ea2dd455d8ac7159a2b4446083fd0f4a1e143ae87f303e217845aa48c187760ef456488bb892e110a394c01b04ba06ec10b428984ba085a0e5c289077a1ca20dcc4a30a9504de0cf801b019622ec75f834b04ba015482d8216826b04dc09a81cb05d2006c7ff8119019a3afc05c805707a206e41db8c8b002206cc1c982cc87a3067c026805707a22f5c46088cb077a23344678010919723544698010918323244658010839704dc0cf81a310ce21943994137826a068c0d2819f026e072c4e9808f146a081c84c8a36916f2b941038ad4839704d40e5808f05d202dc2ea80550232032c38c83931ffd1ca6574820715b11c6613d8d2c85132b5c1038ae6839704dc00681a5033e3ffc1a0834f068e28340cf81a51402081c4fe89ff07160e1c08c80cd0fca281c4fc8643075e06dc0dec81d1fda0a2209bc1a5033e04dc5a389fa826f2d1c09b41bb80aa032c82d4137826a024405c8077000e068c0cf8a3300aa015c09b81b9888603348074137833e068c519813500ee019c003829f15922f1c09b8119178104de0cf8abb159606840dc80010376473438c8729026e10640e58c4c8377067c0d18a330376032c56141b9976e00dc1f68bdc826b067c14f8e8f168e3154026805500ae046406580cd039222dc0338135158e2b340dc83d115920ef45eb41b9892e3ffc1cf80c2826b067c09a8bbb178206f455e81b91a7506f60de8d3a826b06840d2819f18562ffc60f802f026a473245bcb471d1e315402a804d01960724066811900ae067c14f88bb188e0ecc46a88b7119623040db8c2b17fe307c624806f078234ea623c19f168e3a3c62a804d1176015406581c902320ba40088777036622fc45a8305036e17546158c47060e231a45dc8b911760042463c8c5118e004262ac1a5033e2d1c4fd8e8f053e006c08c80cb18aa408c4fe82072132280262ac19f034a27fc4fd81a3034227e40e481b718562ffc60f806f005e34ec87f81358e323f343948135011130261de8c090442315275fc1a5033e20f441d80109d1f2d1c0d2819f0346274c5199099146e081c7478a349d23081c51a4e8f84ae3fba5a6cb4d0ce534ee0178bb69a5f151409b4d2d83ca0b32694c6cf0cc92dd624e8b7496bf06dc5f64295852a2d7a683c34b064a096c6834d1384ba09840e44d0f82820d047f14d0784ba01725dbcbb7239933e613a84b50966035c0ab815900ea3272655c1a3034206940cf8a19009a278a64cc2e9193132a61749076994f0d840bf4af185ca2bc2651c6b70bf243dc352859b0ac90ac6158828b04f132867ff80da9933149483b4c878b360ec263bc06923252fb65f68e891d06150c7404bed9dd215242a38ee097733c5c74985491e152e865d08f131d2215247844ba19742151c2a18e8e974345f474a4b99884215a25cbce9302da395a5c5c2c10cd92e267d380fa96ff0ca45bec2d90f0d2dd613280c296bf329c13d4b4f86de09641924b458c2a18441a686ba964b147c56f4b038a3e165c1d848db91b6403a55bc4950bdd2aa62468aa3891e17ba54cc00901c12a562fa8a578bde098c80649c7a1f240cc217497186460c741b58154926b168435648db87ae3e642594899897a42c240dc2e7040920562cf846e90170bac17785f4900724d449c83db127920061a4829c8feb403c3dcc51f07611ec620290310bdd1e9e0a9859d02b11e5611082271e211dde0d880108ea7178c88f4225897a089239cc1af076e1772347c2a7006a1a3a39bc35d0e71137e2c984de8853123421447038db21c0a36dc6d30db51cae1db90ac8b5f17f42d746018daa1802087c47b021d034e00f80d28deb01e4893469380f22fb2347c06b0dca20043a9822103c206dc10545e58bc234aa28ec2ed0539022e045853505ee05ac0ad443580d634fa1e1c5e11a990c2e2ab842e860712dc8b841f586123c1a0e3c221167505be19f831a82a31adc351413382ba0542097c40b0be9000e09780170032004c099800309ba071c0b7830303ea079c03d901d053e2eb410c813886072e0c680412f800604bc0e3800316be01bc5a784bd1f1d0a8e3b2877323b9071e1db8737026505be5c48133800604cc00980170bc6071c0b7830303fe0a8a181cd0f22b2412a151c01320b6072c13f821103f3)) (q (ReplayFast.packedGroup 6 0x2440084147a00603e40d0819f14aa013c028910d00fa16fc2dd838b070216cc3158fcb105a1edc22c83db14be198409fc67514c9014602780f9034206940cf803b00a2278c886805516ea2944531813f14ba427452a81470eae1fb45aa82271775051e1c7838b03e208845dd413f834a067c0d089e30b7e16ec09f8a6906e6051c087874d14a9051e3f9878507f60f6c3318a5e827f16fc1c783810b66187c31787eb104a3f2a028c04f05d203e42dc8387070216cc0d081a506e203f464e819b07d2064c0dd85c50b3a169c092801b00a2051c4f4883913e227b44fb89f300b600440a589e70d16053402c813f04b208da02cc5bf071e0e042d9861f0c5e2c9c3624051809e03f41b881930336006c64e85a707e2171417481bb07d203e40d081a500a201545ba80c3142a04fc12b819d00b2228c53f8a730022081c0a58a9280b30f6c02c419d914e29d45408011040e052c54b40598342303464180590c3e2a1a028c3f3009e03f41b8819b003632742d383f101f206840d289f113da0f6c0308c0d01f206840d2902303fa01444f2414d93ce0ba4696871904d203443c184a313dd051e02b80c3142a227412b8a71002229f4103814b151d04fe4fa88ad01862854008825714f2052c5428207153504de1108c5e80b3086411081e518ad01461108c56809f03e409b81a10346067c50c8c9d1456013c1b88861034a2744431801100a2287412e80c306fe1c4c2e2849714520fac5128199144e0f6c03c814d18f6106451640518346068407c886110c6067c50c8137009e00440d289d100a2016424d8a1b16ea030c517839f04ae287c1038a2316de052c7f185a90b4e09d45188a291442344c30f81b718a101460d181a101f22184431819f143204dc0278011034a274403182612046287c1038a2316de1714061404f8342068c0d289d1009e01445ba85f2826f06840d180f9034a27440cf8a19011a2184431873281f303e41b88137068e0674172832503963ffc09f88c104ba051c0e483d48397006c0e480f9068e068c0d2814706e2067417283250bd6341c1a5414784ea343a09bc1c901f2068c0d28287039606c409b8341028e082441a86a68413051c09b8341095d051e09b8341073e0a1c0e581b1039203e41b881a3034a0824811834b0186013c2e28147027e0662104c1c9193e001c0058732826f0a1c0e581c901f20dc40d1819d0b7a175c09f8209056604dc19242b386e20e9417382b307a108260e485d701f216f414381cb06e206740c1820905ce18640498c688c33175c09f85bd07a9082619281f7045a1c620e5c1c901f20dc410486190d6a16f42eb818303951ad630c8287039203e40d181a5068212bc41a88330d4f0d2c04c8732895f0a1c0e484af01f1186614381c903460694353839f06820d3c861834b16ea030c24b86188d4f03e4104828703920dc40d1819d0b7a175c192813f026f006c09a813704ae17ae12a805c84130a1c0e480f9053e0e941ce82e70412006c64f42098bae16f40c182088baf006c65045bd82824262104c209095f024c04683d58346006c0a3c135026f04dc0a380108413068c0d289db13aa275c4ee805d036e0824009801d188a307c01a8bb687a3066c2e2801b018601721a5c9d913ae081c4ee4287839203e41b8819d06960a1c00d8d06850f0e9410b801d0bd5072607c8371033a0ba407e82870282032c0e581c906960c940fb82530e31072607c837105d203f414381410196072c09f819d039206941e8884300361dda1e8c0f901960dc417480fd050e05040e58bbf027e06740e481bb034a0f441a7801b064a1ddc0fb80af109221040db870918950f4607c8287027e0f441b882e901fa06ec39943d1876e175c1d986130c2e12542214287833a03e40e4837105d203f40dd81a50a7a064c0cb859d0b52006c7ff80cb019a0d2c1a0834f095e1a9c0e5828719162efc04c87e50022210442c884916be210a143c0f906e20ba407e80cb1ffe0d040e581fd0e31072e13d82cc839303f4174837100aa07240c980b701260c942ea83470e31072602a80fd05d20dc40a081671182032c38c41bb836606c4166414790d6081c437413790da081c438413590ee21e400840f9834a067c0d180f913a6219c09a8137003a051c519825d03763a9c51c8ab50e2506ee0ff8136828f04dc00e819f034603e44338865026a06ec7fe8a37028e3a420ddc211026e00742f581a5033e068c07c89d310ce219409a819d03920d1c4608a35040e3ff451b4137826a059c09b4147828e408a09bc13501f2067c0d1801b10ce21947fe813501f2067c0d18137028a28cc00d81a513a6219c432819d146e081c51a88c105ce3a9c51c8713028f051c82141458696085a09bc1a5033e068c07c89d304ba095c5198a35040e28dc00d8135033e068c07c886710ca3ff207cc135033a0ba400d81670232032c06680f900aa230409b83970e3234b40a281b311760f4209bc13501f2059c0dd8289026e067417488c100ae0334090801b033e175445b81cb07a2056c24b8b2903e702a406141bb803606ea07cc3870b72032c0cf81a513fe07cc50680cd140e190c1c580f9036a0f5207cc0cb033e06944ff81f3141a03345038643107a20ec08c813502ce006c1438ffd01f227ec1fec25b042d0a1e2dc838b070e06940cf89f9050e) (ReplayFast.packedGroup 6 0x3f9a2dfc83d006a2f4443c883d005206c42df83fb015e2e6a2dfc83d00522e6c00381ad035616fa43cc83d005e2ef2435c029005e2e7a266cbbd087243bc5ef432186421332076c0ed17b11e960d681a70de207143d68219083e111405346b5960e300a076c7a501da20f4438886b177a21e45ef80370d6a44d487681c48d6b21e435a888f80ea0fea43cc1ad034e10e435a8be300ea1da405180a10a6a111410c8fac90e3006441a486b8f4a218a433c2112109218e035883d005e21263768765041e089c5f447a581da1e9441acc8f17991e9617b803d099a1e9441a8bd9103a43b429a801917c62ef441e90a50f5a107c2278be88f4b2f241868bf28ecf00bc0b690628baf088c61f44cd807a17240d381a90ace175c2b142a38e3616e45de40ed97aa186426683a107320c741d381a7035203b40a987a5000e2ab413f829d177a2f645f9886b061209c45cd876f192a3dd43b38bd081db2f5430c83b9099a0e841cc831d0d6a2fbc5f98bc9061200f40768f770432218c3b98f9505462f32266c61910921e94876883d177a2f545ec8bf3005e219c00c84cd1799219e184883d0dda219a436d08b201121ae184883d21da2e1c00b88678eca1dcc89b820f2012422c5e8484987420e6418e86b517aa21245e48bf3107a0ee401e80ed1eee0864431877320120a7c15381e917a1218e29a883d035a069c3968c77177a216603b80a081db20f401e90ed0a6a06ac3b287630e5a3e4463b813d201203b45de80e70dda01dc43b8fd490930c1c1848c40908700cc37648418bf22d4a41ec71b17851e860d381a900f21e840aa481d834e06a440e4835834e06a441a48398aba1da241ac07502a520762ae86d180f205520bcc6d102f120360118aac900b17241db83b90ac91da60d381a90ed11fce00f91448e5306b40d387288fdb14d481f47e5803207023d0c55d0ac21862384c3a10732156c01e831b0f421c223d2c0750e111e861d0839900f20c6a3c7c1a9035613245234785887e0f4a1e6c3cd09651e0e0d88b528eff00540f78f7c8ef33e5400a9004863f0c7c39585bc8e371c6c8738c848eaf40342fa471ba1d62f7a38cc15506351a9e2e784d3035206ac06e802121d1186618f81a703520e841cc871b063a175e03c8152863f172418f409d87560e642e485d3013a11a430c82370d4e40742eb46198bae06b40d380a3228e01d484f86b4813b1a9c3bc84f707e21c642eb85c90ba611bc80e809d0c321d5a3bcc5d70e320ed484f871a8ed301d40aa475d8632157c01e4759a1b2300a353c6a721b51d5e35a87090e351a9e2eb86a70d6a1d361da909e8d6b17241d083990d691a9e3538719991e175a353c6a70b920e9c0d681a70ba60e6438c807d04523184636846f04422cbc1668c27054e1ca658d8a0f01022b4a38cc6a70e311c6e2e483a107320c742b1803c8e3306b40d383ab073208cc60c8075014116f62e483a1073216f2384c1a703520e841cc8ac518d51a9e1da85d70b920e841cc87090d4e01d440685f90d6b0c842b4803c8d4f1a9c35a47098d4e0eac1cc8233035a069c05086b58bc2300a353c5d7191e17242e9807d08de2cbc1d383a107320b3430c86cf063a19b401e84f70ac518661da909f0bad181e0b681a714762b822f5c2050be5175e1d583a1042d16fe0fe805c8b7b0c6c8cb40f3805603ca2ddc4dd207d16e65ea8bc317920c1c88344cd80420a6c55644bf87560e8410b85d30776110c1db8607101912be86e8faa88af173c0d481ab155a037414d84d28847317464d8c250dde30f21fdc5c9035a069c2e9846901450fae0168af687ab01cc5ce43d18f821eac211438f899a0ec21c5c77f0ce90e063ed864886ff14a45c9434b845607a41ba8324862314d41d442b3858208aa143c529096108ae0f3825503d107de0fb822d03c90826292852b096107c613080c68397381c70584491c09072618683091cf906761b88109032905361a486ba827f164436982510c3e3fea07cc109032d026e188827a8133026475491b71e9902660468f570a923aaa046c5450a863ac2029c3b7209d014620c856f009f1e3c3e8854c809b06940d080f9009e0ba4028813f06e203f40dd804d10720234029805b002227a404c809b00ea01dc5a589ed07e2065c4f883db0b3a31ec61a84b513e6151463f408d803604fc1b8804f05d203f40dd8051034a03e40d0804d107201f42df85bb0b720e042d9801100c2026404d807500ee05344f28b4b13da065c11189f10b8a16742d489f313ee3f2c414882d0f8a1edc22b841913d62dac22189ef0776128c25f404d8342013402b8095011a00441da83b9113a228c5ee83db114e168c2928504829b0dc403e838f070216cc0d081a50132026c03a808d13ca065c4f685a913ee18ac1158769105a3f2a09fc05101f206840d2819f13c632ac447888d027e023c008414b87b60fea0a3c3db08b104fe0cf81a101f2014465581a513c62234447813f0296297209fc13f105603e40d0819f14aa013c0d289e300aa294488685bf0b760e3c1c583810b6600ec0a388050cea29940a687a50eba07c41118fcb0cbe29a20a6c3fb07b6198452f41478eb21e840f883fb04460f6c7e58a5f0cc629a209fc19f034203e40288cab0b760e2c801814d14ba051c534865f027d05360d0819f111a223c0d289e30297))) (q (q (ReplayFast.packedGroup 6 0xd2e01e8c86864b00f45814321807a2bc218bc03d069501ee01e807a85fb00f489742c3807a16ba151c03d218109ee01e8f9884eb00f464b41ad807a15420d5c03d062d06a601e8724834f00f42e64177807a2caa0b1c03d2065055e01e83b0825b00f419240ed807a0fc42cc910115da0ec2069c0171515029e161827c813b18342f9408980ea062c847403da1da029c13d81ad034e06a40448be321de00f45ef85350b6e09d40ab88790731022604e843121da029c13d808900ea21e45de86f107421eb40968bde811320f487680a704f602240d681a7035206ac076803d17be14d4069815717360bdc01481c50742086486540ed882e0274218827b0dc60a8c5de409d85fa2ef419082fd10f243b4053812504f620f438d85cf0b9206b40d485d317be2e541d5817708ae2f9428284dd01da1bc404e846b17c61e744f0844b0dc60f9c58b8aa71426121c28c8162875702243c7832117be0bf441e871b0b9e17240d385d317ca141426e80ed08d62f8c2258af881db0c845ef883d09ba0bf443c90ed04f61fb407643a78de21e741f3432185fa21e419083a1a1da09ec0d381a9014e0f6401e853502ae0e6617b884886430bf45de40ed81da029a17ec0a700ea069c0d4815505fa14d401e82a387b20a8a17ec0a700ea069c0d48153014e1bd41cc85c90d9e0e8418e80a700ea1c6c2e488390b9e06b40d385b70a0a0eac1cc80a1171608ca01ed0ed007909d621c8bbc807b09d413d86f1007a0bf43e18089035206ac011878f1902310c06e42fd982a022213ac03d09aa02245fa8320807b2f7c01e8089035a06ac069843905fa4334053881d04f60e9c1d083ab073240fc5f3403d807a029c13d81ad034e06a413a807521aa2b141fd86f10f5a028c222903f083e32321fdc0a700ea022441e81ad034e06ac01480a3088a105406983fa882b2ebc7c08bac84eb022441e81a90356304422b8415181e3204017802301ba12dc13a4415811206b40d580d305fa304404481a90356008c06e84b704ea304c5d78c8d04f643d464d403d88ae00f2151c88f014d00f60d58089035a1c6c2e485cf007a14140698563014e069c0d481550ed2435400382fd147a12dc5f2827584f61efc252403d8b92158c01e83a107320c740d58a49107a069c57f80e716a200f413a82a2864302243f98414825b112c82340a788ae0c8409681b3011213340538c3f186e029c09685c90aca00f461d82f7107a09ec04481ad0356034c5d18029038a08642eb9138814f20f4190812d04f6022438d85cf0b9206b40d580a709b21594646803d00e20bdc21182c1097e141406981e9095e2eba26cc321025a02240d984cc814f022409681b30642029c266c5fd16a5029e190812d0b92159461d803d05ee09ec044883d0e36173c2e481ad0356029c64986ef18b60b0425f850501a607a45d684af843200a40e240a7807a0bdc13d8089107a17240d685d303561514053844508d211bc0698fad0f4a086401a8029160e2e92053c03d01121c6c2e785c9035a069c1d58399095e029c11984bf1866141225fc08917161a743c144af907a00f417b827b0a8a441c1d58399046e306437786b486430e841cc845706410c7e2248b0a85472034044412d825a12bc38d83a707320c7c16690db0b920e6427b866d0e121b3a096c4af0e360e9c1cc831f059a09ec41e85cf0b92174c1d5823305460f6428284cd0eb211c425f860708a2326c630812d18d913360d681a710b10a8e257831f054610e462c44bf87560e64119871b074e0b3441e8bf9185e30c42eb82a70e510a8e1d08399063600f429a827b054512be2de84578f1e022218fc08903621e3c18f4415907a00dc0148ba884f709ec0448bcd002a1fcc5cd427b81121e3c647861901120ecc84f408989b2022413d81b30f41022613d83b70bf6177422b841504f602241d0839903660c6c1f684210079115e13d8089097e105421c845717b210c41f9840b05fa3eaa20acbdf082a022425f883d006e115c5ec8431035a06ac26c8009095d105613d85fb076e173c1d385d30756105426685dd0cf21d5a266c089086209ec22b84bf107a133401b8bd9179e12dc2fd83b717ee449226cc3ad04f5133613d85fb0e7112fe0448bd9097e004c00c8017179a45045cd445780de2f2217ec86b107909ee04485d3088503b60d381a90da102265ec80890026006400b80ed179a2e6c04e914081db022443880ed0e12022400c8bcd0112004c22b40f589ba00dc81f408981da16fc26686f50e3603d429a8089106a16e207ac03d05ee218a044cbc900de20f401786e50e2e1c14002874902da2e5420b871b074e0e841d583990a6a156c35385b90ece441c5f382f705fa09ec13e827f053e07047bc916d01ea0b7c10384d909b61f8c044875b179d1a9e5e4806f107a00bc37287170e0a00143a4816d0e3614d42dc910705ee09ec13e827f053e07047bc80f5040e010404445bf8b7e2f24076883d035206ac04e90d50e0e001c03a80db177a09fc01786a70eba157c5ea803d05ee2bf2353c6a701d91c1e0d480ed034e2b14353c3150b9e069c0d481ab09a61a9c06e8007207916fe2df883d01da20145f1889d0e0e2ef244ec12518762f8c1d083990f4a14d42a2803d17ca0c6c1dc889c8e0f1c1c5f4480585ee00f40768125100a0c1c5ea889d8366) (ReplayFast.packedGroup 6 0x1b1e3698ff88c8b1f6c322435f86be1b1a532ca6509c119363698359159e2dfa177c2ef0c9a0a72564c3650d851556215855513ed28ae2e285cb0a091e8e24a815685271e8c1498a2b04f12b1e2cc859d0151033e16580cf021105462fc8150851f19a4333836d22f5026e147809a958b123424d80a2958711742154abd87de156c1f643cf94d6055a1e6c4c7079e0f348074abb8232041255bc5531405298e0d0819f1a5d100e2018a6307d92ad61f791011666055a07bc1a3033e00dc26e86e50e2e03da556c01300f62a6a553c4e502ad2a6e00c8fb0952f19e42694a938a8a1eac3e0905e951f473c115812c951708bc8554a878b2e15a253dccd9199233440018cca8f0b1f1c0628781892e1852302c5df1c4513de039806f1ae1023e0fe808e883f16742b343e780da3e0a159c59d21210ac61f384a3083d09f61588a7b05820acc13e878503d103b627b80ed09690c3e194826b0c0a1e0418741e3848e0cc41c840b18162078c50e4a8582520582190c33d06410ebe2cc848b02ad06f632181bd075d2a062cf8414803f007c50b8c29218a147c2cf85af02ad28ae1b381cf20b60b9c13a47778a524742047c1e50766103c00f866b00c2125c3bb808f145529fe6c985df1b1908c61c9839f046129f6035913094f32fd4619840114c7167c5314a75896229ce27381568ffb01a40b684dd0ff929c6859900e94d309541028395046129963e5882a856f19fc15b866894c7008c1e9900f09160e3a162d0ab058a0dd40824a618822017a52fcb0d01c129760aa8a0d02b129561cf83a5053929462658fb69493426c06e4a4787e244040b14a0986f2282251ec0fd033528ee13182e70259053635d814d069e038a51cd09f042d28de36a8357211128662438a18946b015c7ec414788f2051a519c595010e18ac8b24a3185e208124f3c10f010e0d844f3445988f6188c0878fb908b128be1f78470945b0e4c1cf82369457095c0614a298bc63a52513c61121fa1852512d0cf20d642fa4e7c52102ad1c3e1b3827480170ee41d9800b14c2038a1c6d0bf139e186201ec03d2059045638786f921061f641c6811485e70bcc09644818da618842409028898714441de84c294470e4c35c86ce94431a040ab4a1f8cfa055a50ec35702fd286e1ed84e293ff0e744ff4a1980fe285612180b28c83039c16a81148a27144c3204a13833e11f404086a8941f128c2c1911c8d53164c21242f585ea14c47eb43f98d521e7c1fc4a0d86d6066a505c0fd141316a40cb4a07a07640da317c4810c5d051e2c581468c33122430c4a058a4a055a501c4f3096927fe1cf8349069a081401081ce93fb1e547044785867a0da409645d19f223e7440882710952190c3484177966e17440bb878493f711241118fac83e312440f8480f8a860c2482b84a90f7a3dd44079185041d27e6142893c93ef14b42468156938f27840ab4047808e271c41949f59e2a0a1477949f3923e266c31089a092e31764006842f036626644b88e1093e304142d1810893df253c0e9891e915b22b443a49ed846602924f5c4fd07e127a6194833512ed279e835818093cb002402e849b00c5278e43780411089072e04181ca93bb34144ee8d1a93c3123c2f949dd850a34da4edc83f0012017447a886911da003408288b50146039c0408cc893af20fc4eac04311e127464bd849b10a1271e022887a92e3255c49f826b12dd254647a88f107b623e2023c041008e213a46dc5a10d45145628a851912f923560d883091a29233e27881569197239c0db8904918323044aa80e711ad230607480eb118522ee44d88a507b6228245bc395046522b643481d310dd0c061808595060e0c24453c17d22c61b0a451c6d9049e1e1a44ec58f0b2a26da320c64105ba19ca447c00d03660c8c1b485cc90f30a9c48b4871836208d2435c3690465218e202815690b3131425848498962165c25944f189e20fc42cc84b4907b088411182e090730024006896f0252231a41ac493156d2076004812101b9203629782f114ad201612d900c8feb26741ed8982833b06740cc47f386860c723f6c9790c5624623f1c1b3035e07240d981af1d9e0c1c74447d586da41123dcc5490f4b0c344b747a18eca1cb409d4769835e096c3b4478f835e1da619f82168ecf002406d475d85ba1f5431f8b4c8eb706c4129823288a7102c2294759850a24ca3abc00901c51ce619f86d08e530de43674725801a06cc19e89708e371c6c6d283071aed1c6e18683091ad51c2658c83908e0f01fc44944a583661292382c97712ea18f44b546ef80b64032368c5d9035e184412f82168d6b161423b80508d4f17846d6469d86d641ca30cc2510165181e01184c90871175e2af904919f2209a2e9c1b107720b2c27d8be10212042c25a80cf20d117262e483f08b9f060c08345cd82aa0d0418e45c98b3244040ab45bf80e6363a2dec2cb0a060fbc0f385ed0cd116e608c81068b5f122c20683d28ab7167c1e9848b082915465a484b489b70ee47f344d988160182266c39d05d6328225fc5a7012a12440cc84af872e030a252cebb06123a7222bc94f12a2004221cc43909610a5613e827915820cf4096403d807a0a5221cc03d11b5108e01e88c0882b00f43fa438f807a0e3a1fdc03d0f710ec601e8b4e875700f459243a1807a271a1ccc03d15bd)) (q (ReplayFast.packedGroup 6 0x19b400685d90d060fc402c86ad0b5610bc1a18367063606ec09280e5020e14c40ab8175015204dc519819f113a229c4d0892f1c220d84043817d0e7a1d1409f890305b206f4305891313b630040f141bd85b22684497808706c206bc4f98579050637fa09fc367025a08f40d7870f1476244c4f98331183611ec6ff4137801a02a42ec836703760394096842f07e206cc0d788d911ae238c46888bf0b0622f409b8e1106c618ac45a870f1476098445c88dd10760cc40d28083027e0a046ff41758362003421180a3046904de46888e308ea08f40d8800d035e02a445e83630c561b0c41686f90fde04dc41d8083016637fc0b0c1ef1c1504de1328b0116aa237202cc1b3035e19940d682ef0cda00240d8800d0d061a6402c835107260e5c1b780a902c2231c46b88e311a222fc45e858d0d8618ac41687ef02ea22d4120864d026e305a0bac5e9021e23720b0c67f113a0584806803b0bda17a44f981ed159220ac416882f0f3e1fbc3a281bd123e25ec4cd848502e906f60de89251236142c23c814a837b06f4087897283db22744db89a1125e261c4e2808708b1058644e819f036606bc177816112f226844a38903125e090404381ed16fe1cf450e8125024e3ffc45941ed836230142f08c1a82c3067c0d881b3035e1b4c564882f104a1d140b0824f010e18ac0de8dff1c16385449988ef050607b423dc2810f0d093e48a88e70b62093c12389290c1624120dec1b3010e18ac50e83071c2905864b3893911ea247c1208b7e80b306b434c81b3035e1994177867f0cda06c434181bb01ca058402c819f113a06f423d86d306ca2b2441788250e8a060403e8235114228cc1a7812d047a16c44eb896716fe23d22d8c91916fe239a23dc979128e22cc481835706520d3c16c85790c160ec423d45799342067c0d889c511461cf40c0807d010e08d449741bd80b206b4332867f0d0606f44bc88b3069e04b412d825508f7244c103892e837b2274336867f037603941b28ac9105a20bc3f78745030201f481188a1069e04b451d823d04c227cc316885b0102266a02cc1b3035e19940d682ef0cfe00240068683118e235c471888d11a222fc1ac858d069e1b0c096882500b222d412d82551172081c45e4059847a1b4c1ac8b7f034a016441d826511b9058633686650cfe06ec08380e5035a1a640d981af05de0024006868302ba06840de847b0da61b6c2c681610b62231c1ac86c3104a15e407145b183621a0c1b28ac9024e20bc4b3874513ae060448c807d046915e606885ed0bce22fc45a88dd049e2dfa0b0c68301ca1b6c2c681bd07e2002400688a7118e0cb41ac86c310523f1c2dc81610afa15e44668b7711a511ee0d686990cda199433f81bb01ca1a0c0de88e308f626822d6c5b521a511ee34c8979024e0d5c33686650cfe06ec07289b70b1e05f43a187ef0cca19fc35c812d047a179c23d89c4837b06f44db88e312f226844c3858f06ae049c1ed850b02fa138c3e58740837b16b436d81bd12c616c446446db91ae25b42d8c127114d06f6004800d0a1606f446388d106b20f6c56b86c2837b142c4538ac9024e20ac4b387cb143506b6332867f0cda176434186a50d460d9c0dd80e5020e14c439c83af035a16c40de85ad0dde1b6c4c289b511c2267c28583db15ae2b22377c88d114a16b445d889b1592142c56b45b18366052441c45ad8b5a16c236dc1ad0bb21a8c332866d0cfe1a941b381bb020e14c439c83af0d0615fc0de86ef0b6316c42c685910db625fa377c6650bb21a94351866d06ce19fc0dd81070a621ce41d781bd0afe0cec0d081ad0da6039434183cb159220a440c86b28797235c4688b07119106f60d981a90ab205bc2ec85e70c2506b62ec86a30cca19b433f86a506ce06ec08385310e720ebc07281b3136e238c4e689a10b1e067c36a8b0d063605bc1cf8327067a0d044898947116615fc583898709261bbc0d6890305b206dc0de89ad079641342694b078a160f6c23c8b06961b1b541d789a10ab205240d481571166261c23a857f0a160f6c583cb6d0f19264e4668993114f22741b288a69607124403049f393e602b6056862b0c46271236dc99711a2268428586da960302ac248849b13a223244c389d712352bfe0d981af16011ce62ec86a50e72185a57ec5110a16268a41cc341063504ae41c812b024e236257cc6d90dae270257bc00d0bb211c4878823a95e3074c3118e0a95db1aac2cd86a488f711ec318445987b611622a9caaf0aa52ba61bc80a894cb333c68884511a1927ee0b584d5118203c443a48a19166224c4eb88a093bf172c22149d98da6274e2ca84c28fbf165c0ab479d8fbe277c4e9808713b1154e6ee8ddf1baa27ec6ed435f94ca0d7a01fc03f0a360b1e83e8112856b154c0ab42b18de21e743d682b114ed0a4616382b502590a36146829102592b9e4fb83ee8cef414433b848d071d0e8e12a836f07452b9633486cb05992af62008abc95c31adc30940078232001a56fc0a316ae029256cc01517612b5e41587cb09c52b4e2ba8ad295ab170c5e24007800e017a569c47f15a52b2e2c68aca95a70ef421b4ad1834a1f82567c64b09a52b3600787a695971b4c81442ef86920bba519c947127222fc4eb891493b7232c0db88b9122624344ebc36114651f6e08689d713b5130e23f85750985) (ReplayFast.packedGroup 6 0xcbc36a85d90d5607b446b8357033e06c4006868305da0a8419c8153114a38e42bf8223124a08cc11e87088673067c0d981af068e0a7409680d70c7608f44d18577146d0bb629a8e2f1ca2395c83a85611caa394c2558073089231c2154c1b3035e0d1c652829c8453235c094896d06ae067c1ca83a5059e19fc4d9822911060aa449e82e505d6230447c833905da0cac197890f136a182c2f8433983620904119892485db146c36b912c855308a4441867f13661b5c1d2839511ae04a44b6835703620ca412782e711f208cc49282410df5093e33f8668845319fc10ec2e90cd104a602c8697136a093c09483391182220c10e867f05da0aa210ec24f00b21a5c4da812906722304441863b0d3e12d457f893d0c8618fc4d189b30a52134c17a866b0d9211040ab4129849e235c02c836d0d3e26bc09485890d2e26d42b88683045226cc33f81bb12aa23041ae888306b224f419a82d104390d6600681b3067a032c38c4229849e235c02c836d0d3e26bc09485890d2e26d42b8868307062554460835d05ae220c114821d066a0cec49e80cb1149087636a819f03621ac440b88230e7a2d040bf823d00fa08741ac42298daa067c0d882ed05e224f447c83350d62205c411873d168205fc120824700fa2494114890e87071a5c4da86d506da067c0d881b3060a0b34173832104660b3c17488f9127a2494441833506c2090481782fe867306c40d983050cbe0c84154c9b30c7e24f2127c8d700b20db434f89af02521a5c4da83390846255431d824f055104a60d9812502520c6c1a088a485530d742c485710d0605f439f874110321df435883830551108e02c88d7067225541278697136a1a7c1b6800d03663984211893d15fe0cf433f831b1366055431e80d71345108e0d98e610362393434b89b5001209fc31f89b306fe291c2f18e5c86731a7c4d78697136a15c41b6819f036206cc3418305059a197c1908233059e26cc49e8655124a18fc19a836108b23962127c35d053e1a7c4d78697136a15c41b6819f035e1a0c12782a10672108c49e833508b20a142f08e4888b31b540d886b11cf2208c1118b41124a08f4119442395fe19fc17689b3007e220a19cc589136a15c417b81b30c76108c49e833d063604940be82710e7e1dbc40c87d11eea1ac42a6833900e60832211c63b136a1b540cf81b104fe0cd432a86b10cfe205c411873d1682060411e821b00fa0d6609682311249093e334867f0cf206bc0d88e3f1cb22bfc4fc41ed87de14b42e441e38236041a0e3c2eb15fd06b6078830712d905ee1f7852f0b9104fe0668154826f01ac0e3405980120034341866d0cca19fc0d68059026e235c471858d0da604fc469850902f61a6446383590d8620bc33e8599075e055c4668475092215d4568883a82f71424471858d0bb206cc34186ad11b20d0c1b3831b0ada128c0dd81250a96039488d87d2827f04dc47188d70b1a01640d686650cfe19b400685d9036604fc356834306ce0c6c0dd815502cb0334083413f8a521b4c0d981af05de22fc004800d0d061a642cc83af118e055c46683590652123c24886c311ba20ec414883104a206947e38b4102ca0b6c44680cd10c904de02c86650cfe19b409b836f0376041c298813f0b3227dc0ab848f0cfe17cc2dc8255201904fe33686650cfe06b402c813706de06ec083853103c605ec072800d0bb206cc34186ad06860c6c0928155114e04fa0f1c36f037603942ec81b30d0611d40ab85990d5a0d0c18d84230762049445389c50912217a0bdc66d0cca19fc09b836f037603940cf81ad0bb206cc341817b0d5a0d0c18d83b1024a229c4db89bf138a14242b686d9141d05ee25b84b10cca19b433f813706de06ec083853101ca22740cf8059035a1a0c34c8599075e055c24781750aca04944538993136e25e44e285750a120d5c36c85c682eb06c422e8234826f016433281ad0cfe19b40d885d9026e0e4c1a181bb0d5a041c2cc853113ee055c24785f3023227fa09bc89d00b206b4332867f0cda00340d98683026e05ec34c8367063606ec096812502aa03940838175114e26fc497890306c209840be80a10e7e08ec3e884170a9a15b409f417b826e19940d68059001200342ec81af0d5a16644fb83ef0cfa055c1d7848f09220f4c050823b1fb62b3c0bd83fd0c2906f62848afd12fd05ee44e819f11de240c47c88e711e223dc47e88f306ae142c2ba8480826f0164332867f0cda06c42ec81b3026e039416683670d5a16640bd848f143d05ee02c86650bb219b40d8867f036604dc07282cd06ce1ab42cc89f703d617ca09bc059001a05d433281ad026e028403e81eb036606bc177867f0cda1a0c0de817b21f616644fb85f282f722740cf81b306ce0c6c096812504ba229c0bd8947125e2714489874505b20d8436c81e2837b1244132867d025a055c1b3859921f505d644e80590cca19fc336800d0bb206cc34183d907de27dc2cc86ad06ce0c6c0dd812502aa041c45389b7125e0d840be87410f96138c284813f819a26b209bc665035a016409b81eb001a176411d813f085a15542f9413f913a067c02c81b3035e19940d682ef0cda176434184210d5a0d9c18d8125114e251c49789c505b20d8436c817d0e8a078c3078912826f123c2f383ef0c122bda02cc1b3035e19940d682ef0cfe))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd640e5804113c62144311885a839706c46728ce9039633aa1acc1b1115a1e746ea432d836206bc72b8e4903de33b20d6c1b1046a22d441f88fd11ea239c31180811bbd04a60d8800d0bb2123c24a849d0932095c215812905ea17a40d6804719ca33a46758ced039711244f741ad8fb621a2094c49d001213e202dc05902ca197c36580510672440405e845905ea00ec09481ad0396016c02a85e9065a22f4464883b11ba0d64468862307b6020c70f4359848611d4004800d0bb21a0c245823b119a43e434a869f11c2231c2bd832f0d66207c37c87ef0166089c317432d88ea00342ec819f0b1e03c448b89591296212c36c850b00fe286438586f90f6a1f64196894f091608ec4a690f90af61a544ae432d8c46051a0e5c1ad007611d4004832d06b2072c078891712b20d84030894b0922142c4a7814b20a6043a1b0c49b091a212c4a7807f0c460e320e5c1b1001a176446188bd03a617cc24d848d092620ec468842b03950d66004849d093201820b2c0510672059402c433587b64152196c8ed01e222d20b2c6cb02c905f600680a1092202a20b2c66903760b9c1c140518672440423a80bd00b2176434180e50216041c1b9865f02ca12d402886ab02fa0d6436a832d11b226ec49f819f0b1e14345ae82dd0c7e201c37b87e1115215dc06689a4865b11d40d8800d0b0615c4196837d0a1a14241b08335158a126c398823510ba1cf485e892a86fb067c2b885830daa17043e68a0f0e76400c19a8b5d1276033444a833b15090cd62b889a912860cd40668a85115d0cb646f88bf0a1a0cd45ae863f0ffd01461b986830d2e2aa402841a18ae615bc44f4051906a00340ad85d921f211d412b80a90342127424c805111b226644c0885707b602046a34051801a02a41be805111be233446488d110761b5c2b781a5160d01461b080510dae25d43fa8131187106861be800d02b6176487c8475065a126c0d0850d1376237c4ba892b133a263c4e081310832188c75941a195f200340ad81a1001a02a402888cd11a2237441d88bd08320e1e31180831c450cb657c800d01520df40ad83610342014446688c911a2237445e856f0832188c6488b0680a3067c0288967131204c41ab856f0b8d01460cf832d12322474098805086c314342858982865b067c1b08087084a2ac429d85391c41068646c89991372279c493417d8b96171423a85d90d5626f44e483590b061b5c286865502fa122c24a8257065905f6470819f132215bc50789ab09a619dc12b899f09be24b20b2c05902160dcc083865f01ca0ce42e280bd001a176434186950d3e05940d0838702fa05740a985650a9a10aa1c3c4270b96171423a81a90916125424b825706fa2be4196838711a620ec2bb81a507950e1e0cf8555070e269c289899a8aab25f448d897b109e15dc1b08a12870f067c1c38923123e144e2bb8b06870f067c1b089e7132a21442bb807f08490cb6470899f1386279c496417d884e042c08382e908ea05f447089ab116227244c8819f0b1e15d415486d70f9a2514801851282fb109c085810705d20cb40be858f11be2234154875d117d05f6085810705d203942e28475001a17640be81250aca2aa4215417d8ca617640d981af02fa3fac30b417d865a05f40cf838711be234c45f8b5d0c7a1ffa213c50d0a1226a21bec58f0b1623420bec6d5065a17043e687e1084e400c410817d11be2d7445f417d82fa0df41ab87050d610cb62bb857b131506862e2800d0342159406681528343172c2e2800d0bb2034432a84d3087619dc215416580b21a7c34a810b020e197c0728339017a12847ed8be103420cb40b2888d1162067c2c788af0dae11d42708fbb0f1a15ec41a889e865b143406688ae8343039488084750aaa0cb40d0858f024e0d5c0be87410f9616b427041a1834211d446f88e10dae14342bf911d0b16234424784910476237441d807d0c3515560d088c512ea25dc2c786d70a1a15fc88e454d8bb2122c24786108673016419c84808a97088c6ef425783620034119823504ae028a271c67f091300240d981af090b14a43408a5e89031b2423dca1f0cd111664fd88c110c90ce602c83390cfe0b9c17282e90d92055c0048ff70be9108e45e80e910dd0ce602c8373036206cc16681070d92197c0ab852f03c704740b4c80d0be902f602c80bd0d9205a40f1815682d3016405e810b06e6041c174865f02d20e0c19c900c870717d424c85f086730e7c2ec8a3b04b60bb641a8614845308a40d881b307063802114c1b1036608847f241ad801a108a0b4c5b9017904a60d88339046502f646b805903620034094896d04521b2436581bb12aa19a417680e7110614c417a8a4702ae02f4153826b035a24f406581531d26177c74640bd836200340d981691de602f41198925044e3804211c0b9014102f60d981b11de6003405e8339014224941138e0082d3235c0738883036200340d98423046624940e98221044623e40b48e14884700340d980bd0672249405082210707088c70a4339817a00240d8800d046a0954562806085db08a402c86cb0376255446b812912da0d5c0d881b3035e0bb47208e4d1cbe088c49282330eb6095412b8259121e23e442a89b1042a0b4c38142ed825225b4183812912da06cc0d7822900b21b2c0dd866912aa09ac49e82ef136a) (ReplayFast.packedGroup 6 0xb8c16382fe85bb01441bc825d043a144c0558157090203e43348a0b01ca141c00481b3035e220c16e852714be220431d86530d2a22142c184a30ada0cd627084c10f8a1f2216ec3791416221c36b88832142055c283800910f617d452b805f009a080419a84bf025a0b7443f8a2310e6162c1548889160e15fc430433590f6002401d805f012a21fc23c833481f30de4298865f01f11206028825d1412144c26f8196879f14a406e438f830611c212ec51300a20e3c0c180ab04ba11c41c780ab0a260f3a1c7c0ab0a26055c240852f071d1206299838f871e02ac28981570012037429484808a670e3c055851302ae14ac40e853102d1120610e81b103662b94332438f80a2109c12e80ab0a26055c24083e914d60e3a240c0ab0a26055c240852d00a2109c1bc821d036206cc2994555834a1552240c051084e09741f7838f030606c402883790366087416680ab090115560d18832871f144c055847084bb02ac10e8051036206cc1c7818903060b34240825c8a970d3c094425d801202ac28981570a9614a42988051084e0372129c00d04ba094c052454b836201441c7818903660874299c1830a3b0b34334438f8156144c0ab80510a720fa41c780fd0a390e3e055821d0a261a4c29c805107d2042432f854b071e055c2aa84cf0a65155629c821d0156144c349854b071e055c29386bc871f055c00485d9036606bc14e8feb1446297c1c789df0c2d0446088803f0e3e272445788190afe1aca2a5c0ab0a26055c0048ff700a214e41f48109043a0de432f800901b6059c09686350bdd14e605585131156055a28ec109166614c40f14513843a01440d885d9036616742d4851d0d460dac1a1831b030e0b34336421d8cfe08742894047808e20fc4ea88688a2719fc28982e50cd1144e29c867f0156014400485131fee055a29dc6090be114e633f85f5049f0b9c127451d8bb216742d486ac8a2716a433244df86e219b21e5c2f1070502ae31980aa867306cc0d7851c815702ac2e28051001206c40d981af079619fc19c849b09be0bbc2f982a504c2081405c819d0a1b109c06d44df8672125c2ec86108673014405583cb0cfe00242ec81b3035e137c21e83390a1a184c177866d06e206ec07e80da8a1b17640d9860f0d4a1a8c1b5814f02dd0ce6249848b0156171402885db001a1764213850d014a06640ce836b06721ab2286c05106c217ca26fc0ab0cda0f2c33f805100120dc40dd80fd0372137c246805f100a17ca284c5d92369137e02880ab07960dc40dc875b0cfe06ec07e81b30b8a002400685d9035e02940cc84270c22110617780da884f17640a181410d590e1e0d88386879702ac3324387813e08d21b0c1b106ea0d8201fc2e3007d072e47f883f10d223cc47d851b088102ae055865f0c66176441a83830bde104417381bd900a185205ec49b0bdd02ae2e58009036606bc33481cb0d2a0bbc25a80ab017a126c24b83d3159e038a0dcc5d90c2902f60e58695015612d40d981af0cd20bbc3198009084e038a055c5d9001a072c34a90f9096a06cc0d7866905de1a5c33f863300a20de488081b10d060d3c096823d079608d4850823b024a25c40de86d90372097421380bd1c22183c26f850d034a02ac35a8419070e249428489228a1b212c135884c89bf24f4423893712761424220c1a50d6906e6341863303961a5c0d981af0cd20bbc33f805106f20d3c096823d0bb2003434a90f922020f2c11d90a1024a12d40d8823512e2110413084270bda06f423a81b8817b21440d280bc837b08ec0d9899b12b225cc4a0826b1c2106e636c86310fd61fbc3e781b909be24ea0dcc56d037a14340d285b303722152286c0bd0b0a1f6226fc85312d6254c0d28172888319fc1bc834f025a429c13343cb8c6619a40e58695096a0d3c33f805106f204b405d8427036606bc177800907960382213c5cb00122b3c2d7840d0882127a1e5c6690cfe01441bc81cb069e04b4319837d0306172c7eb8411040217ca1bec34f1ffd0ce6066901a825317640a18128861f096c2f941cb8c6617640e584930c21072e2a686330bb2072c24b8610854b06c40d7826100aa08120e5c051001a0de431982a5014a0fa4084811903950a962ec875b0c25072e334867f0c6601441bc85d9039604b42f9825b0c25072e33f839f201a17ca0d6c1b104b208ca0b2c0a507d104a60a086aa815725344c68965015624da05ec94f1336259c49c80ab8db2016e1a9830e80b30a9488b405182ca19fc0288339220202f402c81b10d96197c02d8129035a02ac0e5836184aa08ca0e5c48b001a17640be823b21f21a54308414b8362072a055c1b104ae05f40a588d1123e266c36c82450156214403f81cb8a963752055c94f123e0d6c0cf81af015609844e88ff5025a142c01d8055064e21fc32082d51659052e12b817d08ea06bc0e58359093609847fa812d007601541938361010e245c48d886f0a16052c2fb864086c3230c45e88dd10ca0d6c122862303460b547e2435986b222f4041883a839706c400685d91bb637546ef83db0892088c6ee891b092610aa0d6c339220201440b280590d96197c02d8129001206b40e58af486b3021c0408844839701440b283392202016432f805b0d9604a485341ad85ea429c0d8800d0bb217cc562848d092608d421581ad065a)) (q (ReplayFast.packedGroup 6 0xfc02d81570223148c29085ee80b706bc0d985090bb61764308834d1472295412d823d072e0164513800d04ba028401f84750b9604440b78fff0806109c24084bf06aa016c41d884510b6211c0cf8357044e1b64194405b834a016c1ab807f11262454494833305b21c0a02dc059007e1a0c46e88bf0db21d9c02d8ca911850d5626f81a50982237445e88bf0db2089c1aa832985b20ca47e144df9076049c41b44c1824e1c1a25fc8c5109a01fc48c4481835e17641cb81b302de289c2408d3f035e06cc52a825b036212fc0f783830be6382c32e81a713e512fe0d98cd119ba0c1c3ac4481836206bc6f28ccb03de378a213c8b5107e239c47988fd11d623bc448807f0652049c2be8b0e8807002457a436b844e247a088c475035e06cc28485db0bb218441a68a3914aa096c11e8059144e097401f8683022217cc0d389f3039610440d3800d014206c40d981af07063614330816106b224e44f789f482c3058466d41cb93e622d441f88f511ce240c59080870e6a20b2088c059001a1a5c34a815a81770974308405980b2002401f85a301760cbc24d8b75043a016405d803f03960dac20180090b460cbc2e5849b07da157c28280ff028604440d981af163a110433344038bb2003400485a3065e125c2158c65163e03fc524436b8176016401f85a30922055c1b58c6506fb13b4238436b807e168c02c80bb0922072c2b0846e865f055c292837c839702ec1b5805906f200fc390832f0b46002420187c704ca0a8c10181ca88070dac05d83e900b200fc2d1865d09de02f40ab436b8bb20cbc01f85a30d5a0dac0ab8059093a126c20181ab0cfe17ba201c49d093609842f9437d8186030413082a286d70cbc2138009017600fc2ec86ad06d61c8419ac51f01b90cbe05d803f0b4617640cc90a106d61ab2144c12901c109760d7834d051102ee12e8009007e168c05d85250546147c0d981af04061af452f425d80b200fc05d85210a460e142f740bb80b200fc2d181570936127405d80b9065d087632e85ee8397003409681ab0a96056202cc25d007e168c02c852502ae03fc0e5800d0bde0e0c24783ed06c21414052821c84bb00fc2d180590a4a055c07f8009001a17640d981af0cba0974177833518ca065c8338adf07261ab422e8b1f06773ffc0714335836606bc01f805901fe072c292865d04ba0bbc00482f500c219fc2ec842701c6192c10081ab0d5a157c885840309a5097658e803f0b46176450490670d49016601f85d9036606bc02c833504ba0bbc19d84be866b072c004805f00b204a64058a9480b32a6402c8129084e072c01f85a307f6197431985ee825301641be8059039600fc2ec81291532120432a8335097f1974352433586d60cd2240c03f0b46147c0ab81290012176419b86a30d560de419a43378a3e12fa05ac30f066d01660e5803f0b4600242ec80590ece0cec2408a490a3e055c05a86ab097f12b458f84d308760f4a05ac00900b206cc0d787670396017c05a84be890301643b381cb0012017c05a81b3035e120425fc2ef0be9120601f80590ece0cec0e5800900be02d400685d90d4a1aac2f9865d0ca60c9458f848f092a10aa19dc1b30d390cde004805f065f06c40d785ef0cfe17aa17fc48f05bb055c29185f485b70024163c05f1529094e01f85d90d6e1af418a86130a3e1e8a05ac009036206cc0d782eb14ae081452a864f14910166004805904ba036a02cc1250396002402f81110d06094c16380591fd2295a02cc00900be155447f88ed11e221a441f88910dae0b8c021848700b20b6c4724059836206cc19b8249016a32dc02c8cb885b7182c306890111e615ec19d8aa0858f072c86842538bde072e0e5800904a600fc07f80db05ba17641638fff21323dba163c03f0b4614840ab8499058e124c2a585d90bb60b6c30a42dd84a600fc0e580ff0bb200340d385a30a42055c249842b00121d9c0a18b1f21350b6e51c825b07050916122825110890b1e129803f039603fc2ec800d034e168c2908157092612642ed8009035e184430a8a270d72197451c80a5072e14340cc425d836606bc177803f0cba2c72129c03f0b4614840ab84930932176c2ec81b3035e094c52a86110c2a0d2451c4253807e168c29081570926126428441cb807e168c2908157092612640d385d903960e5c0cd82530c29087601f85a30bb206541f48a0d20c1072e01f85a30a42055c0d3800d0bb2044c052819507d22834356855f080a28aa089c1b106ea08ca088c03f0b4606c400681b3020632741b883050222069c2908157093627b2088c03f020606cc0d88371059a0b9c07cc6610be902ae47a8b110395014622f83ec807f02ac289815710b2014410e85130156055c12e853906f203e43348a0b05ba0b1c26782ff04ba014429c83790d06087428980ab02ae120407c866914160cd416e82c70a4e428407285070bb21aac2b28417007e01f44d9898312ea2724197811102261c7439187b50df20b6c1c3809512562174243804314290b6e4c1899d0fea11e42c5845482230b6c16f894311fe035c52b803b02210cd600481b306360d0419e80da85ff00240d981af06fa200406d42c780a20de412e821d0a2602ac0ab848101f219a450580e50a0e00240d981af14be18ec3298695058e26ec4d4856d1366160c2518334858f) (ReplayFast.packedGroup 6 0xd1c405829c840712bc1f681b1017e076c53741d58446386a05fc909040e252205ec00d00b202a409380ad024a06c418980bd059e19fc10e80bf06720bac0828203048e23b44a7862903aa382a123c00d015208a40a581b109060a9c3148e0a8407003402c80a9020a08f402d8905117a247c48b8203125621bc2c986d7042a1cda11ec1b1036606bc6f98df5038e21e46e9421d801a016405480ad036206bc52c80bd0cfe02b4093800d00b202a402d8131120a22f448f8917040624ac46583310b261b5c178873710dd04c61148285026102fe00680590152016c48a8939117e24c44838943038e067c1ae8593047e1b5c653873d042a1e1a05ec0ad024e049400680590152016c0d88aff0356098413280bd017e04c40e38285128224e44988af111d5071e0d881af065a37fa098c1b1065238aa05fc905117a247c48b891511ce24a40cf835d0b260b4419888a30e7a05fa05ec1b3035e37d411488cb122902b60938693001a0164054805b007e01fc1ac80bd04520d5445e891f07da0d7425785a1013a0fe41a18203038e02fc57f81ab084e099416880ad026102fe0068059015201fc1d28712817b01641ac807f024e00340548009036606bc05e82f704d6054c2138a55068e0ce414e82eb193e02fa05ec05906b201fc093800d0152016c05e88bd123e24641ae831305a6080c0e38131059e0b4457f8426838f2414198821d038e109a101c05b120a08f4123824b0356239c49482030f8d0b4e02c891f123201fc349803f0362114422782d3013a12bc1f691b885a7016403f800d01521a5c5ba89f2843b241403f800d015200242ec81b3035e0cc42138a550672327c3c2413180b222f42c9819f007e1a0c363892f0b421a5c34f865d095e24b4493892b12361b542b884790a2e1e4205ec05906b201fc093869300b600fc0d881af0d06089c1ad8131017a234445c823f043a22d40e982d318be3c2c761844b089a085478186c707da238c2d084ae843b016c02c88b900fe1a0c13081ab059e19fc17882eb11be219421386d70346146c19887870f16209480186c111c61a5c5ae88e0817b089c02c835900fe049c00680a900b6021c486821d066e06ac33f85f1040602f40624337844e01fc0d881b3035e098452a88f5084e074c0db8ec2843b01640d887c704ca06ac33f82030bea23d402b81d3020a21fc0738e56826308744624127801a0164054803f001206cc0d7838507f2049c098807f093a1f1c25781570a3e148c29285f50657080c52f421d810e259a098c00d00b202a40d98d43070a003402c80a900b604c410e8337120a22f448f89170b260d740cf832b036206bc1838de51bc62fec0bf82a104262ff219bc1b1060e088c6f2421d923218a44b3413183620e42093c385001a0164054805b0362087419b86670262049c1c8cdef1c160c1c48c837b83b62522098c00d00b202a402d85d9036638541148de706f622f409889270d2a184a093c37b024e2434103891e824f2be40938911040e24a2093c623120a22f449589170656092c0cf859306ba0b5c13583910e6e24543a2886f02fe032c093889286f725cc48c862312cd0cde0068059015200fc2ec81b3035e19bc32e86a513e61abc6f78e151bfe38ac1838402843b0e141fc8059007e01fc257821d066e19fc32e837b0be609840964337807e0e141fc805900fe12bc2f7421d807e0e141fc805900fe12bc2ec83370692087219bc03f070a0fe402c807f095e00242ec85ef0a4619740ab86a50d5a0cdc1a78756895f148424d815687f300fc2ec859712690e1602c805b0bb20e141fc8615001a02a40d88b7500fe4652241c00d0152247c468887f01ce052a1fcc385007e0fe42d0809d0c1227ca1fcc38507f200fc004848302ae14840884483892a27cc32e883487f300fc00685d9085610bc34f848113e612543ef4385801a00fc2ec838507f210bc34f8481087a1f7a240c5230ccd0fe61c283f907da003402c80a9007e002420a807f092e120404e81108903003405483ed082a01fc0d98343095e0c6a213c9151272021c45f4415836229b21c2c00d00b202a402d85d90c2a2dd41c244039f2a0a14322876a87f30164201839f07f1100e0d9831b072e01641fcc00d01521c4c1c2c07f1a9904de153813686b3230c4a78087122d0d560d9835486af055c28f881c86ab3844114891e866b149419a434d8362088c702428980be0a22199c1b10446333a196c2231be50ca61118e0c84bf14441fc425d8916072a0b7c4eb02ad044620a8442813b00fc2ec859711b5016e088805b0c1e05bc04e805b0c1e183401f85d90ed2087610e86a482df00fc2ec849304f6236c0ab411180b61834088803e80b706bc01f85d900b6182c12f86d10f1e05141c98aed0d561d6c0b7849d070a055c192881c82df17643558aed00b200fc00680a102de10ac2a681cb82ae13ac238416f80b200340a9803f0aca139c319815680b706bc02c803f09aa176c004800d0bb206cc34186110a12289c1a6825d147202841cb823d04b6016c2cf85970b421ab44f985f306360fcc0aa81cb02de033442483d705b201fe1ac88d110a201fc48f42d99c56386c6ff88991c4d05be004805d0be219840b741cb907e23cc24181ca82df041400680a1036206bc196816f02c237fa0b7c3590f3a2344073894e80b7))) (q (q (ReplayFast.packedGroup 6 0x165c2788643007e06cc19183e1136e25b434389b5209a08ca1f0d04d046600fc0d983230c861a040d883e122211a064b389a10d0e267a119c03f0362003435d8393073e08cc05483548cef150c2a48e9c8c9b178c30546498bc63a2a323c009228519161b782568c8706cc01f81b11de90eae25983ab096918fe036844b074d18f626a8445202918de039820e8c63140c085462f94ea153c259462d86da1b3a28bc45d0a2d189e11382231c0d188e11189fc8c231274052460f8f2a389a306c0932121182e3058307061a3caa305ce9906123ac227ec09500bd05be27e816e8bef2c1407145db861a2acc7ef8c768b9317ec21e87df0731136e01f84da8b8f01dc56145b989da055a2dacadb06022d0a2d9c3e9059d101e880840707dd03ce00a80f28b6300646c145af80d625822d6c54f02ad162621e81568b0b2ecc18683091d2d15fe18481368af735f400a8cba83530fb41f884ff0351101e20381568af339bc25e8e6a8aef3dfc3788a768aeb308488a42f384b60bca2b9cec91d023b840018e468ae33bfc2a18efa8adb149c0ab45659e9236d22b0c6af0c9100e601880391a8d0b0e03c82c281f7137407d438b80321d443ba86f120423e921a9c64706a60b5c1c542b185620ef453b42bf857e09e22afc369145a0c6a2a5c5a301fe065a29dc5250fbd14e624b87de8a6723a447380108a37164c0bf42af80ea02a214ac44f044e3eb213cc22b052a432413c428b813604b414582af04f1145e23281568a2701cc286c54307a21d943b9850990da0ffa275c0151971137e01a80311bb9130663281950b4e0fc2257c2f12145120e2418f350a923cb2241c5450a8e3cc223ec02708d300143768749151911365c79008883b178476a440388622ce21ffc073204d0a6601280d105323f6480741d587fe075470143ff8442089c77e40658cf24134334837300c90fe62d3819c8697149c1a543eb845a0a4454743c78596042a149c02105250ebe039880e822b068c08a41318262071a1aac23b06a90d7e2c6835e874b005c1f5439187fe29c21c2c071152502262e2808886b301c4531435780e21072103c365040d0d2656a83ae868f0dc451e433b80320f1a19bc59917310cc629381a8865b19e4329834922c10cae33485a10ccd0ca60398f8c86270ecc5c242ff8bbe3532176c5df1d3d0b6e2ef8d7285a728ac19242cf8cda199c51585a30547148c0ab4127824e017a13dc0ad10ca21ec4408a4d1116274c43e425385aa0b8c4ad424b80de0c1c3d08f768253017c0944249846a01fa080c1b1020107ce1b4825682030da43f3405b844e06c40d7824880b3098c6a6403f80b200fc02d85970b42054202dc05b04a6016205fc307038902b60cf81a310c9027648283311229016601f80ad0cc202fc173810100b202740ab80ab8a4217d202cc101017e0e940d88395046602b4173803f0cc2016400680ab0bea069c0f941f1927218ac48a40ab817e02b4173803f0cc214ec02c80bf074a06c41ca8233001a028405682e705d2002402e8101073a00fc33181f10cc206cc34185f5034e148403f81570b2e0fe418d81250156092c4f181c7026205843138946849706c466d85e1199d040605f80ad05ce00fc3308382817f00fc05686630cc2016c0d881b3017e0c1428084ef02ae176431b82ec817f02b402d803f001217640d981af020204b41b383f90d5a02fc16782a304f60fb4245824a84f709ec24c8614859f07c401f8009095a157c19d42a3859228aa05fc15707f602fa103c59503010406056803f0cc2016400685d9072606ec280810109de13ec0ab82a306860d3c35681530aca0b3c10342a3815a0e4c01f81bb0a0213bc0ab84fb020219842ec86a30d4a0c4c2b282a3059f125c24982da854702b401f81bb0a0213bc0ab81010cc200342ec82078856069c24882da83e300fc2ec81b3035e29541728321053a198c1a486a4824f06c404b8234815b07c401f80ad024e167c02d820706ae176412542638362089c1118d40840f00fc05682070b3e069c123c2ff034e17ca103c1f1001206c40d7820714623fa41024207824e016c2ec82630c2907c6093803f015a069c02d8059001a1764103824703e2099405082a314ae17a430a42a3807e167c0d3839d0cfe3ffc2f786f5091e11ba132c1b1035e095445b8204848f081c09380ad00b600fc00485d9036606bc123824b891e1852124c2211d85091e2cf81570a3e1494195423f80c20a8c2488a04840f00fc056859f034e081c29189c6840f00fc05681a70be9080e2cf815709d611a2093c03f015a167c0d38009036606bc24581570a3e149452f880b01c102b602d8059007e00240d8800d0bb206cc0d780ad046a095c051839506d20ddc1fc86ad017a055c19280bf8a4a297a05ec49d0f0102b602d8059024e049405680bd017e241445e891f122e21141ae859308fa0924103817e817f02f40568127024a003402c80a900b6071c09880bf0626080c19c8939117e241c4238593047e11f410ecca7040f1cd43a14203801a02a40e38131001206c40828247129e24c457f82eb0c5201740b088ec817f003405481c70262054c05f82070406041412342079266081c4834203868e0ce205ec0ad024e1a4c00680590152016c01f80bd02a60fe425783ed06aa080c25781b3035e245c48c826b122a) (ReplayFast.packedGroup 6 0x6cc19181b1035e01bc3dc8e5309be391c05f860700323992040c0eb02da02141b5841f08a210ec29a84b50966147c028803f036206cc18383091d6a37c474a82a7129e230c20c844b01022534305884b092e233a21dc1b1036610ea228c53500a200fc0d881b3060e0c2475a8df11d2a088448f914b0896182a20fc051060e014401f83091c790dae075816d010a06cc20f8aaf06d610e44cc88d910e2021c4934439807e2a1a1b5c1b3155e014401f81b107e2182c11a843908a20daa21cc03f061239ea20fc0eb010a00fc0d984390ad213c42cb841f0c15108e2118924883f03ac0b6808500a200fc0d881b3060e0c2475a8df11d2a0884225841f123e10ee18290c2887303ac0b6808500a206c40d98999110a23640738957060a452c8618927010e0c1c558416d957e319425a40eb810a04dc632819306e20dd42128177007e06cc1918009001a04d44b68949123203ac110814a826f05dc01f856b00a206cc1918009001a10944b788c7026e05b42a485471ce615fc710416d88721514714816d1ced10e6712816d1ce904de01f81b3064615ac4b7817700a210e471e81371be110e621c8ded0afe38da21cc5431c6a04dc6f5442582ee014401f81b3060e0c243f18e3d1be21a3c00c80150b0a33dc00f864c82ef00fc2b5805103660c8c0d88ba112de0c1c8af4085807e00342ec842f010a159c598859b0cda05dc01f800d0bb20214598842f0ace167408383f10b36171429a8051036206cc18286652186179c4f982490663030c03f4177807e00342ec8085085e159c2e2800902ee0cc402f826101851086028803f03623c5c7498f031e22395c18487fc883f2304153845914850cc60bb803f001a17640428b31085e159c2ce810707e2166c2e2853500a200240d881af14d246a403f824913e617a42668a56849300fc0d88e1f1c5a389c6ef8e0b061243920bbc00900c605dc3e385f282ef0024031803f001a17640428b31085e159c2ce8107008e00fc00685d916620fc421785670b3a14d400481b1036605dc198824914f50cc6028803f036206cc2c28d1d1a16339c8728d20850f27cc03f8cda810b1764006842f0856153c2c48009098a2922028c08504520a1c198803f010a08641e0856700a2107c42c8516883f0a1c198803f010a08641e0856700a21764006842b014a0f8e24b885902ad0f060068ac6850f021410c833100a200fc004800d0b2e159c1438421078202a4052853909d2065c1c983db9ffe0cd21e0c22901090a1e0288331007e165c2b384ad010a0a1c0ab820900122922143c5d90b8e08a2042c051001a1764042828708560f0429185c887830cc4042800d00a21764143842b078220d43ef43c18662021401f859709ce159a143c03f03660c8c34a8331010a165c2b384ad12d6002421c891900a206c419b81a702ea25944b18157077a139477585e31e35021601f81b306461a5448c833100a21a64042859902ea159c0f6c28702ad021601f81b306461a5434e89790d3225b4028800d0bb206bc2158967010a07b41f1843f0bce25cc30f8f211d3e3b3400c8fae83db02141f9800d00a21764215843106621a640f68643036606bc74c8ec715661d943cc83c5087e3c6a042c695007e06cc1918967001a01442ec842b12da1a744bc858d0da60cc434c81ed0c8600240d881af12c6142c1ed847918ce3a647768ec715661d943cc87c10876403c258896b1e36107c79383c10976231c7d78365010a00d4212443b886212dc29490b508363c9c78d843b0b591a761988699007e06cc19186951232014400685d90b36454c2b3842b096214a42c44699807e06cc191869512320cc4332859b15551a5e4db83db130d1a4e8128256824f00242fa812704c9192630485ee8adb247449183bd1235101e246856c87c3247c49283db12350cc601f81b306460cc434a896e866306cc3218051080e1a4c198823303620f843244695807e06cc38d467b8a5219ec2988a5e8d271764006842f007e118433bc3ef08cf27dc843440780a200342ec90f9080e05bc198440780a208cc321803f03660c8c0d886490f4a0f860d881b30a8e178c778433180a208cc321803f03660c8c74c860b1e4e151c4b74233801a17641d540518c8600fc0d9832304660cc41f0848300a2452c3dc8e9880a308cc24183e10662190c01f81b3064606c433b896f0c16101c0d3846700a21a4a233c1b30c860f8433b82330906101c198803f064625bc0b7860a880f0cc40d9803f064608cc241896f0c16101c119848307c20cc4321803f03660c8c0d8859f096a19dc4b7860b08ce1a4e1148235124d120e01f8b4887c30cc401f81b31e4a0f8427885690d310cc60d881b30d2e08cc01f83310aa2167c2b48694866300fc2b5869507c108ce01f82330ad60f8434e85e306610f8601f856b03660c8c74d8693090625ba198c643007e06cc191867712de182c1f683f1080a05ba119c643007e06cc191823309660f8434c869f12ce25bc2a484191d322594278833107d91a7e25a84b30a3e00fc0d9860b09e2218c1f6469d8c8600fc0d9832303621ee474546998366452c79246978bc63bba1f0c23307c21a4c34ac643007e06cc19181b10f721922349c64303660c3474d43e1846600fc0d9832312de178c32181b103663bbc2a48e8a846700fc2b4859b0b3a)) (q (ReplayFast.packedGroup 6 0x6c40d781db1c5e38fc72b821f010e06bc0d88e3f05aa068c02882830ae9021e16a81a303f208542ba4081807e06cc1918009036200340438193015a31940ba8135118e02044a480e7046a24640a5822704422e5a040c175007e06cc1918193087624640d88081015a069c4b1859f01d6002400685d904ba10b41e989650ace12b40ea83bd12d505d605680eb0102014401f81b3060e04dc2f1860b08b605ba056c193010e02040d880ad0b4e08d40ca8175083d06560d8808101d602b411a84612016169c0c98087007e06cc19182091232052c1138221084102b60c980eb010e0204028803f03660c8c00481b1001a0674056819506be128411984b10a6a0cdc20383d306fa04d44b688c712ca08244b1850f0b1e11fc1df8e311c9e3764611822107f2092a1dfc19300a20efc01f81b107ba376c7388fa11ca10fe62be911c86fb021c0ce8193083e066421d81758846014401f830702e90826004800d041204d21afc081032a03ac0428470860319f43344199918211644414195810200fc33b4193810e020418080eb032613ec04241938102167c1be815681d706c411a8087010203ac0ca817703260664180c3f9020d06662cf85b908d50656040803f20161544553846a832703ac0408815007e06cc1918081010e03ac0c981950332154421241998012003409a81990b3e169c104c96d01d2231a0ccc46b02de2b9c33241958102120c01f81b30646107c48c896f044237746e885491bc1064e04080eb0b4a11ba075c081090608ec8a580ea82eb05d409b417b8bc21142075c177032a0204246848b091e1244241803f03660c8c0c9817b01d5064e040848300a200fc0d98323060e25cc0c9896e832b021c04084910012123402f848f0b8a06c40d78199072a0e5c2f5408790e2021c0ca8695007e06cc19181b1123208841138e92832b021c028803f03660c8c0d88df11bca0c2448c82231bdd05ee0d9803f00120f4c2c2813700a2129418487e302ea37c400c891b123a00c42f18c6f077a2cf43054175861208846f8413780a200fc0d8915e810f00fc0d9832300a20c1c0ba8081090625bc09b80870922123c4b9817b0327213401f81b1046a246425f836b0a9220f4707417b810204dc0ba8195068e03fc55a823a82eb04dc0288307010200fc0d98323001206c40c984a1041208cc0ab8337091e12340ba83d312ca25cc4b1891903aa0ef44b584ad12da142c18090a102f618844bc430180a20c1c01f81b30646020409b81930412055c0ba848f12e6124442684bf0c35064e09b8081010a055c292852f145d05ee09b8051060e00fc0d98323214206541a3897901ca0d7a09bc051060e020401f81b3064606c42cf85990b4e402c4b6896f0256225c11a8919026e128c0b6c0cd12d504de0d886230c1d021e0ab846b0a4a14bc1f74085807e00342ec85c50ace43e2040c087010a06cc01f80810c1601440d88309145102060b6808109e20fc42d184ff026d05b60428051060e05b401f8081010a01441848df11d6a113c228416d807e020404280510362021c0b68177061205ec6f8416d807e02042b480871332021402881b1096612d40b68df11d2a05ee1108235123d05b601f8009001a1a2c34489a1133e198c388845704d624e2043c085060e0142040c081001a1764215842f02da021c2ec800d085e0214028803f036206cc2a7859b0b3a165c4d088d107e2265c3058871123e114431184dd0601021e2ec800d085e0214040803f0366021c29d817b07e2166c305887108a227cc0c985e70cc9064e34b862b07c1021e2ec800d087a10aa042c081001a1764042842b085e021c0b6c43d02f5021e01f81b3064602044b38085001a1764215842f10e224640b683f10a6a0144004854f0b3616744bc87ed118e021c12480e513ad05ee01f85670412055a0b6c00d0a4a1722042c87102da00fc2b4859b010210e40bd800d03660c8c0048085118e259c0d889190fda021c536416d801a00fc0d98323001202144638967010225bc0b68525032616840ab88711232021c32e836b083220d44b2436b8362189c7114193807e06cc191800d0012021446381b1046a0daa0b6c1b1046a00fc0d98323096a05dc075c919044603aa042c08109d202140b684c103260dc42d9416d8102428407f80fd0cd902160b680ff0969020601f81b3064600240d8800d010a020426284df10e211e44b388c712321fb4274896f177203ae01f81b30646088407544e9807e16742b44479810a11e226fd0a1099b041c3318104898b0204042816b020e041421c866310e20dac23cc45100a200fc0d8830706123ad474a8df10446113c48f445180a200fc18383091d790dae01f81b30646259c48c87ed010e03ae6f78e230f7238b2040c085007e06cc191800903620034075816d010204d44b388c706d625bc2b4843909e225b407488711232021c2a9435f86be25221b5c03f03660c8c4b3800d02da0024463836b1232021c29a8479098a252407384510f723772262c03f03660c8c4b3800d02da00244638919010e12d4331914b0fda2ac43dc8e2288f3259c48c8087007e06c470782231c590dae29a800d007e06cc191816d0012231c02881b1035e086421d894901ce1144037836b1c96396c6f080310c0e02fc00c8e6888a338d46e8844b229638ca1b5c051007e) (ReplayFast.packedGroup 6 0x3ac45e852312560b8c316892f219e08e43a0414b807e06cc0a5413780fa167c0288125007e06cc292815701d6123c24584910312053c0a08929108a0c74493889303420c9c58741158b3e00242ec81af012e017c2928157091e122c51340ad810e00fc0d98135026e123c22f849102ee454c132866705ea045402380ac82ef00fc0d989191236245c422828f015a0bd4021886e82970e541ce831c828f00fc04f888e826f167c0ab8523026a021c01f866722a60a3c48c4135807e06cc3308aa9026a0d9c18e839d0375021e17b80870cc22aa409ac12b036206cc1828661021a167c0ab8507018e049c48d892b10de2114171848700864152095c1b30cc20434331807d00a2049400484fd00c6017c821854109220c94495886f125e22f428a82e3219e202433a410d8b3e1494059caa302ad021e17b80870b3e014401f80b30a4a055c282848f091612440868917129625644a6884b22a6027c36c866712be410c46182f50b2a12b401d825f12a5043608681b3025502ce043810d0b3e06cc0598157091e124408a812b854e366a08ac00900be052c48b40b3810e0434291851f0166049c48b40b38166025c04a886f01ce22f2086c03f036639741848e708167002414440ad9a320a9c674408788be05ba040c1f1128d0146028817b010101460408051060e04da042c00d091e1842040c085010e020400680ad016619b42d486cd04ae02a2059c0810172064408640ad807e06cc191808512ce021c040807d0012003405689790cda199405c8371021a03f409a80b30c1a0e8c0d6884d025623ba059c03f03660c8c0408085015a25e4043896d12ce162c03e800d123202943f683631f9620b43db814712c6126c2968156815b00fc00686cf15562ba2042c087010200fc042866d22a61694822837902fa11ea042c03f03660c8c043896d00120034056810d01fa04d42878081013e24641b8904512f20d8c2c68095109a090c2d3808500fa421c4fb8963090e010c059870b022a20947dd86c309c2128429b856712dd02b6042803f03660c8c043896d010201f4004800d118e163c056904512f20d941038745105e421c7e5867f0376041c29885170aa217840bb40ad807e06cc191808712da003400488c70b1e0214040807d06a20e4c1ca837306de060448c873d0e8a20bc05641758a5e05b629885f4815b25e4369896d0b1e067c01f81b3035e421c7e5862112e617a482688ef053a1aec120893313d22df2042c03f03660c8c043896d010201440728085054e2524056810d041202e417484830aa2421c0dd896f0a620dbc17e89190132088c26e8dc4821b06c40d98a0906e2199433f82cc8173003432280a8815b00fc0d9832300a202141538949010200342ec80ad017210bc2b3859d0c8a0f0205cc0e5036600fc1918051010a0a9c4a480870102145c843867f0a6206ec1b88208815b039401f8087010212c408684b50a9e020400685d902e902160728087010200342ec80ad017202140b6817588560f8c56f416d810e02b404284b1007e0204086c5170a52421a042c081010e00fc0d980b90012176400681af0ace02142178157210e19fc33d40b98bb20034232842f0b3a166c34983c0815b00fc0d98323010e25b40408009001a05dc2a884b50ad213a41e088c704ae03c41b78948810f014401f81b3064600342ec8087123202b42e1859f0b2e168c1cc825706de252405c82a7140605da05cc03f03660c8c056859712de170c2ec800d073206c405c817709ea38bc72d85491ca502e601f81b3064602b42d08979010201f400680090b46231c1038745105e1d0c3db874120061cfc3d7859f010e246412b89670172187c4b9836f12921b4c1c98365033e165c4b7858100a20a84361868512ee1aec304863b12ca19c423b84190ade25d422a84370d52179c1fa8962817300fc0d98323010e2464056859f0b46095c1b789490b4225e40068009118e0d942cb896f0b8617641cc8581010201f402881b11f962ee441782a70e8a081a056c03f03660c8c0438919010202b40ab810d093a126c05c814b84ca17ca086c03f03660c8c0868967010e24645558979010201f4004800d15be028c426818f06c203fc0d688ef026a04ae4b980410c3e0e32086c0ad02ae11d401f81b30646021c48c8aab12f21b4c040807d0012003428b81a70922123c24583870ad2258c426897312ca231c4b781a504a215bc1b28595021a21dc83886570e161cf40bf812b112e14440b6410d834a146402185c10e2a1862056c03f03660c8c04389191556120401f81b30646021c48c836f0a7a02b412b4087810e020410c800d0a7a02a407580ad072600241ed40ad8a46069c0d881b309de0b3417385f4810f0864040803f03660c8c04388770a4a02b407585a30a96055c1bc814a81d70034054817d0b3e055a056c03f03660c8c1bd4087807e06cc191894906b6086404081af021a068c16a8087020a27c40c7917b12f21b4c277815701d6052c2b481d312de23bc2c384fb0cce2fb4111821b1f9620c45a08327042a0bcc4854087807e06cc191894900a20024006808701ce0a9c4638a090b4602b4539814b807e06cc1918979043202040d880eb0ad225bc5dc87ed0c42259c247897281d700342ec85c708ba125c05240ad941202042ec817723b20b3a043c35b00a2)))) (q (q (q (ReplayFast.packedGroup 6 0x148c0ab848f0cfe06cc0d7913d14bd013604380a1012a0134028800d0bb2041c0c38143016643e450f40b3810e028402680510b9e0fbc11d4087812a069c04389f681430254298804d00a200fc00685d9036602842cf80ff02ae123c24580b302a6153430a8343022102ce0288167012a14c4050859f02ae122c24785d9035e18541878216810f021c0938341028d02860268119012a14c40d981af029a02cc17780cb0142051e0268051001a051a0a6c0950a620134028800d019a04d40ab8147830e16640aa41358916123c04a803f0bb215343258b448167025429880510012038c0b381270166055a093c04d00a200fc0d98187010e042c1b3831c8167025433f85d9024d02862a68156812b0534059804d012a10242e185cb00a20e3c02680b309de041a04ac135028e028402687c7012a04142fa813785ce295a09ac0b30b86172c050804d00a2002409a852509da017c0a7813714ad053e05085f4829b02cc05081e30099051e05085ee828b17340ad413785ce0e3c08240b3814204d42cf80b282570e5c1cf831c82231e3c1cb831c8143069c09a4097807e06cc19e831c809b00fc02681a7012e04540438466812f01340d3866d0cd216944fb404d812e013433680a102220bc404b804d007e06c40d98115059a199404383930a6217a489e81570d761532088c0a1001205b4088811505d2021c09b41118222025e050804d0b4a04ac1b980970a6219a204bc0a10b4a025c0958395001204de0ab8b031fad04ae01f86ce821b0ba40dd4097814201340d881b305e2025c0b185310a3a02b61b98668812f02b4028800d0bb206bc247848b012e0e5c1bc815301cf051430a40ad807e1f52050c04d015a0284248810d02560db4073412b821a0454088c04d0cd904360508491009a021c0ab88ab014212440438157015a013407383730601039e0d881b3059a039c33440a1815a0284026803f001206c40d9805f201a0e5c1cf8305063a021c8a740ad8142013412740a182220284056804d025604dc33f810d03760dbc0be4137809a04d601f9086825702840d881b3015a04ac0284111814204540d881b3015a0144088904302570624166867f0be9044602680ad01420454043803f0ac6145c33e908681430134050849101ce17d2086d00b03d9039e336867d02c50286056804d007e00342fa85f301ce02848a9866c81cf123c33f8051001206cc0d7818b01f102b6004806301ce011c02683ef036217cc24780ad0bea04340cc8ce90bc63392086c67f001206cc0d785a701f312140ab40ad8be6123c02683ef022a02b2075c66d07d20662073c04d07de00fc0d98491018a0e5c1cf831d015b11c4043c051001a16642d3815a809b167c02682dd13c20136026859f010e14940ab848f015a17bc245848f00a206bc073816707fa06e2073c009036606bc07182ef0a9902b62cf852502ae014401f800d019a2974256850508b6158a043c087009a00242ad859f00a200fc0d8800d036606bc0568157091e124402f8a690bde19fc7fa8397073e066c18e815b01ce12b454b40e78bde19fc00481b3035e19e452f40ad809a167c00485cb0a46147c070832f05d6017c52b4043923621bc0218844810f01342cf86610bde123c0e5404d80a200fc00481b1036606bc0438219015a0c143318661022a043407382e7040a00ec02684fd01d6410c283851f09ce0d2452f863b04f617fc4e588df130626a44ec898e81cf03e4056c59f0012044411f8111007602b4043821900fa167c028803f001206cc0d7812b010a17a40ab85070a4a147c27384fd04060a3c20b90430692297c31d80e710f621d4443888105ae19d4403887d0f662b4a073c051024a17fc46f80e712b504ae2cf812b212a055a095c111015a021c10c8051007e117c515817d03124114333848b00a217641008679025a059c09582750c2904ae028803f001200340ac84ad029a1532088c0ad0b3e1764088852302ae049e247848b037a17ca088ca95015b0e5433f803f15c5025e01f9044810f00fc04b891b010e0444056886f024e04d409583950cfe2b8a09ac59f048d04ae01f81b1036606bc7fa8397073e098418e88451232010c46a8d08824f06c40d981af060a198440d85f4822b052c1b381ba8223025c48d807d00a2049400481b1036600ec08884fd00c621bc45e851901ce245c095836705ce0b32073c35d01ce05e432041118076025c03e859f00a20494292813702ae2464095848f0916124448b8929123a211436c82510c32069438686f91f8e05cc0af89150196224a043c5e3010d025e04385e3012e021c0d88115015a044402385df1a2104460d881af04aa049c33f8204815b32640a74087815a045404380ad0222051c2ec91d9012e06c409a814f1a1a099402341478a6a167c222803f036206cc2b181471dda3c1c8c08f00828f139417e4111813e01440a39042815b021c2cf80091236044409a8917029e21bc0bb82fd08be0e4405641778362394468680e7008622f404a8844829f167c01f852505ea3f5c1ca8b148223021c01f81b103660444292813705fa24640fa8eec8223021c2cf8009036213f40be80eb15023634056c51f007e00240d885d923b2139408885630ada249c2b88ef8810f02b401d808700fa167c0288125007e002408a8919123604dc43784fd0a32) (ReplayFast.packedGroup 6 0x144006813e8153018c292815700ae165c2d18051001a056c04080c2812b0fcc02880630a4a055c2d1800d0b2e056c0a58155019601342d0803f111e02042ea84d500ae021c0d784f30a020a3c0668fd7146a196c03f840f0bce27cc16c405780c60134028803f001a015c29281570b46165c157888f02b5015e031804d00a202a42978157012a015c04440a980c6014400680a9015614c40ab818b02b6166c02680b90cd902ae0548063009a01440d881b30cd219941748373059a11b40c184730b36055c08e80c0815302ac0a58063009a014400680a9014a062c152816d02ad02ae040804d06d2044c12b4063801206cc0d780ab0cfe035c03180e901f1018e03180ab0bda035c0408009035e06c4055867f00c6053c1024081807e06cc09540638156287c06b80e9015619fc094800901b6018c06b8081009a041c08087c7008e01fc33c8cdc820f17cc06dc0d7010202ac33f804d007e06c40d9852d02ae036c2f380e90cf204a411a810706820c741cb836d018a27cc03f8e2a820f02ac33f80d715fe1d9a074c04d00a2062c0f982ae81b7002402e80ab0a5a055c06b804d00a206c406d818b055e02dc43540db81ae00fc0d980db063a0e5c38940db873e1c4a06bc051001a035c0ad80ab0cfe036c094815681b7138c05540d780a2035c0a18009015616741e7815681af02ac33f80db01ae02ac07481070cfe06ec09ac59b0cd9035e02880ab01d201340af80ab01ae166c271815681af02ac074804d07e206c411a80d681d3165c15140d7872e01341988081015601440d980d71c2e0d542ab8a2081af02ac33f805101ae155c06dc48902ad035e026839706a2021c0288125007e002400680d71c5a387c71183090d02111c46389790a361d144178fca81af01340558087007e00244f985e90bce018c061804719be335466b84490d0102b602681af1bfe071c6fd8df90892247a040c0ab0cfe013402881b1001a06cc0d7863b015a14a40ab80a113d6040c26980d70252036c0ad8535064a166c083866d060a0b341b780a906aa030c03f8647049208144f980810bce0a140238ccc81b706cc31d803f01d202ac33f80ad0a52055c09480510012035c06d8167009a27ac05084b7001a0bdc0a4831d111e0e5c1b68367015216ac1aa89f10186135403f84a7047a0e6c3e140e9815619fc056852902ae18ec09480510012035c06d8167020601344f580a1007e00340d981af01d204dc0ad888f063a02a41cb8134826f02ac056852902ae18ec33f810301ae03a4094804d13d602840d8800d036606bc192859b020e19b418282cd06de02a409ac35501860a1403f8dfc8253040c02689eb0252014206bc0d715fe0372081cab700a103a605580ad0a52055c33f800900a2036c0b38103009a27ac0748129830e06340c581bb0b6503a64998873010e2514055852902ae014401f800d02b622fc192859b127a041c4a380e90d0e39da081c04d00a200fc00681b30282052418e888f14060db405484270102389a056c63b015619fc00481b3035e297a055c087001206cc0d780ab015a040c32980e114be0b9433481178b2e273a081c0ad01560c941a58664815b02b42fa40c1809a0144060908d055d02b602880ad0156050c043804d001206cc0d7810304c2030c1578117064a194c07082eb14bd045e0d981070a8219a2081c0ab0012017c09b8a5705d603841928668815700fc0558051022e00340ad85a90e5102ae0288117001a056c09486650cce168c081815705ce02aa094c051015a021c0048395072e06340c482a902ae030c0708527058d045e02880ad02ce00fc0d9831d06da0d9c33340ad807e002406d80ad02ae037404b81350e490376028800d0f4d02b600480dd066a170c01f86651c261dda043c03f010e02b436785a90b36045a043c0870cce04a405680870206051c33285a307f5040e0dd81030cc9051e01f839d05ca196435d4129815a04a40438051007e00340a9834f0d76051c0ab866507f619640b182e509de06ea0b1c4810cc9051e0568117010e165c3324129807e06cc3f9411780a200fc00681b302aa056c1a7831c815b021c028800d028e02b40ab81110cca165c0ad836706550446028800d0b360db40ad40ad807e0e4c35d84cf0a0e044401f83930d760e5c04380090cb202b408b80c30251045e08880510726021c01f86bb028e18ec1cb8351009a0494006807d01460abc063836f06ee00ec324827b04a6045c38e907b0e7a201c339899d0a36237a056c5210159057e157836f06ee19b2056c0ad0cc9053e061805e828f0de41b880870ccd04461ca808700a204440c681570a5e048452b816c822300fc1c986bb010e0444090814702ad05364f98a6c828f051c028800d019a054c0aa813586ce04d20a3c03f07261aec1cb8051001a1964065815302aa0c8409ac5970cd104461cb8395036206bc1028111024f05d40ab4111872e0e54028800d0b863f5c0598659019a054c0aa859706ce042a059c051001a032c0a981550642165c08540a1809a014400685d90615021e33c8086812b0134028800d0316028a043c1b3035e0bbc028803f0012003435d834f0686054c0ac859d06fe055a026c087014200240268095036606bc220854d009a051c50f8094809b01342cf80950a46055c09a808701420024026859f012a)) (q (ReplayFast.packedGroup 6 0x162006c04300ae01542498009092e0184026800d014a0d84051403f808224a41228845009a247c02b85c508ea0144092803f13e6011c31688bd00fe24642c980b080ab025402685d90086015c2088055093d00ee0208845034a0914021803b00ae171423a804d071a3f1403f82d1068e245a02cc04d00ae125424b8041108a24a4021803b008a171401f819b0d9e01fc4f9838c8087015c0268051036200342ec804300b217cc24d849300b608d405181890eb6185202dc00d009a176402b804300b217cc249842b09360e0c05080a90082011447380a513c60d5404089f3008e197432f807f01d6332202cc0430142015c1328059093602aa02cc0411252011402b85c5009a0144092803f001a025c42280a503361b3c45e807f13e628944974043814202a40208057009a06c400685d90932127424a80590856247c052804306aa02042f08a6480b3015c24e804d00a206c40068235035a06240514047808a0134006816513e501060208057001a086402680a5010a018a020c219008a015c2e2804d007e06c411480870142098c04080a900b2016c023849b008201fc0f78a0d1e2e0c2404140478142011402b85c5009a011c055807f012e066a055c057093a09842f7867f2019011e02b85f3093a011a020c04500ae1714026800d0bb2126c249807f0856066c04b80408153015c0268fc88143011402b85cb1fae0bd41e5408780ae18cc0318057082217bc02690c50432171401f800900be021c4f98227069a1b3c32e867907260ce40988802810f013410c8057045201142e2803f0362105403f8a0d0106021c1848f16810701344b380831099021e11084148103011401f81b119b6344469c857f19d9011602b863300890106020883e808b0114031c5d900ae015605e8057092e176405d404580aa011402b8475009a014401f81b1001a17640d9855508e608d44f98063016a124c202841108560d54040841500fe01040c28851107e211442f883310b6043c120859106c60b7c3f58fc5104a0c9c362831d05f62132020c04d0082247c47389e31a56112c6994041809a06c4041887f11ea01041108d108103015c0228063016a10440d7880504b60e7410b4063809a06c40288473046a01544f9804500c6021c0d88235007e00240d981af0142017c2f78cdb1a22346c69c867f04420c2410280811231028602b81b1080a104469585e31a21025e02b8009072a0e5c530900c80ab015c2e2803f0d9e0de402a4087836206bc031803b008a015c0dc88350cfe08141cf803f001217640d981af0c260bbc35d864b01c1018e02280570bb2018c02384930c29018e022805713ca06c4026805108e608d4031818500aa0a1a031c1b1046a015c2e2804d007e06cc0d786cf13e6336c6888d051a3634e418482211232232c04b891480ab1334022c057008a10f402b8045092e018c026800d014606c411a807f0b9606a424a808702990116022809500ae104402a408780c6015c2e28051007e0034367862d0592056c043810a80ab013402b849f00aa17ca04ac63300ad011602b863300c6015c05085cb09260114028800d0152056c2e48094815306c40d78081146217ca050c063009a014400685d9035e10ac04a815b02aa0204073409580ae01142e2803f010f13ec2b1404580c6042c02280570932124c24d800d158a171401f81b1035e021c51885ed072e34a2043c04d07e200342ec842b036208d403f80ad010e05842f8865f13e5021e026807f00ae11d4028812500120034299883f11ea22d447c82430b160872022c0630216021c02683f100ae00240d8800d0bb206bc31c849d092a28c4051842b07a6430c03f80ad012a239c42283e11236011466a4095809a0fc40d881d506d602544a88161066611241fb897a812b0d3470f408780c6042c1748057009a0fc42e2803f036202e411a82c90d9e27cc536804d00fe0a942f9406381fe01440c280fd00ae171401f914e80af015c031812102ae021c04a8051001a0284054813502a902a602b80630242055c08f81288143015c031812102ae047c028816702520284028803f001a06cc088859b2081028604a866d010f015c04a806300a2003417480a9015604540dd866507260dc4298815302ae03340508c29010d02ae031811900ad02a603182e900ae01440d8800d03660dcc166811d01fa055c2cd815b02aa02042ea4057812a018c02b82f50cca19a41b9810c80af013404a83f100ae014401f8009001a0adc05480ab0166055c050812901ba042c0ad81670592030429a859b025a1994438807f06aa021c80783d70bda179c21889f304ce38b471182110db9021e04385d908861b4430b40b380c614c429781688157018c0d881af010228c409380810152025415b8063001204a408580b30baa038a054c095056e01341f8805700c6021c028803f036200342ec81b3096e14ac0688157019a0284094810301ba055408582f7010214d42cd8367218603141aa8665063a01fc19f80ad01522ddc30b40a98362018c0d78a3100ae02a44658679026102a6026809507e2015c4018f9f1c3902560318051001a14940ab85a30b2e056c0a580950a023f5a04ac009012a02ac80780a900a2018c29281570b4600342cb815b0296055401f80810baa028414784f90f1e110c0dc40ab80c614940ab85970b46) (ReplayFast.packedGroup 6 0x17842f1805f1e7500d605180550072178c07480b7022e00ac02e803522a90176074805d0bc9045e03786f1038628443e182110862407c2f083151eb102de2f1811680bb006c08c82bb0516080405b805c810700ac88740398bc600e400a80830bc2047a041c08d0073017c01c83c2809f1e643e0841b0676129c25485830ade142c23f804e8073178c05180390246043202bc22100d600c402b820b038a1d54090808282470884035803100ae082c0e287550242020c0748da6824306dc13581e0800f02ac862840b000e375c5ed40398072005404685e10bc6047e661801f1b6d029e00c80978bc2178c79d405ba1ee3f0418a40398072178c2fc80af1e5100e62f1811d007203a452d40398bc6028c01c80552092209c2eb831901d217e40e882350476025c05382bd010e016c08f8f550442113c490411f80da00c41108921089e3d647368f3b214a12f45e787c3083212a208ec5e30146045e2f080e91e9d04562248a52822717840878d2a8073136c01c41118a52199201cc5e30071043e3358111185104160ae8f7521e500e601c80190bc217e402f80af1e7501a62f08f428073178c08280390226351c051801f080201a401586a119ad01a603486eb1f3a043c6a441138072028c034911f00621bac7ce85e1021e36fa088c4b70805043e60a87f88073028c01c8dab00d236a46d38d450062443a01cc0e9007104362f08dbe807300e40518db500d21bac7ce8db3203e36e4085c6bd096e1e22034c07100d23522082c5e11b8903962f1915681c33b440018e44819b12dc25185f6818b1784661408d80321a9a031c5e11e75016600a802d0b75015602a80cd1ae20234070810b00b2041403180c500e6023c086854301ca00dc2ef85bb002a33d2072c309011e01cc678801500521de48038eaf053e19e48e540c59c7a38cc072808f19c1018e087808f1ae201cc086830900c6039406240639d5633c403180290ef23aba087cd7100e638f471b8e330612023c0318ce11c7600b43bc410580b2033413e8104821b3ac42ef8ebc8217017c02a40e180b20382046c055019a35c41268043043203fc02f810d057e043c085808d0222023c126821919ee460c2248cf4822303946bb408d9d62182c04683ff0eca1d8c3e085d1206a3abc25b8f7282173aac08580e51d75043e15f80ff0209043607f824d04323a247418e7f021a460c2248e84821b09f473e410b811e33ca082c2ed1d3103fe12682cb165e18c42d3909681cf0c2400a80fe81cb0c2400a802d01f902d60148b8c80b329e402acd6d05b603340738055016a35bc13e8d6b2266042c6ba4055819a039c05a80e900aa38cc6b8827d1d3201cc2fc80190942041475784bd050a039414f805917a503960f38aef03d6299c6784055819a039c05a827d01d20394165824d021a01542578de9019a08ac74c80e7094235c4516823b0abe3ab411b83171946113c02683771d5e0a744b482850b69043600c8d7100e60b2c374821116f207ac13e8e990bf212840fd8a8f020a1ae47578617097a0a142188122816b039c25080cd1ae239fc2de80e90ad62fb413e8e89039202d46f182951d0902d674481c9064639f46168c2b00fa473c89581970d9e3a145758b65075e433c35f84bd097212ec39e8e870f1a10cc05a4109845a3dc2081c285002a11f2073c0e71d46033474181031ae2041c0848e9d1d7603741428eb9021719e43d8816f20fd0426039801905820afc5778e3719e600a416081e703d207ac10c8f7d17960712083cc0b1d55041633c8ca30d6e1954560907282073adc07485df1d5503a61da804c81cf039c07440ff805203f2075c0731701039e26d80cd1ae2010c07380ff01d600646a980370bbe3a7c75e8101861203f207fc0ed1add03f6039900701f3422c0e240eb84fa0332074cea501da177c750404389f6010a073c0ed01c33e1473f40b3850a02cc54840dd80320c2406e829f04da1dac3b787491eea07045b483fe81bb079c0f481eb04321f947d183fe81b707f409740cd819a35a206bc4c91f7e12c4279856881a300ac3bf40cd8bc235ca065c3b3010e2dcc2688603238503162ef8cf480c7131c031840d1f6a045c25940bd8cf202f2061d0c50c7a285a060c285097a3e7a05ecb2f0a06421a05dc29722c102e603987bf206902d60e48f890f523e746218f72816701b442140b1897a15da004c009062502be0048746815b002450340538012014a055c009015d02a60048c888147002439540a180121cca04ec00920dd025e0048b52812b002481b409180123f82008c0090021021e00485dc810b07640ef86de810700647be81d7174d020613f90d680ff00cc31f4063879a2a1c7da405f8012210202dc5f90d7a0a34327863515c23fc42f8405987921dac357838080af00c48d24055820a41640844051821207ac522404d80123f9a023c4b71679011600e81ff218a40ac26c809116e9010e00483b9059612d433685dd0b361a6c2b4404187ee0cea01fc02100f500ee00483ac801b01cc0098b8c80130034021800900ae0154249849700c2125402080450b8a013401d839704aa066c4948845007e01fc170403b80ae015402380430926002424b805f00c20bc424a8041036217640d981af025a085c41a83510c2608d41778929007e245404e803a808f01540d883930462))) (q (q (ReplayFast.packedGroup 6 0x435c04f81351db5027e7ca8dca80d3018403a80090226023404f80a100d202b207dd1cf00ea042486b812d06860d3c0ac406980d23d3a056cedf19fe391405b8ed88143027c030813500ea473c0048113021207ec096816702b20cf41a190d7011a01946b18cc301a63d8c0738f6c813f01d408991cf028a062c03086cf059e36dc03a91cf028a044c09a829f02d601d4004808d02120a440b3815905ee0c841a1827321ae1db438b80a10dbe07ac0f2809f0bf610ba050c13513ba0a1401680fb1cf101a67ad8e6d01ce34aa032c12f1ccd0186030807500d202840fb91cf02aa02b40fd8aef02da04b4885816700ca002c1908acd0ac5018603a806903ee006c8e78155015a0604004814503161b3c167829f0522059c0ac82f7067a038c25b82730ee61dbc7ba8799003607f47d98219012601841f9833b0c6e36a2034c15500d202242b1406982aa02b40c0811b00ea002404681fb07d6059c0ac82f7067a0d0c86b85df02ca36e414284bd1f2a2a94034876b0f3619bc3a486e121c61f9208dc075239e04240f281eb03d20a7c3dd8009025a059c0ac82f7067a0d0c13990d70ed61d242ef816502361f92044c5990111059679c8f3f1cc6039c68e4155815a060403a8009076e02840468155239e155c3678075001214d404285df1b720a1455287c3095212f46d3408582fe02148264155a39e01d40568181028a062c36782cf053e473c03a8009076e0284046810903f604b40b3815905ee0cf41a190d704e61dac3a485df0bf610bc04f81e503d6070408dc2851b7102b6056818300ea04247d48a8b025a059c0aa83c70a02158a056c3b7015a14d40c183b700ea02840b281091f522a2c096816702a60bdc08d8a4f09de045a08dc29f1f3613542e7811b022d060609a8d7e82ff473c08481fb065a04b203ec6e71eea01f20becf2d1ce64644698417b863e1eac5da4179870a2ed2089c18300ea044c23641778bbe37320bac5df1b4105ce25b87e882db07f4209867d0be905a601b84dd1711044e0aa83410225059603b85c508ca423a0b1c0731b010586013919c82bf00a4093415d9bee000c07f8dd282b703fc671411d804e04720a7c0351dc105360158b8c816b150c05a414b826a2d8a0a4c0230139051e1dc8010828701b469f40ad812a060c23680ad06820c741b38b12802301dc008413f89f6093409f82b3078d033e27d80cf17c1014601686e5074e1c0426a82cb00a22de20a0c3b70bf62fda09fc4fb096904d62ef8d8482631d9403ec309041e01f437541178bf601dc28b8589085500e6669802f0071044e560831c81b7059c0a9403581da360c01a81308187178409f4035806a03b41da914d0b7a37240738d60811701cc1f3844f044e022c53e4035882e09a401a80ed1981015e02b80db00c7007402b8063018601cc50b90c509aa11146bd8005202a3692061c0ed1b3d018e02b8f0f1b11015e00e801f803e00d402b8ee3006a018c6b880570186006408983b5003602546a44113800a3e846e140c380ae00d40318d71000a3d141da801b022e02547d08e1880af00d47878d8e806b007c00e814300c6030c089814100e604d402b83b5142e431426a8445202a00d46a840578442015c6c38a3f2305015e00c80568287030c00287d68283007403981130186050407685b11b920c2489b84531ac1050607680051dcd044e00e80c30282050c6d88073076a006c04a8113000e356a089c3090afe044c89b41438186001400e841c81873c3c039814301d2030a0a1c0ed1b21030e0618d968283018c09a413f81da371209ac01d00a9018e00f813500c6036e787911880d32e44138406380c601a400e8135024a03b4229857280c7036c0348019024a13dc1838063026f077c0ee8b3a80d304d403480db826e036c09a8d8f024a03fa06dc0db000604d472991d505f239d459a90c6826f04d47878ef881b7102c09a80ed1ebe45d41f78aef0cc2036a09ad0e11e1e04c60768dc50bc23642097cf431a4602dc7a5412b895e3f5a094c017197d049e1848b87038a1dcc43641238bf602ba090c45b1f91047e2ae83a8823b0c1c8ce41198612467208bd0011b51042e0858d9881cb03946c541139a7e00646a2410f9a7e0054657410b802e32e2079cd09002e3baa072c017155a32da05fd1af1f1102de0148100808b0c2414a401d876a00740228010800300041ef408d953615ea042c4ad05a500160da800480fb08647c8844c809728b41d84049805e448201cccad19cd00d600d8094800b136c01c803500ea00240468085018a1a9c051810d000a03a4072400583de00ac01a803900fa01cc07980050de2178c2f082130dfe36dc1da8b3d012a404c25c84bb001a10cc1de853f009601240d18beb20e102162f18035007201d4055911e810701d42ac818b02a900d62f180e9006a136c8ab40358146015401a8083010a178c0098abd002a043c65e40858bc6028c02a8083006a00642bd90e11b4d020e01a80190146178c05b403580be00d2031c3070dda02fc3b99128806b178c08e8035014601541838545010a042c03190e10e4e0e6c041410b818217840748f58814f12dc57940858216021435b8080810701c479e80831a4900d67e780350bc600640518055016e029c53c90e10af5029e00a8113014d02de6d9805d94f236a201ac03501d2) (ReplayFast.packedGroup 6 0x20443468f9100d60744138827302320a04141829f005e07a40f390930dd246a41a88ac106ea084c155877b0f0e067c0d28a008103009c56c8c6f0e9e1dcc59e8a89096e09fc8b08dce80ef29e46d8405f80f202aa01ccd1f1a4e01b42a18039011a2e3202cd0b5019a431a01cc5bd0071003e00780e91b35013602b8cb8801f003c0748d7e801f03a46a380e90106028c074805f00ee024c6d98da70bf21af435b8059009a12dc02a800f011632f4577829f01020f22045c06b004e2b6463786e70eca1eb47e6808b1b6d024e03b8db91b4e0a1425e85f9012632f45778aa5053e1fec2b083c8812701ac081408389b636d203bc0191b4d01d60768d4a80d335148998d4e80c31dcc3b28b090c6d0036006817480b717ec6ce400d801a136c0054037803231ca006c177001a04d402d803700c2023c18485df1b5a36fc00c80fc80b705dc005800d0086018418480eb1abd010e067814700850036034800b082e010c0bb800d011a040401b805a801b002c20b800c80e3132c0bf4069a022018600591cf00ee0182021c043019e0272030c5fb0756153c08b86cf0b96139c088862e80bb177c6b1405b805a177c676400d8292035a005c00b01d20032027c015197d006e00a8cc08017002c00682b9021209e4156809b0259002e0058db51e92002e034800d00ba002c02a801b009e017c0388545060e2e0c5da805909aa1cb43d587c1027a294c254816b078e016c00180f11e7618a409c405b8af2398a02cc5450d7a12dc59c84a908621ef48b48314809f003402e800b00aa17e400d8ed909ee0c1c5da8799239e04240fd8783170204b404f8f3900c21ae47a88771097a46c2005c01b00ba00340278d7f00b2016c00c8073239e17e408481fb009a06ac09686b90d5614d4005874b154a08443d680be801709fc0b3800a80b7017c6d34059a39e04240fd81ab00b604b2027c1250d063b6463e8c7b00be3ce400c80591ea20a1425e8aa5009e1f0c3fd877304dd016602f8f39003217e435e86b70105006e02e8093003605e402a401b801a024c09a805f239e04240fd801b035604b403a85f90d721aac29a807300b6177c02c8c6301ea02c473340599a6e016473c407580ea060c06d405b8bf21ae435585350d7a435c25b834509523f4402d409f99460c6c35c8ca3067a435a049c05d2021020e25b810903f6435c0d5827f0ca22a9429a8b6080cb0054056401b83ee01d48e781fb1f6607f40d5812d0036059c0b6808302a6024c57a815680c3006400a8d1e80bb05c40064047896e0102006c00d008e0174030806504fa0154037805701fe05f401a8d9e81333d8401a8f3480cb011c030805d04fa0212030c09900bb011c02e800d00aa09f46e48db51b7a367c0bd8dc480bb011c0068c8b0036004c13e81071b6a01bc6cf80b51981011e13e805d008e003403080a10ad6006402a806f064601942a3912b239e03fc367809f0e4e46b4397871b06b204f409d8b6506ca18047de8691097212ec40987ab0f822cfc58590c708661894565409f9b3a000c6af406580aa369400180ff1acd011e03080a1001a017413e80550776015c046804701fe027c03240a180c2026600680a080c309f4006803b00ba029405b80990c1636ec6cd8db3018236e46db8061075d02de01d800d00aa177c6df81791b41029600680a500b902d65da80ad805a1bb2052c3bb026a3b1c3058e7f1dbe03842a3824d04322acc3b287630f82174485a8edd00c312dc0bf405d84fa003403080a100ba29e46cc405d80aa2ae402e40a1815201dc231917300360fb42148109018e16dc05285a3045e16f40cb4061801a0184050805500d20c342a384f7176a1cb43d587c1027a431c85a816b09aa12dc1e380ad02f20d5c21890511b4d02b66af84dd1b650286006806100aa466c5da87ab1b9a370c08a8dba80c3322c009802300c216146b6806f01422ed46cc40a18a8e1cb43e086ed027a431c0b580ef09aa0f1c6ad40619e7e177c7a540479d9e2ae4772400d84fa003402380611b3e022601a8dbc810b053c7654061a2b6011e2b2800d80ea01840558091010a02240238da51ab236742a1800d005232e2032ce4119f63b240b180b4808f0184044808500ea0024055808d00ca02840239133239e44ac03a80090156023404880ad01ba042483681fb04fe04ac096816701be12dc59e86f30eea1422056cdc10ac607ec0bf80d901f5011e8998cc71b86373c6b38073005205fc3788046814301d40558009011a01946c3809f82c6027c0808cb50052355204fce4702be3402032c0750012019404f8db1239e01d400483091b5201cc1d7810920da07ec25b812b025a059c06f827f04e21dcc65d8c1d1ab5027e7698ed71c8602dc67e4089a2b60182042c5bd00c101a60ba8d9a80c301846d080610bbe366a030c0890a6a01a404291cf00ea07dc0308db703f62bbc096829f02ce02b2044c075239e05140c58069010a07dc00d80610d9e0b3c14f829102ce056417b833d04e6038c3b984b70f8236dc8548d62810b060c1658aba80d30184034853500ea002404680890142473c3678db7026a473c29a8075021207ec042812d02ce02b46b184dd09561f0c3ba8aa504d6027a056cd6309ba05a47cd816b17e1028603a818315ba0b2c1e38a8f09aa059c25581530f860bdc19e83430eea)) (q (ReplayFast.packedGroup 6 0xd46e3804d1b8201cc6e78db90a86015c8cc8cc4806b004c2f1804d006a45e46da8dc900ae013c01bc073061204dc1848073200e076c0e24035809a043425e80370612150c81a85d10f861d8c3ba803507fd004e02680210072178c0098f1b1e463c7478f80570096150c68b810b0299004e2f18013004200e46d38da91b5601446b680471b59004e01c8daf009a00e46d48dab1b62004c6a2405b81da1d4a02ac05f00ad01461da8094809f005c660404d8e9a1d4a024c0390d4d002639380490a8a1cbc3ba80088097019c0484049a2b21d82023c2230a8a0c1c86f81050495010601181cf168e3e4a018c0310056335a01cca790ea500de2f08dcc80270c242a185d10ec6004a01ac1db201100ce0df8d8a801b01ac0344001801a0002016c41700c5007e0da80008017002c0004009896e002200dc0a722c1004e11083fe801f03b46dd400184fa003c000813480130c1c09d813304e100060078001002600da000c009000200d400d81fd15de3ecc1b7823704b217c42f984110059006e01a801b001e00cc01d91b300aa1bc43d684db0bbe3cdc00f8f2e806b006c00783d900763844009803307ca301c03586f10bbe3cbc15883d4805b14b433082b50969006e016803b001e0004019901100da112c2ef801b006646943b9874f15de136c54f829f200e3db2016c02d00760004007806b10861dcc3a7803315222a7c13f80390896177c01a8f6900fa435c35b8f6a8073177c7b181fd15de3ecc0fd804b227500d601986f105621b8a016c03b00260004007806b005a09fc0358033006a177c7a190d702021adc7a5403590861d3c3b98a9f16b100b60198b67174d004e04780018002005400785df1985000600781750002002617f800e800300040078009002600cc036844b00370c447c6401380020024009800f006601ac303811f18de210c3cd877314a200b2004c00f0002002401a801b0066177c0808f6a806b003c00080350011006e01a803318de112c19485430a7e0f5421887c300d618ec1588b7318f231d4693801b1cd201441ee84c3094d00d6019806b08960f5421883290a6a43dc18a82f710cd006e26e80f72152130c03f4009801e00040098009003600cc0358c6f108600d43b9879b0fe23d046988f6100820c2425b918e806b05c46de401b80d6210c3b9803318de1e6c00d87f1005b00e40248f4506760c0c234401b8bbe01ac4218773006631bc3cd87c30d6e1af42fc84b7095214d487b815105ee09c413f86550a52006c0238f42803701e41d04009819600060078001001218145418073009a32ba004c00f000200242ef80b31b7d002600785df1b950006009800f0012000401a8a83050a3514657802d00360e2c3cd403580d600d44218c52806b00cc6378cc50f3636bc00dc55d008212dc25940018012004c007801b000207446a78b71153a12f401a8cdf06123e543ba8a7680031bd421885fd00f2353c1428d450002336401683f707161e6c1e24001850a12f411280010715006e004800f02e2006c03588430ee6177c7ca83091e9602c47b5403587ee0a1403084bd01a622643cd879709ae1dd43ee8f9506a62f4a00dc00f0012004c03c806b1b5e33142fd8dc7074a10c41fb80650856359422280508013004c03c80088027004c0ba800e8027016c00d8013021d006e02d80151965004e02d800f0026005400c801b0bbe348a00dc607003605e40274013802600d40464013860e005400c806f198a3e543b78f7514fa348c009843f149501be0b8808d002a004c6628285087e006c663817307ad016e007805b15f6016c007806f016a32ba023cd33008e1af202dc00f0076016c02a4065874a1e4c07a4061897a010202dc0d5176901360328c52809334d41fb8f44803f112c585400f803e35fc00f800f1af50116556807c801f3c3c00780ed003e0134024808500b601146c2405b80b637ea022cd810a86011202dc1430a19012603c80091b0a014c009805b1bee10d402485bd1ba501266668049024d016e029801300b6009c08c405b80a6004c03c8227233e16bc671829f03d2424c1b48375058a03240a9404d803e03b40268dfd1bc629e40ae404d803e361400f800f009a009c53c808d023101360768d03199a34146778547044e176c0ad400f803e003c6c34039861203e4804401f803e366c00f8d4700720134577829f1f6608642d7404d8072007c0408cbc8073007c0078dba806b10fc5b9401f803e350c01a801f01da003c6cf804d004e3694035805709d646346ce4035803e105c1da805b010d007e01a8075006a00e4030801f1a9232bc07385bd1a7901a60398d4880c3003c01a812114f201a40b7917e807300d40078d50806b03b4007803b003e00e403b8061006a34c4040c027002a01ac0404061801e00ec01c807700d6018400a802701032b640984061801e00ec01c80770612007c0418019010201842de91a71961020e2898a791a3d020600f8d3280ef007c03580ed0132020453c8f4a807300ec00f80ed001e01dc044830914fa1d8c408868d1f221d7c3a487650f82089c03581d104e22cec56c828105060a7c0f481e7212607ac1a88a79007200647c38083233e084c15591010ef613543c3861d175501de007803b003e01ac076809900ee020600c91330102331a03bc00f00ed020e1848a7d0ec6) (q (ReplayFast.packedGroup 5 0x14465b8d89009a004c6a04009802200946bc801f00e600846c480091ad1004e0138012804b004400a8293003e008c0128d8f00e6002c01983d1102601346cb8f8b235a12dc6ca829700961bf2012cd8f0a86003a011c1230021007e0008d90802b002c0248d8a80231d4c53f400f809a365a005c0010046002c01c8a7914fd0006000827d002a0102000c001001e136c0768011006217ec6c68dbb007a36ca008c00f0002181c07680971ded003e0008011001e015a008c043008d00060ba803704d20002007c26900b6003c000c03f0001003e1dc800f003e0044076800f00b6351c1c480ed00d60164017801f00b6009430382c31b4e01146dd402581da32f4007805b006a2ab40128da6806b03b46b7830702c236da00fc035003e03b43038da6806b03b401a401f80b6016407683b9003e2ab465e802900fa45346dd401f801e0e2402d400f801e03b46bf400f80b6007c007828501da01c46dc400f80b6181c07684db0076017400782710ed61dbc3a48f751b660ffc10c81e503d61f946d3405d89b603b41848dba80b7010402d80ed223d016e2f18041806e03b46c640378bc600da009c0131b2d009601284c900820a64524405980ba016201ec00d01da00f4015405981da357202bc0ed1b35002e03d800a809f105c1348057196d013602c804d009d0166002800d03a217e4057814a809f00dc074804e80a700fc005404f9b1a013601f800b07724532025c65b05ee45ba01bc5df1b2500ae01b802a808f174c09f403d803235fa015cfcf002b013401e802b0bc2353400a81411b7d00ae023803d0ea6178400281410096330a00ac22100e600540f7802b01a246940e2827f0eaa0bdc13b81e0809b00f43a9804d08c645cc26a83ed07e603b402785e11b8a42c425b84bd0176372a027c5e1186636b2026c03d009a1d4c00a802b000a030c2f08dbf009e3732026c753009a118c86280c4809b00f43a9804d008d013e039918c809b178400280c5009736fc8c58dcc808f030c3a9403d8bc200346c2403580e636ca018c3b9010d00460108010801b016c006401b8042014a006c03b0019004e37586e706122902006c021002600f4009800d00361784799829b009a00e40e68f47009e00dc7b5401b801a004c5bd8211053617840188da10a8601cc184820d00361d92018c5e1009a3732006d1790026178c2f08b7b04220a6c0268039039a36a40948f65222600841848031001a01446d94031861200846b88b2322b21cb401a400d801a00c4842403589ee01646b84013852600d46d185e3006a004c6cf804d007212f48898da51b36015c0858cb9005602e201ac0130bc6) (ReplayFast.packedGroup 3 0x2014c00185e1001a361400a80030046001400c85e11b7e00ac6e64003804a3624000800b002a002400c80111b2235a40018d57001e35040038016801f00046c8801922b6363c3fb8d95009a02f2005c001002a002400c80250022364402a8cb7001635048ad8d8f0b7e01346cb8543235a2e346ca8029017a355a005c0251b12004402a8cb7002a002400c80271b26046400740099af2008401280110012363c0548d410026002c00d8d8880170044005801d01c9006e00e8017996e35a408e8d928027006c6bc40098016004400a8025001200b400b804f01e500260088025005a01cc6bc80210012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31684 : (runProg 6 (evenMask 217) (s31684,get4 s31684 0) p31684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h110 h116 h118 h119 h121 h123
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s31684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1034 116),Z4773,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1847 116),Z6115,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u118 Z2764 118),Z7096,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z309,Z4094,Z309,Z309⟩,⟨Z1309,Z5109,Z1309,Z1309⟩,⟨(R u48 Z2044 48),Z6574,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z3092 116),Z7403,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z548,Z4306,Z548,Z548⟩,⟨(R u21 Z1477 21),Z5303,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u123 Z2234 123),Z6798,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3352,Z7597,Z3352,Z3352⟩⟩,⟨⟨Z749,Z4570,Z749,Z749⟩,⟨(R u32 Z1630 32),Z5849,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2401,(R (R Z6951 u6 6) u70 70),Z2401,Z2401⟩,Z3591⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3878,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1160 21),Z4908,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1899,Z6243,Z1899,Z1899⟩,⟨Z2796,Z7145,Z2796,Z2796⟩⟩,⟨⟨(R Z347 u67 67),Z4158,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1362,Z5147,Z1362,Z1362⟩,⟨Z2083,(R Z6689 u119 119),Z2083,Z2083⟩,⟨Z3151,Z7444,Z3151,Z3151⟩⟩,⟨⟨(R u74 Z606 74),Z4392,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R Z1516 u85 85),Z5540,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2273 112),Z6841,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3434,(R Z7693 u119 119),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4646,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z5966,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z6988 u6 6) u70 70) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3656⟩⟩,⟨⟨⟨Z158,Z3988,Z158,Z158⟩,⟨(R u32 Z1206 32),Z4971,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1962 118),Z6346,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2962,Z7309,Z2962,Z2962⟩⟩,⟨⟨(R Z401 u70 70),Z4204,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u123 Z1401 123),Z5203,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R Z2159 u10 10),(R (R Z6724 u6 6) u70 70),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3233 u59 59),Z7493,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z647,Z4454,Z647,Z647⟩,⟨(R u96 Z1548 96),Z5624,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,(R (R Z6888 u6 6) u70 70),Z2311,Z2311⟩,⟨Z3463,Z7741,Z3463,Z3463⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4710,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1727,(R (R Z6037 u6 6) u70 70),Z1727,Z1727⟩,⟨(R u48 Z2471 48),(R (R Z7013 u6 6) u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3704⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4050,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1244 96),Z5068,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2014,(R Z6434 u119 119),Z2014,Z2014⟩,⟨(R u123 Z3035 123),Z7350,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4246,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1431 32),Z5250,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2212 u59 59),Z6764,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7539,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z694 u10 10),Z4512,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1580 32),Z5744,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,(R (R Z6925 u6 6) u70 70),Z2341,Z2341⟩,⟨Z3521,Z7802,Z3521,Z3521⟩⟩,⟨⟨(R Z957 u17 17),Z4745,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u51 Z1782 51),(R (R Z6068 u6 6) u70 70),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7067,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1050 21),Z4779,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1853,Z6129,Z1853,Z1853⟩,⟨(R u118 Z2774 118),Z7100,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z321,Z4114,Z321,Z321⟩,⟨(R Z1333 u10 10),Z5122,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2050 48),Z6597,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3115,Z7410,Z3115,Z3115⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4322,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u21 Z1484 21),Z5309,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2243 48),Z6807,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3386,Z7605,Z3386,Z3386⟩⟩,⟨⟨Z764,Z4590,Z764,Z764⟩,⟨(R u32 Z1636 32),Z5864,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),(R (R Z6960 u6 6) u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z4913,Z1167,Z1167⟩,⟨Z1919,Z6284,Z1919,Z1919⟩,⟨(R u51 Z2806 51),Z7157,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R Z352 u67 67),Z4170,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1383 u59 59),Z5167,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6705,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3155,Z7453,Z3155,Z3155⟩⟩,⟨⟨Z622,Z4406,Z622,Z622⟩,⟨(R u32 Z1520 32),Z5563,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),Z6848,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3445,(R Z7701 u119 119),Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4662,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z5994,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R (R Z6993 u6 6) u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3666⟩⟩,⟨⟨⟨Z164,Z4000,Z164,Z164⟩,⟨(R u32 Z1215 32),Z5042,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1989,Z6361,Z1989,Z1989⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7316 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z496 74),Z4214,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u123 Z1405 123),Z5213,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u74 Z2171 74),Z6732,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u123 Z3249 123),Z7514,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨Z654,Z4470,Z654,Z654⟩,⟨(R u96 Z1558 96),Z5658,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2315,(R (R Z6893 u6 6) u70 70),Z2315,Z2315⟩,⟨Z3488,(R Z7763 u119 119),Z3488,Z3488⟩⟩,⟨⟨Z930,Z4722,Z930,Z930⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6042 u6 6) u70 70),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z7021 u6 6) u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4058,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1254,Z5072,Z1254,Z1254⟩,⟨(R Z2024 u119 119),Z6504,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z7361,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z519,Z4260,Z519,Z519⟩,⟨(R u96 Z1445 96),Z5261,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2219,Z6770,Z2219,Z2219⟩,⟨Z3322,Z7551,Z3322,Z3322⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4524,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u96 Z1600 96),Z5749,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2345 u110 110),(R (R Z6933 u6 6) u70 70),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3540,(R Z7827 u119 119),Z3540,Z3540⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4758,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1796,(R (R (R Z6086 u6 6) u70 70) u119 119),Z1796,Z1796⟩,⟨(R u116 Z2672 116),Z7073,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3870,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1095,Z4854,Z1095,Z1095⟩,⟨(R u116 Z1863 116),Z6138,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7119,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z330,Z4126,Z330,Z330⟩,⟨Z1340,Z5139,Z1340,Z1340⟩,⟨(R u112 Z2065 112),(R Z6613 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7416,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z587 u10 10),Z4354,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1499,Z5416,Z1499,Z1499⟩,⟨(R u48 Z2253 48),(R Z6814 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3395,(R Z7614 u119 119),Z3395,Z3395⟩⟩,⟨⟨Z768,Z4614,Z768,Z768⟩,⟨(R u32 Z1642 32),Z5871,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),(R (R Z6964 u6 6) u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u85 85),Z4920,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1924,Z6306,Z1924,Z1924⟩,⟨(R (R Z2866 u52 52) u54 54),Z7297,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R Z377 u6 6),Z4182,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u123 Z1390 123),Z5184,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z6715 u6 6) u70 70),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3181,Z7460,Z3181,Z3181⟩⟩,⟨⟨Z634,Z4422,Z634,Z634⟩,⟨(R u32 Z1530 32),Z5579,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z6856,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3451,Z7711,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4678,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1658 96),Z6004,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),(R (R Z7000 u6 6) u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3675⟩⟩,⟨⟨⟨Z180,Z4018,Z180,Z180⟩,⟨(R u32 Z1221 32),Z5057,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1996,(R Z6385 u119 119),Z1996,Z1996⟩,⟨Z2991,Z7323,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z501 74),Z4222,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1414 32),Z5218,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2182 74),Z6737,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3264,Z7522,Z3264,Z3264⟩⟩,⟨⟨Z664,Z4484,Z664,Z664⟩,⟨Z1572,Z5693,Z1572,Z1572⟩,⟨Z2333,(R (R Z6900 u6 6) u70 70),Z2333,Z2333⟩,⟨Z3496,Z7773,Z3496,Z3496⟩⟩,⟨⟨Z936,Z4733,Z936,Z936⟩,⟨Z1760,(R (R Z6050 u6 6) u70 70),Z1760,Z1760⟩,⟨(R u112 Z2484 112),Z7053,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4068,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5092,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2028 u119 119),Z6524,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3074 u52 52) u59 59),Z7369,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z531,Z4274,Z531,Z531⟩,⟨(R u96 Z1456 96),Z5266,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,Z6784,Z2226,Z2226⟩,⟨Z3327,Z7581,Z3327,Z3327⟩⟩,⟨⟨Z737,Z4536,Z737,Z737⟩,⟨(R u96 Z1604 96),Z5815,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),(R (R Z6938 u6 6) u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3559⟩,⟨⟨(R Z1014 u52 52),Z4762,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6092 u6 6) u70 70),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7081,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,Z4904,Z1148,Z1148⟩,⟨Z1873,(R Z6154 u119 119),Z1873,Z1873⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7129,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z340,Z4148,Z340,Z340⟩,⟨(R u74 Z1347 74),Z5143,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2073 112),Z6626,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3141,Z7435,Z3141,Z3141⟩⟩,⟨⟨(R u74 Z593 74),Z4378,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1511,Z5520,Z1511,Z1511⟩,⟨(R u48 Z2260 48),Z6830,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3425,Z7631,Z3425,Z3425⟩⟩,⟨⟨Z774,Z4630,Z774,Z774⟩,⟨(R u96 Z1646 96),Z5951,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R (R Z6982 u6 6) u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3980,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1199 u119 119),Z4927,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z1948 u6 6) u54 54),Z6315,(R (R Z1948 u6 6) u54 54),(R (R Z1948 u6 6) u54 54)⟩,⟨(R u116 Z2885 116),(R Z7303 u119 119),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z386,Z4194,Z386,Z386⟩,⟨Z1397,Z5192,Z1397,Z1397⟩,⟨Z2138,(R (R Z6720 u6 6) u70 70),Z2138,Z2138⟩,⟨(R u118 Z3193 118),Z7471,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z641 u9 9),Z4438,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1534 32),Z5585,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,(R Z6880 u119 119),Z2302,Z2302⟩,⟨Z3456,Z7733,Z3456,Z3456⟩⟩,⟨⟨Z895,Z4694,Z895,Z895⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6026,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2464 48),(R (R Z7006 u6 6) u70 70),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3697⟩⟩,⟨⟨⟨Z186,Z4032,Z186,Z186⟩,⟨(R u96 Z1236 96),Z5063,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2002,Z6414,Z2002,Z2002⟩,⟨(R (R Z2996 u114 114) u121 121),Z7329,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z505 74),Z4234,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1424 32),Z5228,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2193,Z6741,Z2193,Z2193⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7531,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z669 u73 73),Z4498,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1576 32),Z5720,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,(R (R Z6921 u6 6) u70 70),Z2337,Z2337⟩,⟨Z3512,(R Z7791 u119 119),Z3512,Z3512⟩⟩,⟨⟨(R u51 Z946 51),Z4737,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1765,(R (R Z6062 u6 6) u70 70),Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z7058,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4080,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1304 u73 73) u121 121),Z5098,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,⟨(R u48 Z2035 48),Z6567,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 (R u116 Z3080 116) 123),(R Z7392 u119 119),(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨Z537,Z4290,Z537,Z537⟩,⟨Z1472,Z5286,Z1472,Z1472⟩,⟨Z2230,Z6793,Z2230,Z2230⟩,⟨Z3335,Z7589,Z3335,Z3335⟩⟩,⟨⟨Z745,Z4550,Z745,Z745⟩,⟨(R u96 Z1608 96),Z5833,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R (R Z6946 u6 6) u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3566⟩,⟨⟨(R u116 Z1022 116),Z4768,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1840,Z6110,Z1840,Z1840⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7086,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 Z1035 116),Z4774,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1848,Z6118,Z1848,Z1848⟩,⟨(R u118 Z2768 118),Z7097,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z310,Z4098,Z310,Z310⟩,⟨Z1312,Z5110,Z1312,Z1312⟩,⟨(R u48 Z2045 48),(R Z6585 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3105,Z7404,Z3105,Z3105⟩⟩,⟨⟨Z557,Z4310,Z557,Z557⟩,⟨Z1478,Z5304,Z1478,Z1478⟩,⟨(R u123 Z2235 123),Z6799,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3359,(R Z7601 u119 119),Z3359,Z3359⟩⟩,⟨⟨Z761,Z4578,Z761,Z761⟩,⟨(R u32 Z1632 32),Z5852,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),(R (R Z6952 u6 6) u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3595⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3879,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1161 21),Z4910,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1901,Z6255,Z1901,Z1901⟩,⟨Z2797,(R Z7148 u119 119),Z2797,Z2797⟩⟩,⟨⟨(R Z348 u67 67),Z4160,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1363,Z5152,Z1363,Z1363⟩,⟨Z2084,(R Z6691 u119 119),Z2084,Z2084⟩,⟨(R Z3152 u121 121),Z7446,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z616,Z4394,Z616,Z616⟩,⟨(R Z1517 u85 85),Z5541,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2274 112),(R Z6844 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3436,Z7696,Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4650,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z5970,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),(R (R Z6989 u6 6) u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3658⟩⟩,⟨⟨⟨Z159,Z3992,Z159,Z159⟩,⟨(R u32 Z1209 32),Z4996,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1972 u70 70) u110 110),Z6348,(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨Z2965,Z7310,Z2965,Z2965⟩⟩,⟨⟨(R Z403 u70 70),Z4206,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u123 Z1402 123),Z5209,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R Z2162 u10 10),(R (R (R Z6727 u6 6) u70 70) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3234 u59 59),(R Z7497 u119 119),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z648,Z4458,Z648,Z648⟩,⟨(R u96 Z1549 96),Z5631,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,(R (R Z6890 u6 6) u70 70),Z2312,Z2312⟩,⟨Z3464,(R Z7744 u119 119),Z3464,Z3464⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4714,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1730,(R (R Z6038 u6 6) u70 70),Z1730,Z1730⟩,⟨(R u112 Z2473 112),(R (R Z7015 u6 6) u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3706⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4052,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1245 96),Z5069,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,Z6440,Z2016,Z2016⟩,⟨(R u123 Z3044 123),Z7353,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4250,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5253,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2214 u59 59),Z6765,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3317,(R Z7542 u119 119),Z3317,Z3317⟩⟩,⟨⟨(R Z695 u6 6),Z4514,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1581 32),Z5745,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2342 u110 110),(R (R (R Z6928 u6 6) u70 70) u119 119),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3522,(R Z7812 u119 119),Z3522,Z3522⟩⟩,⟨⟨Z967,Z4751,Z967,Z967⟩,⟨Z1783,(R (R Z6070 u6 6) u70 70),Z1783,Z1783⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7068,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4780,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u116 Z1854 116),Z6132,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u118 Z2775 118),(R Z7103 u119 119),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z326,Z4118,Z326,Z326⟩,⟨(R u74 Z1336 74),Z5127,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2058 112),Z6599,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3121,Z7412,Z3121,Z3121⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4326,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1485,Z5312,Z1485,Z1485⟩,⟨(R u48 Z2247 48),Z6808,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3392,(R Z7608 u119 119),Z3392,Z3392⟩⟩,⟨⟨Z765,Z4594,Z765,Z765⟩,⟨(R u32 Z1637 32),Z5865,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2406 48),(R (R Z6961 u6 6) u70 70),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1173,Z4915,Z1173,Z1173⟩,⟨Z1920,Z6293,Z1920,Z1920⟩,⟨Z2807,(R Z7167 u119 119),Z2807,Z2807⟩⟩,⟨⟨Z353,Z4172,Z353,Z353⟩,⟨(R Z1385 u59 59),Z5173,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6707,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3156 u121 121),Z7454,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z628,Z4410,Z628,Z628⟩,⟨(R u32 Z1521 32),Z5564,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),(R Z6852 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3446,Z7704,Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4666,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z5997,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2453,(R (R Z6994 u6 6) u70 70),Z2453,Z2453⟩,Z3668⟩⟩,⟨⟨⟨Z165,Z4002,Z165,Z165⟩,⟨(R u32 Z1216 32),Z5053,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1990,Z6365,Z1990,Z1990⟩,⟨Z2984,Z7319,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z497 74),Z4216,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u123 Z1406 123),Z5214,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u74 Z2172 74),Z6733,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u123 Z3250 123),Z7515,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨Z658,Z4474,Z658,Z658⟩,⟨(R u96 Z1559 96),Z5662,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,(R (R Z6894 u6 6) u70 70),Z2318,Z2318⟩,⟨Z3491,(R Z7765 u119 119),Z3491,Z3491⟩⟩,⟨⟨(R Z932 u114 114),Z4726,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1749,(R (R Z6044 u6 6) u70 70),Z1749,Z1749⟩,⟨(R u112 Z2481 112),(R (R (R Z7031 u6 6) u70 70) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3719⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4062,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1255,Z5077,Z1255,Z1255⟩,⟨Z2025,Z6508,Z2025,Z2025⟩,⟨(R u123 (R Z3050 u115 115) 123),Z7363,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z522,Z4262,Z522,Z522⟩,⟨(R u96 Z1450 96),Z5263,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2223 123),Z6771,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3323,Z7578,Z3323,Z3323⟩⟩,⟨⟨Z724,Z4526,Z724,Z724⟩,⟨(R u96 Z1601 96),Z5752,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2346 u110 110),(R (R Z6935 u6 6) u70 70),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3553,(R Z7829 u119 119),Z3553,Z3553⟩⟩,⟨⟨Z989,Z4759,Z989,Z989⟩,⟨(R Z1812 u115 115),(R (R (R Z6087 u6 6) u70 70) u119 119),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 Z2673 116),Z7074,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3871,Z35,Z35⟩,⟨(R u21 Z1096 21),Z4877,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u116 Z1864 116),Z6142,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7120,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,⟨(R u74 Z1341 74),Z5140,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2067 112),(R Z6614 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7419 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4366,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1502,Z5417,Z1502,Z1502⟩,⟨(R u48 Z2254 48),Z6815,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3397,Z7617,Z3397,Z3397⟩⟩,⟨⟨Z771,Z4618,Z771,Z771⟩,⟨(R u96 Z1643 96),Z5872,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z6967 u6 6) u70 70) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3974,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4922,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1925,Z6308,Z1925,Z1925⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7298,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z378,Z4186,Z378,Z378⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z6716 u6 6) u70 70),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3182 u54 54),(R Z7464 u119 119),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z638,Z4426,Z638,Z638⟩,⟨(R u32 Z1531 32),Z5580,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2292,(R Z6859 u119 119),Z2292,Z2292⟩,⟨Z3452,(R Z7714 u119 119),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4682,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6014 u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2460 48),(R (R Z7001 u6 6) u70 70),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3677⟩⟩,⟨⟨⟨Z181,Z4022,Z181,Z181⟩,⟨(R u96 Z1229 96),Z5058,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1997,(R Z6388 u119 119),Z1997,Z1997⟩,⟨(R (R Z2993 u114 114) u121 121),Z7324,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z502 74),Z4226,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1418 32),Z5223,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2183 u110 110),Z6738,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7523,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z665 u73 73),Z4486,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1573 32),Z5706,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,(R (R Z6917 u6 6) u70 70),Z2334,Z2334⟩,⟨Z3500,Z7775,Z3500,Z3500⟩⟩,⟨⟨Z941,Z4734,Z941,Z941⟩,⟨(R Z1761 u114 114),(R (R Z6052 u6 6) u70 70),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2485 112),Z7054,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3737⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4070,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5094,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2029 u119 119),(R Z6556 u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z3075 u59 59),Z7370,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z532,Z4278,Z532,Z532⟩,⟨(R u96 Z1457 96),Z5267,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2227 123),Z6786,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3328,(R Z7584 u119 119),Z3328,Z3328⟩⟩,⟨⟨Z739,Z4538,Z739,Z739⟩,⟨(R u96 Z1605 96),Z5816,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z6942 u6 6) u70 70) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3560⟩,⟨⟨Z1018,Z4763,Z1018,Z1018⟩,⟨Z1818,(R (R Z6098 u6 6) u70 70),Z1818,Z1818⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7082,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3875,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1149 21),Z4905,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6155 u119 119),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 Z2792 51),(R Z7133 u119 119),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z341,Z4150,Z341,Z341⟩,⟨(R u74 Z1353 74),Z5144,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2074 112),(R Z6638 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3145,Z7436,Z3145,Z3145⟩⟩,⟨⟨(R u74 Z595 74),Z4382,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R Z1513 u85 85),Z5524,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2261 48),(R Z6835 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3427,Z7688,Z3427,Z3427⟩⟩,⟨⟨Z775,Z4634,Z775,Z775⟩,⟨(R u96 Z1647 96),(R (R Z5954 u6 6) u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R (R Z6983 u6 6) u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3641⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,⟨(R (R Z1200 u85 85) u119 119),Z4929,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1951,Z6318,Z1951,Z1951⟩,⟨Z2946,Z7304,Z2946,Z2946⟩⟩,⟨⟨Z389,Z4196,Z389,Z389⟩,⟨Z1398,Z5193,Z1398,Z1398⟩,⟨Z2141,(R (R Z6721 u6 6) u70 70),Z2141,Z2141⟩,⟨(R Z3207 u110 110),Z7473,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z643 u9 9),Z4442,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1535 32),Z5586,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2304,Z6882,Z2304,Z2304⟩,⟨Z3458,(R Z7737 u119 119),Z3458,Z3458⟩⟩,⟨⟨Z897,Z4698,Z897,Z897⟩,⟨Z1712,(R (R Z6029 u6 6) u70 70),Z1712,Z1712⟩,⟨(R u48 Z2467 48),(R (R Z7008 u6 6) u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3699⟩⟩,⟨⟨⟨Z187,Z4034,Z187,Z187⟩,⟨(R u96 Z1238 96),Z5064,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2004,Z6418,Z2004,Z2004⟩,⟨(R (R Z2997 u114 114) u121 121),Z7331,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4236,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5239,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2202,(R Z6744 u119 119),Z2202,Z2202⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7535 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z670 u73 73),Z4502,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1577 32),Z5727,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,(R (R Z6922 u6 6) u70 70),Z2338,Z2338⟩,⟨Z3514,(R Z7793 u119 119),Z3514,Z3514⟩⟩,⟨⟨(R u51 Z954 51),Z4738,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1770,(R (R Z6064 u6 6) u70 70),Z1770,Z1770⟩,⟨(R u113 Z2520 113),Z7059,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4082,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R Z1305 u73 73) u121 121),Z5100,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,⟨(R u48 Z2038 48),Z6569,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u123 Z3081 123),(R Z7394 u119 119),(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨(R Z538 u9 9),Z4294,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1473,Z5287,Z1473,Z1473⟩,⟨(R u123 Z2231 123),Z6795,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3337,Z7590,Z3337,Z3337⟩⟩,⟨⟨Z746,Z4558,Z746,Z746⟩,⟨Z1624,Z5834,Z1624,Z1624⟩,⟨(R u48 Z2362 48),(R (R Z6948 u6 6) u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3572⟩,⟨⟨(R u116 Z1024 116),Z4769,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1843 u52 52),Z6111,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7087,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3862,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1036,Z4775,Z1036,Z1036⟩,⟨(R u116 Z1850 116),Z6119,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u118 Z2769 118),Z7098,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z318,Z4102,Z318,Z318⟩,⟨Z1316,Z5111,Z1316,Z1316⟩,⟨(R u48 Z2047 48),(R Z6586 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3108,(R Z7407 u119 119),Z3108,Z3108⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4314,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u21 Z1480 21),Z5305,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2237,(R Z6802 u119 119),Z2237,Z2237⟩,⟨Z3384,Z7602,Z3384,Z3384⟩⟩,⟨⟨Z762,Z4582,Z762,Z762⟩,⟨(R u32 Z1633 32),Z5859,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z6955 u6 6) u70 70) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1163 21),Z4911,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1906,Z6266,Z1906,Z1906⟩,⟨(R u51 Z2804 51),Z7151,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R Z349 u67 67),Z4166,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1371,Z5160,Z1371,Z1371⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6692 u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3153 u121 121),(R Z7449 u119 119),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z618,Z4398,Z618,Z618⟩,⟨(R Z1518 u85 85),Z5558,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2275 112),Z6845,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3437,Z7697,Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4654,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z5978,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R (R Z6991 u6 6) u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3660⟩⟩,⟨⟨⟨Z160,Z3994,Z160,Z160⟩,⟨(R u32 Z1210 32),Z5007,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,Z6349,Z1977,Z1977⟩,⟨(R (R Z2968 u50 50) u57 57),Z7311,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z404,Z4210,Z404,Z404⟩,⟨Z1403,Z5211,Z1403,Z1403⟩,⟨(R u74 Z2166 74),(R (R Z6728 u6 6) u70 70),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3235,Z7500,Z3235,Z3235⟩⟩,⟨⟨Z652,Z4462,Z652,Z652⟩,⟨(R u96 Z1556 96),Z5649,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2313,(R (R Z6891 u6 6) u70 70),Z2313,Z2313⟩,⟨Z3465,Z7747,Z3465,Z3465⟩⟩,⟨⟨Z920,Z4718,Z920,Z920⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6040 u6 6) u70 70),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R (R (R Z7018 u6 6) u70 70) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3708⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4054,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1247 96),Z5070,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,Z6448,Z2018,Z2018⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z7354,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z512,Z4254,Z512,Z512⟩,⟨(R u96 Z1440 96),Z5258,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,Z6766,Z2217,Z2217⟩,⟨Z3319,Z7545,Z3319,Z3319⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4518,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1582 32),Z5746,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2343 u110 110),(R (R Z6929 u6 6) u70 70),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3524,(R Z7814 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4754,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u51 Z1785 51),(R (R Z6074 u6 6) u70 70),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u59 59),Z7069,(R (R (R u51 Z2600 51) u52 52) u59 59),(R (R (R u51 Z2600 51) u52 52) u59 59)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4782,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u116 Z1856 116),Z6133,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u118 Z2776 118),Z7104,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z328,Z4122,Z328,Z328⟩,⟨Z1337,Z5133,Z1337,Z1337⟩,⟨(R u112 Z2061 112),Z6602,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7414,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z565,Z4338,Z565,Z565⟩,⟨(R u21 Z1486 21),Z5368,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2248 48),Z6809,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3393,Z7609,Z3393,Z3393⟩⟩,⟨⟨Z766,Z4606,Z766,Z766⟩,⟨(R u32 Z1638 32),Z5868,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),(R (R Z6962 u6 6) u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1180,Z4916,Z1180,Z1180⟩,⟨Z1922,Z6295,Z1922,Z1922⟩,⟨(R (R Z2862 u52 52) u54 54),(R Z7169 u119 119),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z359,Z4176,Z359,Z359⟩,⟨Z1388,Z5178,Z1388,Z1388⟩,⟨Z2110,Z6708,Z2110,Z2110⟩,⟨(R Z3157 u121 121),(R Z7457 u119 119),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z632,Z4414,Z632,Z632⟩,⟨(R u32 Z1522 32),Z5565,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6853,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3447,Z7705,Z3447,Z3447⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4670,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),Z5998,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z6997 u6 6) u70 70) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3670⟩⟩,⟨⟨⟨Z178,Z4006,Z178,Z178⟩,⟨(R u32 Z1218 32),Z5055,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1992,Z6369,Z1992,Z1992⟩,⟨Z2985,Z7321,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z498 74),Z4218,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1407,Z5215,Z1407,Z1407⟩,⟨(R u74 Z2177 74),Z6734,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u123 Z3256 123),(R Z7518 u119 119),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z659,Z4478,Z659,Z659⟩,⟨(R u96 Z1560 96),Z5679,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,(R (R (R Z6897 u6 6) u70 70) u119 119),Z2319,Z2319⟩,⟨Z3493,Z7769,Z3493,Z3493⟩⟩,⟨⟨(R Z933 u114 114),Z4730,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1756,(R (R Z6046 u6 6) u70 70),Z1756,Z1756⟩,⟨(R u112 Z2482 112),(R (R (R Z7033 u6 6) u70 70) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4064,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5083,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2026 u119 119),(R Z6518 u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7366 u119 119),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z529,Z4266,Z529,Z529⟩,⟨(R u96 Z1451 96),Z5264,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2224,(R Z6775 u119 119),Z2224,Z2224⟩,⟨Z3325,Z7579,Z3325,Z3325⟩⟩,⟨⟨Z735,Z4530,Z735,Z735⟩,⟨(R u96 Z1602 96),Z5785,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),(R (R Z6936 u6 6) u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3555,(R Z7850 u119 119),Z3555,Z3555⟩⟩,⟨⟨Z990,Z4760,Z990,Z990⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z6088 u6 6) u70 70) u119 119),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u116 Z2674 116),Z7075,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3872,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1100 21),Z4900,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1866,Z6144,Z1866,Z1866⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7124 u119 119),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z335,Z4138,Z335,Z335⟩,⟨Z1342,Z5141,Z1342,Z1342⟩,⟨(R u112 Z2070 112),(R Z6616 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3134,Z7422,Z3134,Z3134⟩⟩,⟨⟨Z590,Z4370,Z590,Z590⟩,⟨Z1505,Z5459,Z1505,Z1505⟩,⟨(R u48 Z2255 48),Z6817,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3399,(R Z7627 u119 119),Z3399,Z3399⟩⟩,⟨⟨Z772,Z4622,Z772,Z772⟩,⟨(R u96 Z1644 96),(R (R Z5879 u6 6) u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),(R (R Z6968 u6 6) u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3976,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4923,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1929,Z6313,Z1929,Z1929⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7299,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨(R Z379 u6 6),Z4190,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u123 Z1395 123),Z5186,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z6717 u6 6) u70 70),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3184 u54 54),Z7467,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z639 u9 9),Z4430,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1532 32),Z5581,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z6862,Z2295,Z2295⟩,⟨Z3454,Z7717,Z3454,Z3454⟩⟩,⟨⟨Z883,Z4686,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6018,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z7002 u6 6) u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3680⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,⟨(R u96 Z1232 96),Z5059,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1999,Z6409,Z1999,Z1999⟩,⟨(R (R Z2994 u114 114) u121 121),Z7325,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z503 74),Z4228,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1419 32),Z5225,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,Z6739,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7527 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z666 u73 73),Z4490,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1574 32),Z5707,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,(R (R Z6918 u6 6) u70 70),Z2335,Z2335⟩,⟨Z3505,(R Z7778 u119 119),Z3505,Z3505⟩⟩,⟨⟨(R u51 Z943 51),Z4735,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1762 u114 114),(R (R Z6058 u6 6) u70 70),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z7055,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4074,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1281,Z5096,Z1281,Z1281⟩,⟨Z2030,Z6565,Z2030,Z2030⟩,⟨(R (R Z3077 u52 52) u59 59),Z7376,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨(R Z533 u9 9),Z4282,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1458 96),Z5272,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,(R Z6789 u119 119),Z2228,Z2228⟩,⟨Z3331,Z7587,Z3331,Z3331⟩⟩,⟨⟨Z740,Z4542,Z740,Z740⟩,⟨(R u96 Z1606 96),Z5828,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R (R Z6943 u6 6) u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3561⟩,⟨⟨(R u116 Z1019 116),Z4764,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1820,(R (R Z6100 u6 6) u70 70),Z1820,Z1820⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7084,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1151 21),Z4906,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6160,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 Z2794 51),Z7138,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z342,Z4152,Z342,Z342⟩,⟨Z1355,Z5145,Z1355,Z1355⟩,⟨(R u112 Z2076 112),(R Z6640 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3146,Z7437,Z3146,Z3146⟩⟩,⟨⟨Z600,Z4386,Z600,Z600⟩,⟨(R Z1514 u85 85),Z5534,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2266,Z6839,Z2266,Z2266⟩,⟨Z3432,Z7689,Z3432,Z3432⟩⟩,⟨⟨Z777,Z4638,Z777,Z777⟩,⟨(R u96 Z1648 96),(R (R Z5956 u6 6) u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R (R Z6984 u6 6) u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3651⟩⟩,⟨⟨⟨Z146,Z3984,Z146,Z146⟩,⟨Z1201,Z4931,Z1201,Z1201⟩,⟨(R u118 Z1953 118),Z6322,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2958,Z7306,Z2958,Z2958⟩⟩,⟨⟨Z398,Z4198,Z398,Z398⟩,⟨(R u123 Z1399 123),Z5195,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2144,(R (R Z6722 u6 6) u70 70),Z2144,Z2144⟩,⟨Z3211,(R Z7485 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R Z644 u9 9),Z4446,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1546 96),Z5597,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,(R (R Z6885 u6 6) u70 70),Z2305,Z2305⟩,⟨Z3460,Z7738,Z3460,Z3460⟩⟩,⟨⟨Z900,Z4702,Z900,Z900⟩,⟨Z1723,(R (R Z6030 u6 6) u70 70),Z1723,Z1723⟩,⟨(R u48 Z2468 48),(R (R Z7009 u6 6) u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3701⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4038,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1241 96),Z5065,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,Z6422,Z2007,Z2007⟩,⟨(R u123 Z3031 123),Z7344,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4238,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1426 32),Z5242,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,Z6745,Z2204,Z2204⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7536,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z671,Z4506,Z671,Z671⟩,⟨(R u32 Z1578 32),Z5728,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R (R Z6923 u6 6) u70 70),Z2339,Z2339⟩,⟨Z3515,Z7795,Z3515,Z3515⟩⟩,⟨⟨(R u51 Z955 51),Z4740,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u51 Z1773 51),(R (R Z6065 u6 6) u70 70),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z7060,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3760⟩⟩,⟨⟨⟨Z300,Z4086,Z300,Z300⟩,⟨(R (R Z1306 u73 73) u121 121),Z5105,(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,⟨(R u48 Z2039 48),Z6571,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u123 (R u116 Z3086 116) 123),Z7400,(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨Z544,Z4298,Z544,Z544⟩,⟨(R u21 Z1474 21),Z5293,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u123 Z2232 123),Z6796,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3339,(R Z7593 u119 119),Z3339,Z3339⟩⟩,⟨⟨Z747,Z4562,Z747,Z747⟩,⟨(R u32 Z1627 32),Z5836,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),(R (R Z6949 u6 6) u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3575⟩,⟨⟨(R u116 Z1025 116),Z4770,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1844 u52 52),Z6112,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2724 113),Z7088,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1044 21),Z4777,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u116 Z1852 116),Z6120,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u118 Z2770 118),Z7099,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z320,Z4110,Z320,Z320⟩,⟨(R Z1330 u10 10),Z5114,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2048 48),Z6590,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3109,Z7408,Z3109,Z3109⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4318,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u21 Z1483 21),Z5306,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2242,Z6805,Z2242,Z2242⟩,⟨Z3385,Z7604,Z3385,Z3385⟩⟩,⟨⟨Z763,Z4586,Z763,Z763⟩,⟨(R u32 Z1634 32),Z5862,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2404 48),(R (R Z6958 u6 6) u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1164 21),Z4912,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1907,(R Z6278 u119 119),Z1907,Z1907⟩,⟨(R u51 Z2805 51),(R Z7154 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R Z351 u67 67),Z4168,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1374,Z5166,Z1374,Z1374⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6700 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3154 u121 121),Z7452,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z621,Z4402,Z621,Z621⟩,⟨Z1519,Z5561,Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z6847,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3439,Z7698,Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4658,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z5992,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R (R Z6992 u6 6) u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3665⟩⟩,⟨⟨⟨Z161,Z3998,Z161,Z161⟩,⟨(R u32 Z1212 32),Z5030,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1988,Z6357,Z1988,Z1988⟩,⟨(R (R Z2970 u50 50) u57 57),Z7312,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z405 u70 70),Z4212,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u123 Z1404 123),Z5212,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2170,(R (R Z6730 u6 6) u70 70),Z2170,Z2170⟩,⟨(R Z3236 u59 59),Z7513,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z653,Z4466,Z653,Z653⟩,⟨(R u96 Z1557 96),Z5652,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,(R (R Z6892 u6 6) u70 70),Z2314,Z2314⟩,⟨Z3467,(R Z7750 u119 119),Z3467,Z3467⟩⟩,⟨⟨Z921,Z4720,Z921,Z921⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6041 u6 6) u70 70),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R (R Z7019 u6 6) u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3716⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,⟨Z1250,Z5071,Z1250,Z1250⟩,⟨Z2021,Z6497,Z2021,Z2021⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),(R Z7358 u119 119),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z518,Z4258,Z518,Z518⟩,⟨(R u96 Z1444 96),Z5259,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2218 123),Z6769,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3321,(R Z7548 u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z703 74),Z4522,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1599 96),Z5748,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2344 u110 110),(R (R Z6931 u6 6) u70 70),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3525,Z7816,Z3525,Z3525⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4757,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1787 u33 33),(R (R Z6076 u6 6) u70 70),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 Z2671 116),Z7071,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3869,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4814,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u116 Z1860 116),Z6134,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u118 Z2780 118),Z7106,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z329,Z4124,Z329,Z329⟩,⟨(R u74 Z1339 74),Z5138,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2064 112),Z6604,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3128 u57 57),Z7415,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4346,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1489,Z5414,Z1489,Z1489⟩,⟨(R u48 Z2249 48),Z6810,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3394,Z7611,Z3394,Z3394⟩⟩,⟨⟨Z767,Z4610,Z767,Z767⟩,⟨(R u32 Z1639 32),Z5870,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2408 48),(R (R Z6963 u6 6) u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1191,Z4917,Z1191,Z1191⟩,⟨Z1923,Z6298,Z1923,Z1923⟩,⟨(R Z2865 u52 52),Z7294,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z360,Z4178,Z360,Z360⟩,⟨Z1389,Z5183,Z1389,Z1389⟩,⟨(R Z2131 u73 73),(R (R Z6713 u6 6) u70 70),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3158,Z7458,Z3158,Z3158⟩⟩,⟨⟨Z633,Z4418,Z633,Z633⟩,⟨(R u32 Z1523 32),Z5577,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z6855,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3449,(R Z7708 u119 119),Z3449,Z3449⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4674,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1657 96),Z6002,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R (R Z6998 u6 6) u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3672⟩⟩,⟨⟨⟨Z179,Z4010,Z179,Z179⟩,⟨(R u32 Z1219 32),Z5056,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1993,Z6373,Z1993,Z1993⟩,⟨Z2988,Z7322,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z500 74),Z4220,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1413,Z5217,Z1413,Z1413⟩,⟨(R u74 Z2178 74),Z6735,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3261 u119 119),Z7521,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z660,Z4482,Z660,Z660⟩,⟨(R u96 Z1561 96),Z5692,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,(R (R Z6898 u6 6) u70 70),Z2332,Z2332⟩,⟨Z3495,(R Z7772 u119 119),Z3495,Z3495⟩⟩,⟨⟨(R Z934 u114 114),Z4732,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R Z1759 u114 114),(R (R Z6048 u6 6) u70 70),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2483 112),(R (R Z7035 u6 6) u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3733⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4066,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5091,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2027 u119 119),(R Z6520 u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3052,Z7367,Z3052,Z3052⟩⟩,⟨⟨Z530,Z4270,Z530,Z530⟩,⟨(R u96 Z1452 96),Z5265,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2225 123),Z6779,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3326,Z7580,Z3326,Z3326⟩⟩,⟨⟨Z736,Z4534,Z736,Z736⟩,⟨(R u96 Z1603 96),Z5788,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),(R (R Z6937 u6 6) u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3557⟩,⟨⟨Z992,Z4761,Z992,Z992⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6090 u6 6) u70 70),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7078 u119 119),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4903,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1871,(R Z6153 u119 119),Z1871,Z1871⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7125,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z336,Z4146,Z336,Z336⟩,⟨(R u74 Z1343 74),Z5142,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2071 112),Z6620,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3135,Z7434,Z3135,Z3135⟩⟩,⟨⟨(R Z591 u10 10),Z4374,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1508,Z5482,Z1508,Z1508⟩,⟨(R u48 Z2259 48),Z6829,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3424,(R Z7629 u119 119),Z3424,Z3424⟩⟩,⟨⟨Z773,Z4626,Z773,Z773⟩,⟨(R u96 Z1645 96),Z5943,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R (R Z6970 u6 6) u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3978,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4926,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z1945 u54 54),Z6314,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2882 118),Z7300,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z385,Z4192,Z385,Z385⟩,⟨(R u123 Z1396 123),Z5189,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2136,(R (R Z6718 u6 6) u70 70),Z2136,Z2136⟩,⟨(R u118 Z3189 118),(R Z7470 u119 119),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z640 u9 9),Z4434,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1533 32),Z5582,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2301,(R Z6878 u119 119),Z2301,Z2301⟩,⟨Z3455,(R Z7729 u119 119),Z3455,Z3455⟩⟩,⟨⟨Z894,Z4690,Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6020,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2462 48),(R (R (R Z7005 u6 6) u70 70) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3684⟩⟩,⟨⟨⟨Z185,Z4030,Z185,Z185⟩,⟨(R u96 Z1235 96),Z5062,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2001,Z6413,Z2001,Z2001⟩,⟨(R Z2995 u121 121),(R Z7328 u119 119),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4230,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1420 32),Z5226,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2191,Z6740,Z2191,Z2191⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7530,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z667 u73 73),Z4494,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1575 32),Z5712,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,(R (R Z6919 u6 6) u70 70),Z2336,Z2336⟩,⟨Z3510,Z7781,Z3510,Z3510⟩⟩,⟨⟨(R u51 Z945 51),Z4736,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z1763 u114 114),(R (R Z6061 u6 6) u70 70),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u113 Z2516 113),Z7057,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4078,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1302 u121 121),Z5097,(R Z1302 u121 121),(R Z1302 u121 121)⟩,⟨(R u48 Z2032 48),Z6566,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3078 u52 52),Z7382,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z534 u9 9),Z4286,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1466,Z5280,Z1466,Z1466⟩,⟨(R u123 Z2229 123),Z6792,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3333,Z7588,Z3333,Z3333⟩⟩,⟨⟨Z742,Z4546,Z742,Z742⟩,⟨(R u96 Z1607 96),Z5832,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R (R Z6945 u6 6) u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3564⟩,⟨⟨Z1021,Z4767,Z1021,Z1021⟩,⟨Z1822,Z6108,Z1822,Z1822⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7085,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1152 21),Z4907,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6237,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2795,(R Z7141 u119 119),Z2795,Z2795⟩⟩,⟨⟨Z346,Z4154,Z346,Z346⟩,⟨Z1360,Z5146,Z1360,Z1360⟩,⟨Z2079,Z6650,Z2079,Z2079⟩,⟨Z3147,(R Z7440 u119 119),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z605 74),Z4390,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1515,Z5537,Z1515,Z1515⟩,⟨(R u112 Z2269 112),Z6840,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3433,Z7690,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4642,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z5958,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R (R Z6985 u6 6) u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3654⟩⟩,⟨⟨⟨Z152,Z3986,Z152,Z152⟩,⟨(R u32 Z1203 32),Z4932,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1956 118),(R Z6334 u119 119),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2959,Z7307,Z2959,Z2959⟩⟩,⟨⟨(R Z400 u70 70),Z4202,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1400,Z5197,Z1400,Z1400⟩,⟨(R Z2158 u10 10),(R (R Z6723 u6 6) u70 70),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3225,Z7492,Z3225,Z3225⟩⟩,⟨⟨Z646,Z4450,Z646,Z646⟩,⟨(R u96 Z1547 96),Z5603,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2306,(R (R Z6887 u6 6) u70 70),Z2306,Z2306⟩,⟨Z3462,Z7740,Z3462,Z3462⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4706,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1725,(R (R Z6032 u6 6) u70 70),Z1725,Z1725⟩,⟨(R u48 Z2469 48),(R (R (R Z7012 u6 6) u70 70) u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3703⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4046,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1242 96),Z5067,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2010,(R Z6433 u119 119),Z2010,Z2010⟩,⟨(R u123 Z3032 123),(R Z7349 u119 119),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4242,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5247,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2211,Z6747,Z2211,Z2211⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7538,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4510,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1579 32),Z5743,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,(R (R Z6924 u6 6) u70 70),Z2340,Z2340⟩,⟨Z3517,(R Z7799 u119 119),Z3517,Z3517⟩⟩,⟨⟨(R u51 Z956 51),Z4743,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u51 Z1775 51),(R (R Z6066 u6 6) u70 70),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7064 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3761⟩⟩,⟨⟨⟨Z308,Z4090,Z308,Z308⟩,⟨Z1307,Z5107,Z1307,Z1307⟩,⟨(R u48 Z2041 48),Z6573,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 (R u116 Z3087 116) 123),Z7402,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z545,Z4302,Z545,Z545⟩,⟨Z1476,Z5298,Z1476,Z1476⟩,⟨Z2233,Z6797,Z2233,Z2233⟩,⟨Z3351,Z7596,Z3351,Z3351⟩⟩,⟨⟨Z748,Z4566,Z748,Z748⟩,⟨(R u32 Z1628 32),Z5837,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),(R (R Z6950 u6 6) u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3579⟩,⟨⟨(R u116 Z1031 116),Z4771,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1846,Z6113,Z1846,Z1846⟩,⟨(R u118 Z2763 118),(R Z7091 u119 119),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31684 ok31684)
