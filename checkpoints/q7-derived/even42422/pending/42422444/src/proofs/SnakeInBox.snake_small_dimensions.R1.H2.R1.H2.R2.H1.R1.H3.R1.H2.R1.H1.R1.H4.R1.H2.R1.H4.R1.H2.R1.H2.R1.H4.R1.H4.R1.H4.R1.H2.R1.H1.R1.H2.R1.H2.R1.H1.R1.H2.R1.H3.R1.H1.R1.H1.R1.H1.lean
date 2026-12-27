import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34751 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3359055) (lf 7305793449980110340134) (lf 2113542)) (node (lf 26940786663433) (lf 9297933719155262193694) (lf 26940786663433) (lf 26940786663433)) (node (lf 972891882211819656) (lf 1157562554194542628) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1876163) (lf 1098956382188814350) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3408255) (lf 9076743949046417866822) (lf 112711552835723)) (node (lf 16174686383) (lf 9298113870836938735660) (lf 16174686383) (lf 16174686383)) (node (lf 5436465229) (lf 6051162634893771505672) (lf 5436465229) (lf 5436465229)) (node (lf 8523817079) (lf 137447140966420) (lf 8523817079) (lf 8523817079))) (node (node (lf 1243022086335823893) (lf 9371720687753653223440) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16711622809) (lf 2105377) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215151174) (lf 882780301003620360) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153060609204125884) (lf 7453223278585886048278) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 91268122460180) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675210) (lf 6125057699778824273932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 891820483057057818) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2617319431) (lf 3342687) (lf 9002920926362240368678) (lf 2617319431)) (node (lf 828759099802173576) (lf 8043618172535514284062) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8634058124478226456770) (lf 891820489163980868) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722466349) (lf 882783599538503694) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43431850270727) (lf 963877533244899358) (lf 13556875338) (lf 43431850270727)) (node (lf 64325255864357) (lf 9371846809433940754486) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027399313) (lf 9002650693891923230728) (lf 14027399313) (lf 14027399313)) (node (lf 66528440393785) (lf 1098969576328445972) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10256777044238889312262) (lf 9298113855443775946768) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8389107757) (lf 88519813726216) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068439) (lf 945830695786921992) (lf 135804653068439) (lf 135804653068439)) (node (lf 1056889) (lf 7453367393773962166294) (lf 1056889) (lf 1056889))) (node (node (lf 999887088878010510) (lf 7527046286976412385308) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 178126521466949) (lf 88520752578582) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853197) (lf 882782500026875916) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 14093533210) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 7748524331441874059332) (lf 40134926082057)) (node (lf 97318390243469) (lf 9298086841542593069086) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 17248600134) (lf 114912724082885) (lf 114912724082885)) (node (lf 139653681889454) (lf 945833994321805326) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 783713206245908618) (lf 981896882039767116) (lf 16509747308) (lf 783713206245908618)) (node (lf 12416639143) (lf 9371927876426256826426) (lf 12416639143) (lf 12416639143)) (node (lf 48933972369477) (lf 7453160220494521352200) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827243499579) (lf 945866977925742612) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 31337759301641) (lf 6641584554839210524696) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309039) (lf 141296640294924) (lf 4228309039) (lf 4228309039)) (node (lf 8120901705) (lf 7305550241306580729868) (lf 8120901705) (lf 8120901705)) (node (lf 3449251) (lf 9224281846451064619030) (lf 3449251) (lf 3449251))) (node (node (lf 160531650773029) (lf 8043600157037493141532) (lf 160531650773029) (lf 160531650773029)) (node (lf 5302198343) (lf 90168610816026) (lf 5302198343) (lf 5302198343)) (node (lf 105785658223678075989245982) (lf 9002956940865608237068) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522863) (lf 747687705345048612) (lf 3522863) (lf 3522863)))) (node (node (node (lf 900812294652559497) (lf 3506553) (lf 135253084520516) (lf 900812294652559497)) (node (lf 11879702671) (lf 8043618178033072422952) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300615) (lf 1108000967859552338) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028053) (lf 891795194289242132) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97316511015049) (lf 7379400270195359711248) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639543) (lf 9372081009808703979598) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 7748371176069194350600) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144052309766652090) (lf 137447141638164) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1270064574955225115) (lf 8043681219631762702360) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 516157) (lf 909815644944941070) (lf 516157) (lf 516157)) (node (lf 52232909905995) (lf 675616911664529420) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457297) (lf 882795691481792538) (lf 3457297) (lf 3457297))) (node (node (lf 1026919682631049348) (lf 8855419025868775440412) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964805) (lf 141303619682330) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 1098956382188765198) (lf 1827037) (lf 1827037)) (node (lf 3342661) (lf 9076689887159191650340) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3227987) (lf 882796793678037030) (lf 1204363)) (node (lf 10920724719606218129416) (lf 6862999530218191224862) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1486237360290627659) (lf 891803994342080550) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443547813) (lf 90169483231246) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 981891930814890000) (lf 135253218738246) (lf 112711552868493)) (node (lf 11879653521) (lf 9372080991117006307372) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 7748263089678137262088) (lf 7583965261) (lf 7583965261)) (node (lf 8523800663) (lf 909817289648668692) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 7379535378184181071888) (lf 1237015) (lf 1237015)) (node (lf 67624193450011) (lf 88519813005320) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804250415315) (lf 108860778528776) (lf 135804250415315) (lf 135804250415315)) (node (lf 14093889002893577273406) (lf 9002749780780306956310) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 34636696870927) (lf 7895918118056491204636) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105521) (lf 108862456250388) (lf 2105521) (lf 2105521)) (node (lf 1126020867820241098) (lf 7748371178268217606156) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375389) (lf 107759387836442) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 945847188461338662) (lf 4764852231)) (node (lf 19998818348) (lf 9371783745845017919518) (lf 19998818348) (lf 19998818348)) (node (lf 8634058124478159274122) (lf 107762944933956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639371844329504812) (lf 7453376396575170412558) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 25840603750407) (lf 963877534184423468) (lf 1098989367538319434) (lf 25840603750407)) (node (lf 11363716799950966136868) (lf 9150566945342316298294) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522266157846528083) (lf 882780298318872584) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13872528070710259286072) (lf 945863679390810132) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 118208171548823) (lf 6346382606463792283672) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107357) (lf 141296639574028) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061571222) (lf 134149546344456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105593) (lf 9002893895968383074326) (lf 2105593) (lf 2105593))) (node (node (lf 1318945) (lf 9297933718055750565916) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 882794047717539862) (lf 125907571875973) (lf 125907571875973)) (node (lf 16980353237) (lf 7748524300655548481548) (lf 16980353237) (lf 16980353237)) (node (lf 3424553) (lf 884762) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205152083657170950) (lf 3539313) (lf 9076689904751377694788) (lf 9740205152083657170950)) (node (lf 96768634421388) (lf 8855419026968287068190) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724033677) (lf 13557309514) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577380161132188794928) (lf 9530343438) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 927837191354310794) (lf 981901280086278228) (lf 137455463252086) (lf 927837191354310794)) (node (lf 12819292327) (lf 9298113886230101524552) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158341) (lf 9002686722688942260232) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204713140443) (lf 1107996566926999572) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 84628054252200188107194376) (lf 8043537104443686584344) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341855) (lf 1157562552583929868) (lf 8523341855) (lf 8523341855)) (node (lf 14564384969) (lf 9076437672385918910476) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 9076743922658138800150) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552453) (lf 7896044218846057807900) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839118407) (lf 107762944606234) (lf 5839118407) (lf 5839118407)) (node (lf 14967070879) (lf 135249326424076) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 7305793448880598712356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 111060205011083) (lf 3244411) (lf 1126007667170312260) (lf 111060205011083)) (node (lf 855780697969049742) (lf 7527055302971760164908) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448463) (lf 17248977012) (lf 14027448463) (lf 14027448463)) (node (lf 136905641074869) (lf 82470620020756) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6493974569610265067656) (lf 9371648630159615164432) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825541145) (lf 9372081013107238862932) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269854716114) (lf 7231871349203642138632) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727732084797) (lf 738672804676976662) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15944730714125) (lf 9371864807339775852568) (lf 15944730714125) (lf 15944730714125)) (node (lf 499769) (lf 88520216379406) (lf 499769) (lf 499769)) (node (lf 67626341195803) (lf 7305586270103599759372) (lf 67626341195803) (lf 67626341195803)) (node (lf 3277077) (lf 11006148634) (lf 3277077) (lf 3277077))) (node (node (lf 3154452519) (lf 9372026939125384740892) (lf 3154452519) (lf 3154452519)) (node (lf 12101460473106039095364) (lf 747687708901818404) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1826977) (lf 7305586271203111387150) (lf 1826977) (lf 1826977)) (node (lf 3375433) (lf 9002920925262728740900) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 9463472261) (lf 3391829) (lf 7453376409769309945894) (lf 9463472261)) (node (lf 97318121824393) (lf 7379517371482252951582) (lf 97318121824393) (lf 97318121824393)) (node (lf 181425459019851) (lf 11141390374) (lf 181425459019851) (lf 181425459019851)) (node (lf 974887) (lf 7748380186566983991310) (lf 974887) (lf 974887))) (node (node (lf 7526974222789667537028) (lf 981891931351760920) (lf 1126008766681940038) (lf 7526974222789667537028)) (node (lf 12282405011) (lf 9372026949020989390894) (lf 12282405011) (lf 12282405011)) (node (lf 14027448525) (lf 5534662808028219293704) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672183) (lf 1098968476816801812) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238247673863) (lf 7896107262643771342864) (lf 30238247673863) (lf 30238247673863)) (node (lf 137451705696443) (lf 738678858701897736) (lf 137451705696443) (lf 137451705696443)) (node (lf 122609976631495) (lf 9224263824355973709832) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816703) (lf 7305658333195195957270) (lf 17114816703) (lf 17114816703))) (node (node (lf 52231030431767) (lf 9297870667660967264284) (lf 52231030431767) (lf 52231030431767)) (node (lf 1630403) (lf 1318932) (lf 1630403) (lf 1630403)) (node (lf 6241869853) (lf 7748380185467472363532) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 13288128538) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3424615) (lf 11140956198) (lf 1122313)) (node (lf 3288702989) (lf 9298059819944828796958) (lf 3288702989) (lf 3288702989)) (node (lf 59928551710789) (lf 1157562556342026308) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114685647) (lf 9002902898769591320590) (lf 17114685647) (lf 17114685647))) (node (node (lf 9961593097067841052678) (lf 981891932828155950) (lf 134154512400466) (lf 9961593097067841052678)) (node (lf 12685058213) (lf 8043699252721969889338) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 74774038609928) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058410315284664) (lf 1126007667169984532) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 819742003801809042) (lf 7822122132363240767512) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091061) (lf 1157515273583230988) (lf 16980091061) (lf 16980091061)) (node (lf 1777753) (lf 1107960283043561480) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7748524306153106620438) (lf 3227907) (lf 3227907))) (node (node (lf 270353) (lf 7527055294175667142684) (lf 270353) (lf 270353)) (node (lf 125908377182341) (lf 17248206870) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376087639) (lf 9076689873965052117004) (lf 6376087639) (lf 6376087639)) (node (lf 3162411) (lf 134148204101658) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92919001391241) (lf 3342709) (lf 909834884116725828) (lf 92919001391241)) (node (lf 1433647) (lf 9298239963929923944478) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 1098989370558283850) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727597867093) (lf 1098956382189486094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175837705) (lf 1144052856904466556) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577388711) (lf 9298140910026889052236) (lf 16577388711) (lf 16577388711)) (node (lf 64327135043605) (lf 747672307484540936) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204578791643) (lf 1098993765584617492) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 972878685320454294) (lf 7895990173451506008088) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 17114325179) (lf 88520215707662) (lf 17114325179) (lf 17114325179)) (node (lf 16711885013) (lf 747674506507747340) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 135249997512726) (lf 3244301) (lf 3244301))) (node (node (lf 125905424130181) (lf 9297996768450533867548) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027664488512367419398) (lf 141300800765978) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 17114587343) (lf 78067070566414) (lf 17114587343) (lf 17114587343)) (node (lf 3473729) (lf 882795694166409252) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42334217707533) (lf 3375485) (lf 7748542346939895201862) (lf 42334217707533)) (node (lf 7583703087) (lf 9371765739143089799212) (lf 7583703087) (lf 7583703087)) (node (lf 14966972619) (lf 17249026170) (lf 14966972619) (lf 14966972619)) (node (lf 134705544077493) (lf 91262015455252) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7674638256168252833928) (lf 7526983229984559317008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 9372026973210245202010) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 91268592222216) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 909809593067192342) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069837) (lf 9150566928849641881624) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 1125988427059118094) (lf 1564857) (lf 1564857)) (node (lf 67626072629275) (lf 9224047653772882788364) (lf 67626072629275) (lf 67626072629275)) (node (lf 3277079) (lf 882796790993436698) (lf 3277079) (lf 3277079))) (node (node (lf 10846928735012546469894) (lf 7895963155152276619294) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 119310502125765) (lf 945846092506480676) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810593) (lf 738668406630465550) (lf 1810593) (lf 1810593)) (node (lf 3539273) (lf 945846088949710884) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 13221601413) (lf 3424599) (lf 9076689888258703278118) (lf 13221601413)) (node (lf 6789194545579406164104) (lf 7527109338470707314718) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410282221707) (lf 141298385125414) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925323) (lf 7305793436785970806798) (lf 1925323) (lf 1925323))) (node (node (lf 7527046286980976582788) (lf 981891931620196380) (lf 115462277578826) (lf 7527046286980976582788)) (node (lf 12215287954) (lf 8855401024664405458996) (lf 12215287954) (lf 12215287954)) (node (lf 14027432137) (lf 7305550239107557474312) (lf 14027432137) (lf 14027432137)) (node (lf 139654621749430) (lf 909818389160312852) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 47830836371463) (lf 9371846788543219826704) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107771) (lf 909815644542287880) (lf 8389107771) (lf 8389107771)) (node (lf 118211661586583) (lf 9002920909869565952008) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099733975230) (lf 747680008763654166) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014031999119) (lf 7379454319987958022172) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 141303619682324) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 9224119711366920847372) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 1126008766681628698) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134925950983) (lf 3342701) (lf 1107976775717978150) (lf 40134925950983)) (node (lf 7315365933) (lf 9150503881753393463326) (lf 7315365933) (lf 7315365933)) (node (lf 59928820162573) (lf 945864784204152902) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654084772046) (lf 909805197302775822) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 113809185431691) (lf 1144021519950659638) (lf 1108000964973789266) (lf 113809185431691)) (node (lf 134702859460773) (lf 8043744288718243676218) (lf 134702859460773) (lf 134702859460773)) (node (lf 963886882651390098) (lf 6051207670890045292552) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056315) (lf 108858899480596) (lf 2056315) (lf 2056315))) (node (node (lf 963870386419851410) (lf 6862900447727854010392) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341815) (lf 909815644810723340) (lf 4228341815) (lf 4228341815)) (node (lf 5973401625) (lf 5534662810227242549260) (lf 5973401625) (lf 5973401625)) (node (lf 3318163) (lf 9224263832052555104278) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 8043591149838238384156) (lf 1319057) (lf 1319057)) (node (lf 8412670170696942895236) (lf 1157560354231730198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523604055) (lf 9076707888363561631756) (lf 8523604055) (lf 8523604055)) (node (lf 3309867) (lf 7305658340891777351716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 756688309946753156) (lf 3408249) (lf 945863681135755332) (lf 756688309946753156)) (node (lf 4228243471) (lf 7822230227550390878248) (lf 4228243471) (lf 4228243471)) (node (lf 1695823) (lf 14094180434) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768852) (lf 82465117093908) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 82209907429036952849072136) (lf 7895891089861657165840) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968320663) (lf 9372062994310682837068) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 74774038659080) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144052860663447770) (lf 16509747220) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 50029859676187) (lf 7379535382582227583000) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 1157516373229092878) (lf 12819226783) (lf 12819226783)) (node (lf 16711884953) (lf 9395404812) (lf 16711884953) (lf 16711884953)) (node (lf 3244303) (lf 1125982378402873366) (lf 3244303) (lf 3244303))) (node (node (lf 810742502202318980) (lf 8043699236229295472668) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117661167575234) (lf 2105370) (lf 117661167575234) (lf 117661167575234)) (node (lf 778321) (lf 909805195020632078) (lf 778321) (lf 778321)) (node (lf 3178821) (lf 7453376408669798318116) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1207006484530069517) (lf 3506557) (lf 9076707920249398837318) (lf 1207006484530069517)) (node (lf 7583703057) (lf 7527172396562072010796) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 1157562559563251828) (lf 122609439662223) (lf 122609439662223)) (node (lf 1117027413064843444) (lf 115454224056340) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 29139004497941) (lf 6420241635954756255760) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 9372081032898448162936) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003847) (lf 9224119709167897591816) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153060609606975708) (lf 1107967979624284182) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120957017759884) (lf 6346391615862070296604) (lf 120957017759884) (lf 120957017759884)) (node (lf 1548473) (lf 17247191060) (lf 1548473) (lf 1548473)) (node (lf 122610245066955) (lf 891789696731136012) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 11140382746) (lf 3490073) (lf 3490073))) (node (node (lf 12215189671) (lf 7600833264370896437278) (lf 12215189671) (lf 12215189671)) (node (lf 114912455598217) (lf 141298250907684) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 909805195020681230) (lf 2105553) (lf 2105553)) (node (lf 3260747) (lf 134151425392676) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 1138821) (lf 3539279) (lf 7453367402570055188518) (lf 1138821)) (node (lf 26940786647049) (lf 7895990176750040891422) (lf 26940786647049) (lf 26940786647049)) (node (lf 972891882211803272) (lf 882796797234806822) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1925315) (lf 7231862345302922264590) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 3506559) (lf 9224317901636362715206) (lf 112709673787525)) (node (lf 11879686313) (lf 9371927868729675431980) (lf 11879686313) (lf 11879686313)) (node (lf 5436465225) (lf 6124949611188743929864) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511223) (lf 747687700647411732) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1243039678521868309) (lf 7527055287578597376016) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1531963) (lf 725156514947497992) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 9076680864566774104072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 7748371183765775745046) (lf 2089087) (lf 2089087))) (node (node (lf 17044242358287) (lf 7526983236581629083676) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 141298384551956) (lf 1515681) (lf 1515681)) (node (lf 999920078253867210) (lf 7231862344203410636812) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 909834881834975258) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 9076707902657212792870) (lf 4764803079)) (node (lf 828759099802157192) (lf 8855274911780210950174) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8043708269824413548682) (lf 909834887673495620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68726792233005) (lf 9002893891570336563214) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 981891931754414110) (lf 134153975529546) (lf 25840603766799)) (node (lf 64325255864341) (lf 9371864823832450269238) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948497) (lf 9076437670186895654920) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259515480) (lf 1107976775717404692) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10256777044239291965446) (lf 9372026932528314974224) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107741) (lf 1157559253780561928) (lf 8389107741) (lf 8389107741)) (node (lf 135804116066455) (lf 9002956938666584981512) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056881) (lf 7748515298953851863062) (lf 1056881) (lf 1056881))) (node (node (lf 999903581619609750) (lf 7600833263271384809500) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 117111747322053) (lf 141297310711830) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353243) (lf 9076680866765797359628) (lf 16980353243) (lf 16980353243)) (node (lf 3326245) (lf 115455969345562) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061028098951421958) (lf 3457393) (lf 108864805060676) (lf 9740061028098951421958)) (node (lf 103915460010125) (lf 7896161313535881281566) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 108862456561734) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 9002956941965119864846) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321764490) (lf 1144026468625399884) (lf 16778215532) (lf 927828394321764490)) (node (lf 16577405111) (lf 9372026955618059157562) (lf 16577405111) (lf 16577405111)) (node (lf 48933972369429) (lf 7748308125674411048968) (lf 48933972369429) (lf 48933972369429)) (node (lf 1702428837122097210) (lf 13556596756) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 31337759285257) (lf 6715371531134182948888) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 1157559254048997388) (lf 4228309023) (lf 4228309023)) (node (lf 5973286937) (lf 7453124193896525578252) (lf 5973286937) (lf 5973286937)) (node (lf 3482023) (lf 115458787917846) (lf 3482023) (lf 3482023))) (node (node (lf 160532187643941) (lf 9371765730346996776988) (lf 160532187643941) (lf 160532187643941)) (node (lf 43435608825863) (lf 141298250317850) (lf 43435608825863) (lf 43435608825863)) (node (lf 14967070935) (lf 9224317869750525509644) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 9002758795676143108132) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597722763) (lf 3539321) (lf 137452107808836) (lf 9597722763)) (node (lf 12819226791) (lf 7822320299542938452008) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 1319020) (lf 14027448523) (lf 14027448523)) (node (lf 139104933028021) (lf 909809593067159572) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059465) (lf 7600761199080276983824) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639465) (lf 9298122900026426048596) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 90169080578056) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 1108019656671526932) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834273307) (lf 9298059816646293913624) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516153) (lf 945844441963970574) (lf 516153) (lf 516153)) (node (lf 67626341195859) (lf 6051207673089068548108) (lf 67626341195859) (lf 67626341195859)) (node (lf 3490065) (lf 891802890870751258) (lf 3490065) (lf 3490065))) (node (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 135250735710234) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 675618011176157198) (lf 1827033) (lf 1827033)) (node (lf 3162439) (lf 9224263839749136498724) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3277139) (lf 9002893904764476096550) (lf 1597579)) (node (lf 97318121824421) (lf 7379508364282998194206) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486237360290627659) (lf 909818394999078950) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15369543845) (lf 738668411462385678) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 878297595049787416) (lf 137452242026566) (lf 112711552835717)) (node (lf 16174686377) (lf 7379508373079091216430) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 76974940848136) (lf 7583965257) (lf 7583965257)) (node (lf 8523800631) (lf 945846087204503572) (lf 8523800631) (lf 8523800631))) (node (node (lf 17044108140551) (lf 8043618164838932889616) (lf 17044108140551) (lf 17044108140551)) (node (lf 8254873627) (lf 141296371138568) (lf 8254873627) (lf 8254873627)) (node (lf 119311441748119) (lf 891787500258377736) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093889002893308837950) (lf 9076536757075279380502) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52228882915343) (lf 8043492070646436053020) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 111061479538708) (lf 2105505) (lf 2105505)) (node (lf 1126021967331868874) (lf 90169349013516) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3391773) (lf 1126007667169984538) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 9002956955159259398182) (lf 2617434119)) (node (lf 19998916652) (lf 7822320294045380313118) (lf 19998916652) (lf 19998916652)) (node (lf 1679437) (lf 141300398391364) (lf 1679437) (lf 1679437)) (node (lf 1639378441399271468) (lf 7748524301755060109326) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43432789794823) (lf 878301994572759086) (lf 1107996566927278154) (lf 43432789794823)) (node (lf 93091568025198314593222676) (lf 9372026953419035902006) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823237144659) (lf 891787497707831304) (lf 185823237144659) (lf 185823237144659)) (node (lf 13872528070710125068344) (lf 13153894420) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 118209782161559) (lf 6862891440528599253016) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091067) (lf 88520081489932) (lf 16980091067) (lf 16980091067)) (node (lf 9076770979996205891734) (lf 135249057988616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105585) (lf 9076680872263355498518) (lf 2105585) (lf 2105585))) (node (node (lf 270367) (lf 9371720694350722990108) (lf 270367) (lf 270367)) (node (lf 125908377247941) (lf 891801246972297238) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832803997) (lf 108861046964236) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 16375513114) (lf 3457321) (lf 3457321)))) (node (node (node (lf 92918464454789) (lf 3178869) (lf 9224263857341322543172) (lf 92918464454789)) (node (lf 103365905588364) (lf 9150566932148176764958) (lf 103365905588364) (lf 103365905588364)) (node (lf 121509793800333) (lf 17248632906) (lf 121509793800333) (lf 121509793800333)) (node (lf 16174948529) (lf 134149948997646) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187857) (lf 1117009268907638868) (lf 1126034055449444460) (lf 1187857)) (node (lf 12819292311) (lf 9372026963314640552008) (lf 12819292311) (lf 12819292311)) (node (lf 46734814781461) (lf 9076473698983914684424) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204713140411) (lf 1126010965704917012) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 119307280507017) (lf 6641602569237720039448) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325111) (lf 88520215658510) (lf 12819325111) (lf 12819325111)) (node (lf 16711885015) (lf 9224011624975863758860) (lf 16711885015) (lf 16711885015)) (node (lf 3178761) (lf 9224317875248083648534) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 8043618171436002656284) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834057990151) (lf 108862456250394) (lf 47834057990151) (lf 47834057990151)) (node (lf 14967038159) (lf 137448349712396) (lf 14967038159) (lf 14967038159)) (node (lf 3375425) (lf 7453367401470543560740) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155085) (lf 3277179) (lf 9076897070334237114436) (lf 1155085)) (node (lf 3288719405) (lf 7822230229749414133804) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 16510099574) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664461525) (lf 1098960780235292692) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674566190327676371080) (lf 6346391609265000529936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639529) (lf 9372026971011221946454) (lf 8120639529) (lf 8120639529)) (node (lf 1098997070630109380) (lf 7305658325498614562824) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727732019261) (lf 747680004065935382) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537051025429) (lf 7896134288639582126104) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 1098966829294845966) (lf 466993) (lf 466993)) (node (lf 67626072694859) (lf 7748308127873434304524) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293461) (lf 90167201529882) (lf 3293461) (lf 3293461))) (node (node (lf 2751782919) (lf 9372080982320913285148) (lf 2751782919) (lf 2751782919)) (node (lf 12101460473106039095304) (lf 882795697723179044) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810649) (lf 7453160223793056235534) (lf 1810649) (lf 1810649)) (node (lf 3424585) (lf 9076707901557701165092) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 11074084997) (lf 3473749) (lf 7748524314949199642662) (lf 11074084997)) (node (lf 101716168335497) (lf 8043600158137004769310) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416455883) (lf 11141128230) (lf 120410416455883) (lf 120410416455883)) (node (lf 581671) (lf 91268994875406) (lf 581671) (lf 581671))) (node (node (lf 7527046280383705464964) (lf 878288799225069596) (lf 9076897071433748742214) (lf 7527046280383705464964)) (node (lf 12550856851) (lf 9371765743541136310324) (lf 12550856851) (lf 12550856851)) (node (lf 14027448521) (lf 639585915622244360) (lf 14027448521) (lf 14027448521)) (node (lf 136905775308983) (lf 1107975676205760532) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47830433718279) (lf 8043681215233716191248) (lf 47830433718279) (lf 47830433718279)) (node (lf 1548349) (lf 747686057956655112) (lf 1548349) (lf 1548349)) (node (lf 135804653068499) (lf 7748542312855034740744) (lf 135804653068499) (lf 135804653068499)) (node (lf 17114783967) (lf 7453232285785140805654) (lf 17114783967) (lf 17114783967))) (node (node (lf 86441664369572614550798358) (lf 9371657643955939688476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663171) (lf 2105364) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 91268860657676) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 108858899480602) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3178861) (lf 134151559610406) (lf 13745036271623)) (node (lf 3020201997) (lf 7600977379558972555294) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 909835987185123398) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114685615) (lf 9224263827654508593166) (lf 17114685615) (lf 17114685615))) (node (node (lf 9961593105863934074886) (lf 963877534721294388) (lf 135254024044626) (lf 9961593105863934074886)) (node (lf 16443220149) (lf 9298077849736501100602) (lf 16443220149) (lf 16443220149)) (node (lf 118211795902611) (lf 1107960283042840584) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445854497302812229816) (lf 909835981346619412) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963857191877664914) (lf 8043483061248158040088) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 747686058225090572) (lf 12684992669) (lf 12684992669)) (node (lf 5973401685) (lf 9076897037348888281096) (lf 5973401685) (lf 5973401685)) (node (lf 3252619) (lf 108861718052886) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 7600842270470639566876) (lf 1319071) (lf 1319071)) (node (lf 8412670172896167502018) (lf 88520753250326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087631) (lf 9224263826554996965388) (lf 6376087631) (lf 6376087631)) (node (lf 3195179) (lf 137447141638170) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110511187435657) (lf 3211639) (lf 9076707919149887209540) (lf 110511187435657)) (node (lf 3288719375) (lf 9372026940224896368670) (lf 3288719375) (lf 3288719375)) (node (lf 990906280989769868) (lf 1107996569813041226) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727597867061) (lf 1107963581578444814) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44533509398537) (lf 6346364587667236257808) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577388695) (lf 9150666036628746534988) (lf 16577388695) (lf 16577388695)) (node (lf 102762089264516544363790356) (lf 891787497707880456) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204578791611) (lf 1108000964973576212) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 7969822190145161576584) (lf 7379508360984463310872) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292335) (lf 141296773840910) (lf 12819292335) (lf 12819292335)) (node (lf 14564368537) (lf 891789696731086860) (lf 14564368537) (lf 14564368537)) (node (lf 3293453) (lf 137449020801046) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499013) (lf 9371783744745506291740) (lf 99517413499013) (lf 99517413499013)) (node (lf 118211393167559) (lf 115459526115354) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 738668406630416398) (lf 14966972575) (lf 14966972575)) (node (lf 3506497) (lf 9002893903664964468772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 111063962566726) (lf 42334217805837)) (node (lf 7583703085) (lf 7527109346167288709164) (lf 7583703085) (lf 7583703085)) (node (lf 122609439694991) (lf 141303619682412) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135043461982748884) (lf 107756703137812) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1237139) (lf 7895918111459421437968) (lf 1237139) (lf 1237139)) (node (lf 12416639129) (lf 9372081016405773746266) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 747672312182259720) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672121417788) (lf 945838390623027222) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 9298140881439586730008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 1157562552718147598) (lf 1564849) (lf 1564849)) (node (lf 121510733439179) (lf 738667307118837772) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408153) (lf 891803990382395418) (lf 3408153) (lf 3408153))) (node (node (lf 100617059377319) (lf 8043537107742221467678) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 11007172644) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777873) (lf 747675606019424270) (lf 1777873) (lf 1777873)) (node (lf 3162443) (lf 9076743930354720194596) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 13221798021) (lf 3490135) (lf 9224263840848648126502) (lf 13221798021)) (node (lf 828759099802173604) (lf 7600896314765679738910) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 129206375243915) (lf 1157559255793827878) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846250187) (lf 7453367389375915655182) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 878297595452440606) (lf 945866979670638666) (lf 1171471)) (node (lf 12483723410) (lf 9372026952319524274228) (lf 12483723410) (lf 12483723410)) (node (lf 16174948557) (lf 7748272096877392019464) (lf 16174948557) (lf 16174948557)) (node (lf 136356019486902) (lf 945847186716147732) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 47832447049751) (lf 7600977371862391160848) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 945844441561317384) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164759) (lf 9076707886164538376200) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105473) (lf 9076545764274534137878) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 8043537106642709839900) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459212463857270853) (lf 135250735710228) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241755165) (lf 7305793435686459179020) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 945866977925742618) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 9076897053841562697766) (lf 22541666230281)) (node (lf 7315234829) (lf 9298077834343338311710) (lf 7315234829) (lf 7315234829)) (node (lf 51132458639373) (lf 13288128545) (lf 51132458639373) (lf 51132458639373)) (node (lf 139654084772014) (lf 9002920913168100835342) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 113811198713999) (lf 954870335869190202) (lf 1126015363751706706) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 8855419042361449857082) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 981901281160872082) (lf 6124994647185017716744) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 69827377979483) (lf 1098987168514752532) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1253401) (lf 7379409281792660979736) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 10805673996) (lf 4228341807) (lf 4228341807)) (node (lf 5973385289) (lf 639588114645499916) (lf 5973385289) (lf 5973385289)) (node (lf 3326211) (lf 7748542320551616135190) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 6863008536317934354460) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1125988427595989014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376054815) (lf 9224281840953506480140) (lf 6376054815) (lf 6376054815)) (node (lf 3326251) (lf 7453232293481722200100) (lf 3326251) (lf 3326251)))) (node (node (node (lf 900803498022609028) (lf 3424633) (lf 9224317900536851087428) (lf 900803498022609028)) (node (lf 11142112670088899641358) (lf 7896026211044618059816) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 52232104534087) (lf 17248698450) (lf 52232104534087) (lf 52232104534087)) (node (lf 1675405039931916340) (lf 738672804676943892) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 82209907429036952849055752) (lf 5829873768000938803216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 9372081008709192351820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771155) (lf 1098953083653931016) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144052860663447738) (lf 16778215444) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 50031738724379) (lf 8043618169236979400728) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 882794047180668942) (lf 17114325167) (lf 17114325167)) (node (lf 1794139) (lf 76973061865484) (lf 1794139) (lf 1794139)) (node (lf 3375377) (lf 9224470997635414523926) (lf 3375377) (lf 3375377))) (node (node (lf 1026919682631073957) (lf 9371864809538799108124) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117661570228418) (lf 10805411866) (lf 117661570228418) (lf 117661570228418)) (node (lf 761945) (lf 945833992576466958) (lf 761945) (lf 761945)) (node (lf 3227973) (lf 7748524313849688014884) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1207006484530167821) (lf 3539325) (lf 9224281872839343685702) (lf 1207006484530167821)) (node (lf 11879702701) (lf 9298077842039919706156) (lf 11879702701) (lf 11879702701)) (node (lf 13893165199) (lf 5239505895649074839560) (lf 13893165199) (lf 13893165199)) (node (lf 1135041811574325428) (lf 213012) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46731190542357) (lf 7379472327789397770256) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 88520216551438) (lf 16711622837) (lf 16711622837)) (node (lf 47834326425623) (lf 7305793433487435923464) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609606975676) (lf 6125057705276382412822) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120958896832669) (lf 6420178592157042720796) (lf 120958896832669) (lf 120958896832669)) (node (lf 1548465) (lf 90170758299668) (lf 1548465) (lf 1548465)) (node (lf 138003676356819) (lf 945832893064888332) (lf 138003676356819) (lf 138003676356819)) (node (lf 3522841) (lf 91266713174042) (lf 3522841) (lf 3522841))) (node (node (lf 12215238823) (lf 7822194193255813709854) (lf 12215238823) (lf 12215238823)) (node (lf 119310502109321) (lf 1157559255659610148) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 945833992576516110) (lf 1712289) (lf 1712289)) (node (lf 3293515) (lf 135250937036836) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 1204357) (lf 3162451) (lf 7748515307749944885286) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 8043564129339985739806) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1663051) (lf 891803990382395425) (lf 1663051) (lf 1663051)) (node (lf 15705342146) (lf 7453223274187839537166) (lf 15705342146) (lf 15705342146))) (node (node (lf 95118293082253) (lf 3539327) (lf 13288439878) (lf 95118293082253)) (node (lf 11879686289) (lf 9372026947921477763116) (lf 11879686289) (lf 11879686289)) (node (lf 7583965263) (lf 7231754255613330292744) (lf 7583965263) (lf 7583965263)) (node (lf 8121147479) (lf 882795691481792532) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243039680132481045) (lf 7379508356586416799760) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094124059) (lf 1157502079175065608) (lf 4094124059) (lf 4094124059)) (node (lf 103367511432038939215052822) (lf 9224254817156718952456) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093889002893577470014) (lf 90170020102166) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 34636696870935) (lf 7600770212876601507868) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105529) (lf 107762944606228) (lf 2105529) (lf 2105529)) (node (lf 1126021967399051474) (lf 7305649320498383061004) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293467) (lf 945863679390810138) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1543626759) (lf 3408225) (lf 9224281855247157641254) (lf 1543626759)) (node (lf 3959808045) (lf 9150422816960100646942) (lf 3959808045) (lf 3959808045)) (node (lf 8634004080183119200394) (lf 13154656324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639378441600868428) (lf 9076680867865308987406) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 43432789811215) (lf 954870334661230632) (lf 135253487173706) (lf 43432789811215)) (node (lf 64325524299797) (lf 9371900852629469298742) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728595) (lf 675614712372822024) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515448) (lf 1125991174495322132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 118207768879251) (lf 9372080975723843518480) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107381) (lf 1107974028146950152) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 9224317867551502254088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105599) (lf 107762206408726) (lf 2105599) (lf 2105599))) (node (node (lf 999903581619609742) (lf 7822194192156302082076) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125907840344261) (lf 738678859641421846) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853149) (lf 9224254819355742208012) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 1098993765584617498) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205143287027277830) (lf 3482023) (lf 891820485607211076) (lf 9740205143287027277830)) (node (lf 846773498580074636) (lf 8043735266125826129950) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849541) (lf 1107994370789785670) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132188794928) (lf 9076743918260092289038) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 927837190414786698) (lf 981897981551394894) (lf 135256305746036) (lf 927837190414786698)) (node (lf 101717107859607) (lf 9372080998813587701818) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995625029) (lf 82472499068936) (lf 51132995625029) (lf 51132995625029)) (node (lf 1702429936633724986) (lf 111057922768916) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 84628054252200188107210772) (lf 7379454317788934766616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341879) (lf 1107974028415385612) (lf 8523341879) (lf 8523341879)) (node (lf 8120901657) (lf 78074720927756) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 945838392368316438) (lf 3514795) (lf 3514795))) (node (node (lf 160532187676709) (lf 7600896313666168111132) (lf 160532187676709) (lf 160532187676709)) (node (lf 5839069255) (lf 91270269943834) (lf 5839069255) (lf 5839069255)) (node (lf 14967070927) (lf 9396125708) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 9076545771971115532324) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624254603) (lf 3187075) (lf 1098986069003436100) (lf 13624254603)) (node (lf 11745419407) (lf 9372026945722454507560) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 2105452) (lf 14027448519) (lf 14027448519)) (node (lf 136905641205973) (lf 945838390622994452) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114910844559503) (lf 7822122127965194256400) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825639449) (lf 9372026969911710318676) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 738665112927502344) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732084845) (lf 1126034055449444372) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1270064576834289691) (lf 9371846792941266337816) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 516145) (lf 10805690382) (lf 516145) (lf 516145)) (node (lf 52232909905947) (lf 6124994649384040972300) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522833) (lf 909817289648668698) (lf 3522833) (lf 3522833))) (node (node (lf 30239724216359) (lf 9298140883638609985564) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 137449758998554) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827025) (lf 6124994650483552600078) (lf 1827025) (lf 1827025)) (node (lf 3211591) (lf 7748542328248197529636) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597587) (lf 3293523) (lf 9076680881059448520742) (lf 1597587)) (node (lf 101716168335525) (lf 8043591150937750011934) (lf 101716168335525) (lf 101716168335525)) (node (lf 181424653697099) (lf 945847186716147745) (lf 181424653697099) (lf 181424653697099)) (node (lf 134155788124324) (lf 7231871352502177021966) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 112711552966797) (lf 878300893584719896) (lf 1098987168515063878) (lf 112711552966797)) (node (lf 16174686353) (lf 8043618181331607306286) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 9224002615577585745928) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086666477617206) (lf 11006148628) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 30238650343447) (lf 7527172381168909221904) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845873339) (lf 725162012505718792) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415303) (lf 9002902895471056437256) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114816759) (lf 9224110709665224228886) (lf 17114816759) (lf 17114816759))) (node (node (lf 52231030431771) (lf 8855148809891132719132) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 115459526115348) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869909) (lf 7231871351402665394188) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 909835981346619418) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 9076743931454231822374) (lf 4764917767)) (node (lf 19998916654) (lf 7896107270340352737310) (lf 19998916654) (lf 19998916654)) (node (lf 44535388921925) (lf 1107993271278157892) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114734799) (lf 108861181181966) (lf 17114734799) (lf 17114734799))) (node (node (lf 43433863667727) (lf 954870335063883822) (lf 9224471026222716846154) (lf 43433863667727)) (node (lf 12416622757) (lf 9372062982216054931510) (lf 12416622757) (lf 12416622757)) (node (lf 185823505580115) (lf 909801896485748744) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775554777) (lf 107759387836436) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 100615985488019) (lf 7379400274593406222360) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 141296639623180) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061472918) (lf 137448081276936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 9224254824853300346902) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 6862972507520915324956) (lf 270365) (lf 270365)) (node (lf 117111747289221) (lf 909815645481811990) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353229) (lf 891789699281633292) (lf 16980353229) (lf 16980353229)) (node (lf 3506473) (lf 16509747226) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110510650499205) (lf 3277173) (lf 7748542345840383574084) (lf 110510650499205)) (node (lf 103365704188044) (lf 9298140884738121613342) (lf 103365704188044) (lf 103365704188044)) (node (lf 990906280989769924) (lf 111061479817290) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140753663295664) (lf 135249460641806) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 9346855575561) (lf 1080981571400237142) (lf 1126035154961088620) (lf 9346855575561)) (node (lf 16577454263) (lf 9372081006510169096264) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158293) (lf 9224047651573859532808) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067163867) (lf 14093533204) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 828750302635278472) (lf 7527046284777389129752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325103) (lf 141296773791758) (lf 12819325103) (lf 12819325103)) (node (lf 14564384921) (lf 675616911396077580) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 10067214358) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063557) (lf 8855274910680699322396) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302181895) (lf 141300532297754) (lf 5302181895) (lf 5302181895)) (node (lf 17114587351) (lf 1125976880844734476) (lf 17114587351) (lf 17114587351)) (node (lf 3408193) (lf 7748515306650433257508) (lf 3408193) (lf 3408193)))) (node (node (node (lf 24740957921293) (lf 3309947) (lf 9224471022924181962820) (lf 24740957921293)) (node (lf 3288719401) (lf 9150395803058917769260) (lf 3288719401) (lf 3288719401)) (node (lf 13893198023) (lf 17248993398) (lf 13893198023) (lf 13893198023)) (node (lf 139104664461493) (lf 1107967979624251412) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7674638256168252850316) (lf 6862900443329807499280) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 9298276023513268551766) (lf 8120639513) (lf 8120639513)) (node (lf 1098999269653364932) (lf 7453232278088559411208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329366077) (lf 882787994900316182) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237069845) (lf 9298113859841822457880) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788214909369626001440) (lf 1157559254183215118) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 50033349713947) (lf 82472767504396) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326229) (lf 1098968476816801818) (lf 3326229) (lf 3326229))) (node (node (lf 3691372583) (lf 6715371534432717832222) (lf 3691372583) (lf 3691372583)) (node (lf 12101460473106039078920) (lf 891802896977936420) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1810641) (lf 82472901722126) (lf 1810641) (lf 1810641)) (node (lf 3457353) (lf 9224281854147646013476) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 13221568645) (lf 3539285) (lf 108862791794726) (lf 13221568645)) (node (lf 97318121808009) (lf 9371765731446508404766) (lf 97318121808009) (lf 97318121808009)) (node (lf 113813212455051) (lf 17248337958) (lf 113813212455051) (lf 113813212455051)) (node (lf 196820500791334) (lf 9002758783581515202574) (lf 196820500791334) (lf 196820500791334))) (node (node (lf 7527046286980976582794) (lf 878304192388087836) (lf 9224471024023693590598) (lf 7527046286980976582794)) (node (lf 102266796671122) (lf 8043618184630142189620) (lf 102266796671122) (lf 102266796671122)) (node (lf 16174948559) (lf 6124958618387998687240) (lf 16174948559) (lf 16174948559)) (node (lf 140204310192311) (lf 882796790993436692) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447000599) (lf 9150485859658302554128) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124085) (lf 882794046778015752) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631447) (lf 111059801817096) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783935) (lf 7748380190965030502422) (lf 17114783935) (lf 17114783935))) (node (node (lf 86441664369572614550798350) (lf 6641584557038233780252) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 8657928212) (lf 1728707) (lf 1728707)) (node (lf 8389369941) (lf 747674511205515276) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 1098987168514752538) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541129293831) (lf 3244397) (lf 135251071254566) (lf 22541129293831)) (node (lf 7315234853) (lf 7822338308443889827870) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710733) (lf 909835985037639750) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772278959) (lf 7748542316153569624078) (lf 15772278959) (lf 15772278959))) (node (node (lf 9961593105864873598982) (lf 954870335600754742) (lf 137453047332946) (lf 9961593105864873598982)) (node (lf 16443154597) (lf 7896161328929044070458) (lf 16443154597) (lf 16443154597)) (node (lf 120410819158163) (lf 1125974681820758024) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153058410315055288) (lf 945864778902454292) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 963870386017198226) (lf 6198817661073102192664) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 882794047046451212) (lf 16980091053) (lf 16980091053)) (node (lf 5973401673) (lf 9224470989938833129480) (lf 5973401673) (lf 5973401673)) (node (lf 3260675) (lf 891795196839772182) (lf 3260675) (lf 3260675))) (node (node (lf 1319069) (lf 7822203199355556839452) (lf 1319069) (lf 1319069)) (node (lf 7822338331541218279556) (lf 1157559254720086038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523604059) (lf 111060070252556) (lf 8523604059) (lf 8523604059)) (node (lf 3244331) (lf 1126034055449444378) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 9224281871739832057924) (lf 110512261177481)) (node (lf 4228243495) (lf 9372080983420424912926) (lf 4228243495) (lf 4228243495)) (node (lf 990904631520952460) (lf 1157562556744679498) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528305913909) (lf 1125977980356362254) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82208726765350394861289480) (lf 7379382255796850196496) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 105015642742935) (lf 9372026965513663807564) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 945830694041632776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204578660539) (lf 884756) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 972878685320454280) (lf 7379517368183718068248) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292319) (lf 738678859104550926) (lf 12819292319) (lf 12819292319)) (node (lf 16711885001) (lf 909804095509004300) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 1098960780235997206) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 7527172387765978988572) (lf 125906229502117) (lf 125906229502117)) (node (lf 963883583378350274) (lf 141301337702426) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587295) (lf 882783596853755918) (lf 17114587295) (lf 17114587295)) (node (lf 3522881) (lf 9076680879959936892964) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1206988891270283277) (lf 3416479) (lf 909835983628353606) (lf 1206988891270283277)) (node (lf 3288670225) (lf 8043618180232095678508) (lf 3288670225) (lf 3288670225)) (node (lf 13893197967) (lf 141304022384748) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461982748852) (lf 108856348983316) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161207443) (lf 8043492064049366286352) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 9372063014101892137072) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907539) (lf 9002758780282980319240) (lf 65427317907539) (lf 65427317907539)) (node (lf 114852675792886373586534460) (lf 10066542614) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 9372026936926361485336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 88520752545812) (lf 1564833) (lf 1564833)) (node (lf 138003542139091) (lf 747674506507796492) (lf 138003542139091) (lf 138003542139091)) (node (lf 3424537) (lf 909818389160312858) (lf 3424537) (lf 3424537))) (node (node (lf 100067236446375) (lf 6862963501421172195358) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455614601) (lf 17248321572) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105561) (lf 882783596853805070) (lf 2105561) (lf 2105561)) (node (lf 3195211) (lf 9224317882944665042980) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1006706695) (lf 3539287) (lf 7748542329347709157414) (lf 1006706695)) (node (lf 792726454291169416) (lf 7822257243650597011486) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129207314800843) (lf 1125991177113255974) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 7748515294555805351950) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 17043571204103) (lf 878300893987373086) (lf 9076743951245441122378) (lf 17043571204103)) (node (lf 12483739794) (lf 9372080995515052818484) (lf 12483739794) (lf 12483739794)) (node (lf 14027432081) (lf 78074452492296) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371592886) (lf 11140382740) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10256632915856673923078) (lf 7822338300747308433424) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8389107765) (lf 10805641224) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068487) (lf 9224281838754483224584) (lf 135804653068487) (lf 135804653068487)) (node (lf 1056895) (lf 9224119716864478986262) (lf 1056895) (lf 1056895))) (node (node (lf 122608365592727) (lf 6641602571436743295004) (lf 122608365592727) (lf 122608365592727)) (node (lf 178125984563269) (lf 137449758998548) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369885) (lf 7748515293456293724172) (lf 8389369885) (lf 8389369885)) (node (lf 3227941) (lf 13556596762) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 9224480013630762303526) (lf 40133852274697)) (node (lf 59926403915789) (lf 9371864810638310735902) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 13288874054) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957100495022) (lf 9224281842053018107918) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 113810124955787) (lf 963877535123947578) (lf 9224480037820018114642) (lf 113810124955787)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 981902380672499858) (lf 7231799291609604079624) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 69827377979451) (lf 1107994367903711252) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 13745439023113) (lf 7895918115857467949080) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341791) (lf 17248124940) (lf 4228341791) (lf 4228341791)) (node (lf 8120901717) (lf 6051171644292049518604) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 111060741341206) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 7379517370382741323804) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 90162369667098) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 115458116829196) (lf 6375989279) (lf 6375989279)) (node (lf 3391789) (lf 7748380198661611896868) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900812294115631236) (lf 3449251) (lf 13154222148) (lf 900812294115631236)) (node (lf 97318524477583) (lf 9371765736944066543656) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 115459526328402) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675407238955171892) (lf 747680004065902612) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 79724190736521) (lf 6420169578360718196752) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 9372026966613175435342) (lf 1515577) (lf 1515577)) (node (lf 121510330785989) (lf 6125057697579801018376) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144052860663316666) (lf 134148204101652) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50031738740763) (lf 7822320290746845429784) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 1157532865903755278) (lf 17114325151) (lf 17114325151)) (node (lf 67626206978131) (lf 1098955282677137420) (lf 67626206978131) (lf 67626206978131)) (node (lf 3408145) (lf 9224480004834669281302) (lf 3408145) (lf 3408145))) (node (node (lf 1026915284316102788) (lf 7896161312436369653788) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1646665) (lf 17247862810) (lf 1646665) (lf 1646665)) (node (lf 1056857) (lf 9529622542) (lf 1056857) (lf 1056857)) (node (lf 3260741) (lf 108862657576996) (lf 3260741) (lf 3260741)))) (node (node (node (lf 95117487743115) (lf 3359103) (lf 115462009143366) (lf 95117487743115)) (node (lf 11879702697) (lf 9371864818334892130348) (lf 11879702697) (lf 11879702697)) (node (lf 14966972559) (lf 630578715964833800) (lf 14966972559) (lf 14966972559)) (node (lf 9298276040562678857908) (lf 7247970324) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46732801155093) (lf 7600833256674315042832) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 10805583892) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003799) (lf 7748515291257270468616) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513900345000124) (lf 7231862349700968775702) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224588) (lf 6641539521041959993372) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548449) (lf 141298250317844) (lf 1548449) (lf 1548449)) (node (lf 138003676356811) (lf 9395453964) (lf 138003676356811) (lf 138003676356811)) (node (lf 3162395) (lf 1107976775717404698) (lf 3162395) (lf 3162395))) (node (node (lf 1384489) (lf 8043555122140730982430) (lf 1384489) (lf 1384489)) (node (lf 972891882211819716) (lf 1107975679092113444) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9445732885817342951584) (lf 9529671694) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342667) (lf 137449960325156) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 1597573) (lf 3195219) (lf 107763280150566) (lf 1597573)) (node (lf 10920724719606218145800) (lf 9297942726354516951070) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 50033081294923) (lf 891803996489564198) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443547845) (lf 7748371179367729233934) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 963877532305375248) (lf 134153707094086) (lf 112710479126669)) (node (lf 16174686381) (lf 9298276000423524368428) (lf 16174686381) (lf 16174686381)) (node (lf 5436465169) (lf 7305541231908302716936) (lf 5436465169) (lf 5436465169)) (node (lf 66528440148023) (lf 891802890870751252) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1243039680132513813) (lf 9371765723749927010320) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 67624059232283) (lf 725157614459142152) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441748167) (lf 7453376393276635529224) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634616894) (lf 738672809508896790) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915351) (lf 7822131141761518780444) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 141300398063636) (lf 1450145) (lf 1450145)) (node (lf 1126021967399051466) (lf 7453223273088327909388) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3326235) (lf 13153894426) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 115459861659686) (lf 2617368583)) (node (lf 163831125229612) (lf 9297996769550045495326) (lf 163831125229612) (lf 163831125229612)) (node (lf 8634058123378647646346) (lf 17248583748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639378441600868396) (lf 9224254820455253835790) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 43433863553039) (lf 954870334929666092) (lf 137452510462026) (lf 43433863553039)) (node (lf 64324987297813) (lf 9371909859828724056118) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 747672307484491784) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950812216) (lf 891820483057057812) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 100615985504407) (lf 5829873772398985314328) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107373) (lf 725157614727577612) (lf 12685107373) (lf 12685107373)) (node (lf 8191327264458147414166) (lf 9127690248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105597) (lf 882787997585014806) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843072142) (lf 8855211860285916020764) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 747686058896179222) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 7453376395475658784780) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 1126015363751493658) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152083120300038) (lf 3506545) (lf 9002902928456405270596) (lf 9740205152083120300038)) (node (lf 103365905588388) (lf 8043744273325080887326) (lf 103365905588388) (lf 103365905588388)) (node (lf 112713566560397) (lf 1126008769299300422) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657395039200477232) (lf 9224317870850037137422) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 927837191354318991) (lf 963886881576763476) (lf 137455329034356) (lf 927837191354318991)) (node (lf 135802102669463) (lf 9371864833728054919240) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995624981) (lf 675614718144200712) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204713140459) (lf 1098989367538040852) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 84628054252200188107210760) (lf 7895963151853741735960) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 1125988426924900364) (lf 4228243487) (lf 4228243487)) (node (lf 14564384981) (lf 639588120148426764) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 9002956946363166375958) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 7822257242551085383708) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528711) (lf 141298384551962) (lf 4899528711) (lf 4899528711)) (node (lf 17114587355) (lf 134149814779916) (lf 17114587355) (lf 17114587355)) (node (lf 3359031) (lf 9224119724561060380708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624270987) (lf 3219847) (lf 1107993268392394820) (lf 13624270987)) (node (lf 12819226767) (lf 9372080988917983051816) (lf 12819226767) (lf 12819226767)) (node (lf 114912858267791) (lf 16375881844) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641205941) (lf 10066509844) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 114908697043081) (lf 8043483056850111528976) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639541) (lf 9298276022413756923988) (lf 8120639541) (lf 8120639541)) (node (lf 990910679573217476) (lf 9076536749378697986056) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727732084829) (lf 1126035154961088532) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1286173) (lf 7822338305145354944536) (lf 1286173) (lf 1286173)) (node (lf 1056831) (lf 17248141326) (lf 1056831) (lf 1056831)) (node (lf 52232909840411) (lf 7231799293808627335180) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 945846087204503578) (lf 3178773) (lf 3178773))) (node (node (lf 25841275035655) (lf 9371927859933582409756) (lf 25841275035655) (lf 25841275035655)) (node (lf 48933166948361) (lf 141304022384666) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105567) (lf 7231799294908138962958) (lf 2105567) (lf 2105567)) (node (lf 3342663) (lf 111061680865316) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 106662426919044) (lf 3342675) (lf 9224254833649393369126) (lf 106662426919044)) (node (lf 92919941079177) (lf 6863008537417445982238) (lf 92919941079177) (lf 92919941079177)) (node (lf 181425459003467) (lf 11140382753) (lf 181425459003467) (lf 181425459003467)) (node (lf 974919) (lf 7453232281387094294542) (lf 974919) (lf 974919))) (node (node (lf 6346382602072256233604) (lf 954870333587488792) (lf 1107994367904022598) (lf 6346382602072256233604)) (node (lf 12550856885) (lf 8043744282121173909550) (lf 12550856885) (lf 12550856885)) (node (lf 7583965201) (lf 639585915219591176) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672215) (lf 90167201529876) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47830836387863) (lf 7822320286348798918672) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845889723) (lf 88519813054472) (lf 16845889723) (lf 16845889723)) (node (lf 119311441649815) (lf 9076689871766028861448) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114816735) (lf 7231871356900223533078) (lf 17114816735) (lf 17114816735))) (node (node (lf 34636696838159) (lf 9150296715071022415900) (lf 34636696838159) (lf 34636696838159)) (node (lf 1614019) (lf 141301337702420) (lf 1614019) (lf 1614019)) (node (lf 8389369947) (lf 7305658327697637818380) (lf 8389369947) (lf 8389369947)) (node (lf 3473693) (lf 945864778902454298) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 9224317884044176670758) (lf 4765048839)) (node (lf 1417261) (lf 8043681222930297585694) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 1126007669787672644) (lf 59928820162635) (lf 59928820162635)) (node (lf 17114734767) (lf 891790798793261070) (lf 17114734767) (lf 17114734767))) (node (node (lf 9961448981879765196806) (lf 963877534318641198) (lf 14093746258) (lf 9961448981879765196806)) (node (lf 16443187381) (lf 9372080996614564446262) (lf 16443187381) (lf 16443187381)) (node (lf 185823505596499) (lf 9126969352) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775554745) (lf 1107993268392067092) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118209782210711) (lf 7526974227183351070744) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 738678858970333196) (lf 12685058205) (lf 12685058205)) (node (lf 9076798001593970114710) (lf 1098953083654602760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 7453376400973216923670) (lf 3195139) (lf 3195139))) (node (node (lf 270361) (lf 7379481341585722294300) (lf 270361) (lf 270361)) (node (lf 125907840311429) (lf 10805755926) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832738461) (lf 9002902897670079692812) (lf 14832738461) (lf 14832738461)) (node (lf 3522857) (lf 16778215450) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92919001325701) (lf 3309941) (lf 111063828348996) (lf 92919001325701)) (node (lf 846773498580074636) (lf 9371927861033094037534) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8117504253868195217548) (lf 141300801044554) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 137448483930126) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898509) (lf 1144046259834699888) (lf 9224480056511715786868) (lf 44531361898509)) (node (lf 12282290327) (lf 9150539935839179931724) (lf 12282290327) (lf 12282290327)) (node (lf 64327672045637) (lf 738665108095582216) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067032763) (lf 115455969345556) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 972865490711134344) (lf 7822194189957278826520) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819325087) (lf 725162012908371982) (lf 12819325087) (lf 12819325087)) (node (lf 14564368585) (lf 738667307118788620) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 134150485868566) (lf 3178765) (lf 3178765))) (node (node (lf 125906229469349) (lf 9150422815860589019164) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839052807) (lf 111061479538714) (lf 5839052807) (lf 5839052807)) (node (lf 14967038111) (lf 9224470992137856385036) (lf 14967038111) (lf 14967038111)) (node (lf 3440961) (lf 107763145932836) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42333143965709) (lf 3342715) (lf 9224480030123436720196) (lf 42333143965709)) (node (lf 3288719377) (lf 9297969755648862617644) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 16778535034) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664330421) (lf 90162369609748) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252850312) (lf 7379409277394614468624) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 9372081014206750490710) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716100) (lf 7748380183268449107976) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114852675792889672658419804) (lf 891795194289274902) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537051025421) (lf 8043744270026546003992) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564861) (lf 1107974028549603342) (lf 1564861) (lf 1564861)) (node (lf 67626072694811) (lf 9076473701182937939980) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211543) (lf 1125990074983677978) (lf 3211543) (lf 3211543))) (node (node (lf 3154436103) (lf 7379454321087469649950) (lf 3154436103) (lf 3154436103)) (node (lf 114912455614661) (lf 909817295487451172) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105565) (lf 9076473702282449567758) (lf 2105565) (lf 2105565)) (node (lf 3490121) (lf 115459727441956) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 11074117765) (lf 3359063) (lf 891803992932794406) (lf 11074117765)) (node (lf 101716168319113) (lf 7379535385880762466334) (lf 101716168319113) (lf 101716168319113)) (node (lf 129207314784459) (lf 91270270517286) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056427) (lf 9224119712466432475150) (lf 2056427) (lf 2056427))) (node (node (lf 7527046286980775231620) (lf 954870333855924252) (lf 9224480031222948347974) (lf 7527046286980775231620)) (node (lf 12483739828) (lf 9371864822732938641460) (lf 12483739828) (lf 12483739828)) (node (lf 14027448465) (lf 7231763262812585050120) (lf 14027448465) (lf 14027448465)) (node (lf 139654621749462) (lf 891803990382395412) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 30238650327047) (lf 9298059812248247402512) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094124061) (lf 891801246032773128) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164807) (lf 909801898767892488) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310257855) (lf 91269531746326) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86441664369572614550765582) (lf 6862945485923151052828) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 17247862804) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 9076545758776975998988) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 1107994367903711258) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133315338247) (lf 3309933) (lf 137450094542886) (lf 40133315338247)) (node (lf 4094009357) (lf 8043699237328807100446) (lf 4094009357) (lf 4094009357)) (node (lf 44535388872717) (lf 1157536168196784198) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114456239) (lf 111060204470286) (lf 17114456239) (lf 17114456239))) (node (node (lf 96216999387275) (lf 963877534855512118) (lf 1098993765584830546) (lf 96216999387275)) (node (lf 134702591025317) (lf 8043735281518988918842) (lf 134702591025317) (lf 134702591025317)) (node (lf 981902380739748034) (lf 675614712641273864) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1153058410180837560) (lf 13288128532) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 963870386419859607) (lf 6420178589958019465240) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564735) (lf 891801246301208588) (lf 1564735) (lf 1564735)) (node (lf 8120901719) (lf 9224479997138087886856) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 9076689879462610255894) (lf 3293443) (lf 3293443))) (node (node (lf 1319065) (lf 6862999529118679597084) (lf 1319065) (lf 1319065)) (node (lf 8412634141899923931268) (lf 1107974029086474262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087583) (lf 909804097791148044) (lf 6376087583) (lf 6376087583)) (node (lf 3260715) (lf 7231871364596804927524) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261243017) (lf 3277175) (lf 115461874925636) (lf 110512261243017)) (node (lf 3154436111) (lf 7379508369780556333096) (lf 3154436111) (lf 3154436111)) (node (lf 990906280989720716) (lf 14093533217) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727329169461) (lf 9224470993237368012814) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 7526956208386795044880) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802505322647) (lf 9298276018015710412876) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726248130400518164) (lf 9127018504) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138004481663163) (lf 16375513108) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 32437673631771) (lf 9371765728147973521432) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325175) (lf 747686058359308302) (lf 17114325175) (lf 17114325175)) (node (lf 14564270233) (lf 945832893064839180) (lf 14564270233) (lf 14564270233)) (node (lf 3211535) (lf 1107967979624955926) (lf 3211535) (lf 3211535))) (node (node (lf 125906229436549) (lf 7822338307344378200092) (lf 125906229436549) (lf 125906229436549)) (node (lf 113263121064130) (lf 1318938) (lf 113263121064130) (lf 113263121064130)) (node (lf 778329) (lf 891790796242714638) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 9224254832549881741348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1207006483456327693) (lf 3473789) (lf 9002920943954426413126) (lf 1207006483456327693)) (node (lf 7583703081) (lf 9371783753541599313964) (lf 7583703081) (lf 7583703081)) (node (lf 14966972615) (lf 1108019659557224564) (lf 14966972615) (lf 14966972615)) (node (lf 1135043461982617780) (lf 111055640674324) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1728659) (lf 9297870661063897497616) (lf 1728659) (lf 1728659)) (node (lf 12416622761) (lf 9372081028500401651824) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470487) (lf 9076545756577952743432) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067245789) (lf 1098960780235325462) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736230924) (lf 9372080980121890029592) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 10804740116) (lf 2105535) (lf 2105535)) (node (lf 138003542139083) (lf 882782497342177292) (lf 138003542139083) (lf 138003542139083)) (node (lf 3473689) (lf 945847186716147738) (lf 3473689) (lf 3473689))) (node (node (lf 11678318759) (lf 7527046288075924013086) (lf 11678318759) (lf 11678318759)) (node (lf 119310502125705) (lf 90170758889508) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777825) (lf 891790796242763790) (lf 1777825) (lf 1777825)) (node (lf 3244363) (lf 11006738468) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1543577607) (lf 3318163) (lf 111061815083046) (lf 1543577607)) (node (lf 828755251310133384) (lf 7896044219945569435678) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410416439435) (lf 891820483057057825) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 107761669537806) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25839664226311) (lf 878304192522305566) (lf 9224317903835385970762) (lf 25839664226311)) (node (lf 1482805) (lf 8043618185729653817398) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 639585921125171208) (lf 16174948553) (lf 16174948553)) (node (lf 139654554370230) (lf 91266713174036) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10256777031044749778950) (lf 9371864802941729341456) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094009373) (lf 17248092168) (lf 4094009373) (lf 4094009373)) (node (lf 122609976533143) (lf 115457848393736) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056893) (lf 7305793441184017317910) (lf 1056893) (lf 1056893))) (node (node (lf 855771900802154638) (lf 7379472334386467536924) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 178126521434181) (lf 141304022384660) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853205) (lf 107761535320076) (lf 14832853205) (lf 14832853205)) (node (lf 3260709) (lf 1098989367538040858) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 7453376426261984362564) (lf 40134926016521)) (node (lf 90673421238059478307602444) (lf 8043708244528061857822) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 13288611910) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654084542638) (lf 115458251046926) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 113811198828687) (lf 981891933633462330) (lf 16375513196) (lf 113811198828687)) (node (lf 11437260579666835849238) (lf 9298140900131284402234) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (node (lf 68727731871803) (lf 1126008766681628692) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 48929945346069) (lf 8043492068447412797464) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341883) (lf 88520082161676) (lf 8523341883) (lf 8523341883)) (node (lf 5973385241) (lf 7231763265011608305676) (lf 5973385241) (lf 5973385241)) (node (lf 3416479) (lf 9076707893861119770646) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681447624741) (lf 7822239228152575868956) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 47834058006599) (lf 90170758299674) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 945832894810177548) (lf 8523603999) (lf 8523603999)) (node (lf 3359023) (lf 91270471270436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 900812294652502148) (lf 3473785) (lf 134153572876356) (lf 900812294652502148)) (node (lf 11879702695) (lf 7379535391378320605224) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720590862) (lf 1098993768604794962) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104933028069) (lf 882787994900283412) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114908697059469) (lf 6862891436130552741904) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655833) (lf 9298276019115222040654) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206611) (lf 7305649318299359805448) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135045110511911098) (lf 135247849947156) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1270046982769180699) (lf 7896107267041817853976) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9371806279240076607646) (lf 891801246435426318) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626206978075) (lf 1125976880844013580) (lf 67626206978075) (lf 67626206978075)) (node (lf 3440913) (lf 747687700647411738) (lf 3440913) (lf 3440913))) (node (node (lf 1026919682362613892) (lf 8043735265026314502172) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535120453701) (lf 134151224066074) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 78072573493262) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293509) (lf 891802893421166628) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112709673787531) (lf 3383707) (lf 945864780647383110) (lf 112709673787531)) (node (lf 11879702673) (lf 9150539918246993887276) (lf 11879702673) (lf 11879702673)) (node (lf 8191291231262545068174) (lf 5534653800828964536328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 134148203429908) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 9297933711458680799248) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 141298384551969) (lf 16711622825) (lf 16711622825)) (node (lf 65426780905495) (lf 107761266884616) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609606779068) (lf 7305649325995941199894) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 990895282853224588) (lf 6862900449926877265948) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105533) (lf 91270269943828) (lf 2105533) (lf 2105533)) (node (lf 138003407855819) (lf 76973061914636) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195163) (lf 1125991174495322138) (lf 3195163) (lf 3195163))) (node (node (lf 22542605918217) (lf 9150359766565317345310) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 1125990077601628196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925349) (lf 78072573542414) (lf 1925349) (lf 1925349)) (node (lf 3391821) (lf 1098968476817391652) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p34751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c4044808b011a241c4e1853d05da255c553c00f01e6054233ec61d073230aa259c7250e562aac3938aaf23a61c943958aab0cfa297425980310e4e2abc2fa838b070a319430f8a712392241c01d91dc8cfb12cc01887250bf217d42f7838b070a0dfc33e840307462a945cb815512ae03ec55351b980ca003a33ec4b3006217e42fa867d080528563938725155e0c8c2ce872b1556123c13c81b10e522ab438d838b142914f63938725155e0c8c2ce872b1556123c13c81b10e522ab438d838b0ca214f450ac6ab10b2216c39f87410f161d7c413817501ae177c0c5809b2346285233ec7270e4a2abc1d18aa50b2a1ca4556853d0ca20e943958aab096600c430f8a712392241c24781b10e360e2c1c4838506fe088c11081c703f62a4c33e831d04ca092c5b691b9011a270c07f8be1234646940c58a14954f05ec4e1419182121c9c3928aaf0e36179c1c583770b3a0c8c2ef836d0322068c50a44b38e4a1ca4556872b15561c9c55788b90bf217d42f78c650c3e18745388aa323b647648ea844d08ae01940358089011a241c4e181b104f2167419191cf0eba1cfc3c5817502ee474427385370a8a2a9c4ab84b3223e475a8edc7250e522ab42fa838b070a0bb48ed91dd82aa255a8eccb1f0e4a1ca45568aa50a7a1c9c55786510e361aac42f87430f56216c3a0875f0e562aac632861d1546187c53885f90bde0e241bf91d9239e115c12783a5037631a4104867d038e29728e7c06b0112241c0d891cea3b70bac1768a5d00ae255a8ecc27704f2297402a8906a3af17d41c5838502a94756392872b15561c9c55783a323a72a8c30e8c64a3a31c943948aad0e562aac3938aaf0e3617e42fa85ef07160dfc277817b0c9e270c35591cd02d2216c30f861d0e8229c4551875f08ae02244838279239f123c06d51cd8646167435586f510b2472e43a8872a39317e41c58389011203c28e3c3a1238b1f843d181c4a3871e843efc81f0fbd47063a3877aa37f1afc5f34bf9968208cc5fc51bd96861c948dd89c317c205a45cc51bb8bde0e2c1bf817ca3732db439285f907160e2459180ef019a241a87ac60921e946de257880b8002202c41d8734a36b435c40451b38bf217d400c8011080546c609e800100921cb43a5c8650e9546be28c880ca35b0a9c0e251ab8ad612b28d4c7250ba217f28d3c34f034946968bf8176a30f179c3929186a3470ddc2f381a4a343177c385887d1045467e13e81f3044146760da817aa33706d4194834b0719466613d824aa32f0e3c24985c5232646242fe84130a9e0eea8b7c72b22dd46562f385e907191936395864ca327167c2d083ba96fb2df45bd838ca323095c0f8518f8f9a0db28c4c493231217f28c6c2b10719462e1c783b8834306cc0d0518987e211fa8c3c47f0c3218ea8c2c6111d5d460e3a3882ea3031d0442d517f8bbe1e2c43a8824902321d4408482b8e8a20ac2ef487d90fe21f23bfc77f0edf219c3b74fed9fea15b47f6517d90ea1f0a8bdc5550d6945e6256917782ca45d6404878190aa1e028b9c5eb080545c618782c9052d45be24f864ca2db0c3c164829c96630a0c19681c7165f2cc4597838c98030c9c14d4bff97fe30041c6516b838e088a8b4c17705561e343e2c85d0f89459e305844c829b06dc0a6419f8366067a8b2c3a308052e0e5bf8b83071924d60d981b71269458e0b2915b045545861c8800ea2bf0af48aec25103f51fde3fb876ea2b71e0c41d87b6a2b31034878d0f10455455e2d384ee82a706dc0a95155869a0c428a9c1b3069e067a8a8c40f229f1ed4404514d903e21b28a5c8550eb145261c791478c1618128a2c4f709e6177a8a1c60b071e44f28a0c70d0c8144fe07b8e8aa27b185c302513b8e1a1a7a1eac39107a944e638686170c711c2e38e870aa26f1c7c2ce836d02ee1f3489ac8750f1544ce391864706da210c42287d0a2631c7c3918626a25f21d441f512d901221a642a8868a257182430243db80160f6a40bc87f102d44a641e880190fe2002406c39107b51ce6256880d0cba1ce442751278c4e1ec4419c8651065449615a8296a24703dc6ab477190761dc2890c5ef0bce03dc2c2511f8bf217bc00780150022115a88ec38906fe006c00c824e986f1cac39387250c2e1b6c1818c370c76094488d50f9a1f2104288dd11504591cc63988000a233095c1165117a1ee1e02880c06322011cf639e87baa22b1ee439bc0010e721cda61bc02f0c2e1c9c39286db06061b642ad81e30e560e241bb86390c761164128826908ea11ec61b9113882243c411651118306059405a877f0eaf219c3ab47f790ce201a3dac8550fed1cce3da81c10e661e723d1c73d0f45443e1c98019088e0eea886c79b0f61442e3ec8804a1bb000486e81c48efb05a40b181070efa44264328766a20f05a40b15105903e2032881c83b1015440600c800ea1ff05a408350fd81fa2e623cdc8650f351d3e432874ea1f7103c87cc0010fee43de42a8730a1eb1ca439382b50ce943ce875839ca1e31ee4877c81f0ff543b6218840ea1d71fcc3ecc8650fb143a639487250a2e1a5a873c06301ba0312872c0f70539438e079800ea1c3070c86fc00121bb1e6c432872ca1b705a403d50d980c6003a3f2c8670fc9435e42a87b4a1ab146425e47a590ce1e92869c48b04ee191a868c3d307f9) (ReplayFast.packedGroup 6 0x2b540798ad915aa0424035872b0e4a233c2f785e707160e241bb800f00c601943e191a313d2294c56e82bf032204ac57585bb0e8a05640ab8af11586161c36b82cf04d218ea3a2c7270e4a1cac57b83230b3a06b438d837f06ee05d43c487910e921d143c9887903261bc419e86b906222b0a15fc7270e4a1cac57b83230b3a06b438d85ef0bce0d0c15f81750f121e443a487450f2621e40c986f10b6e1ae42c38af0857f0d0c39287290e562bd4170872715ee0c8c2ce871b0bde179c0ac8af10b0e1ae461b86f1057e21c443f87c696a71c9c392872b15ee0c8c2ce838b2346294c084872915ea1c6c2f785e717c22db40ac818915e2161c35c8c370de2306c43882cf0e9206443e382e1057d2b76392872b0716468c529872715ee233c3948af50bea17bc2f3864f0ca2194c5728a9b09d22b7409c84bd059e0a3c2c38ac3186e055c5e34add8e4a1cac1c591a314a617e42f384b10a322bc423f815915ba2d4c5e8845d17992b662fa838b070a00440aa4ad587160e142fa8150959706b40ac85b722fe05d2563c82d0ef12ab6033800e95570c8c0bb4a3d947a309a552c389070a45aa3b0caa110451d0e3a18760954321fc3c94a9782921e2c0bb485390ce214a52ec6090ce928f651e8b1e92d31cac393872512d2297457b4a938c12077a542c03f163d29f639387250bf217d42018acd007a2c7a538c5270d2d1a1e3438aea94bb188454449698e561c944b44a3d87c631024edc72b0e4a25d45328acb00822c7a4b4c61d0c462a124abc10d0d0e2ee248fc65321f9230e8e181c28f7b1d1c3b2432180762c7a11fc18316cd063e0c787ed0e4a1c9c56d872b047e2b520c7c7250e4e2b6c3958ad5031e08fe8e88a7c831f43d40c781d50e4a230c3938adb18d23194372913d18e1063e394872515b2063c52e80170e4e2b6c54b81df0ca61824634418f94ba01ac0dd87250e522b643938adb0e562b5438d818f158e122c11f8a7d038e072c54b865318d20b9e39487270ce908fe139861f064208fc324912f0f79063e52e806b03761c943938adb0e562b54173803100aa247c0d88279091e036c3ae873f0f7a063c54b81c714fa187c190823e831f1c94173805712d2015448f872915b21c9c56d8653031d0b9e52e80170e4a1ca456c872715b617bc1c5837f05ce194c54b81c702f61dca3e6c0f7001d1dce2fc838b0712026404b806301dd0b9e52e801700d606ec394872515b21c9c56d85f90bea0e2c1c483850ee6247c07780630f86276c04b859d0646071c54b82e70f9a03e453847cd835a45a23e1c38b0bde0dfc0bd477394ba005c2f7838b06fe032c3b981c702f602623b9c7250bea0e2c1c28a9714e2063e39285ef07160dfc0c780f912ad063e394872515b21514173872715b60c743958ad5091e09e40d88a5d00d606ec38d85e707160ddc15587c30e7e1d743b987cd01ae05141b6809b0212063c0d38a3c94e305544b44a5d86fe0e24392872b15aa1c9c56d8c650c3e092c53e45378a6e1aaa4e1c39d238607024abc17b13b51e2e3c588750ee5241e3a1884291730e241bf88b903a6004412748b987120dfc00787ed038e017403e824a8fdb0e241bf82468e831aac1f6885f108a1fb229ec011001d12ce009800e83231cac39487270e4a1c6c2fa85ef155e2aac55684b31542122c2a0853d154a064453882730c3e192442087410fd622e44e183ec9173297403587251172255c2598aa10bf20e2c1c48031007a03c44834a5d8e4a1cac55584b31542122c3948aad0e4e2abc0c88a710c3e1c6c1398649107e1cfc3de8aa518e6194c5498321070a0dfc11f8a1583760aea0c8c7250e562aac3938aaf0322474a4e1c39709dd06463928729155a22e44ab82ed035e12cc55085410e562aac245911d142a023404489c3120e09e48e7875f0ec21d043a187750fa220a40c88146942b44743928729155a1c9c5578a150ca62a4c45c895705da1cac55584b31542150424585f90bde0e241bf8457049e0e5c0dd81c707da29743f8827704122a8e3a387ae942b1c943948aad1172255c1768aa50e562aac2598aa10a82122c3938aaf0e3617e42f78c730d56187442f8aa30e861fb488e83ed142a0e5c22b511d8e4a22e44ab84b3154200c401e91c9120d22e6392872b15561c9c5578aa523aa31cc30e8aa3239a14f445c85f50bde0e2c1c284ef09d2054488e80f5001e02048de51d5a39a2a9429e84b30e4a1ca45568727155e22e42fa85ef07120e141bf8653152613bc15d911d0c162a9c1db808104954736392872b15561c9c8ea8aae942b01ac392872b15561ca455684b315421504245871b05da1aac42d8741142a06bc3af89c3010a241c13c80da942b01ac392872b15561ca455684b3154215043938aaf0e36473450a861d120e02245514aa78bea0e2c1c28aa6954b1c943958aab0e4e2abc3948aad09662a84632861d1546187c538864f0a8222e42fa838b070a2a940358089011a020448389c3142a0bb44ab815502a203cc88f4aa58e4a2e4c2f7838b06fe2cf40bf89c30cfb05a45ec453d8e4a1cac5558729155a12cc3938aaf11722a94328853d0cfa44748eaca7123a3187c632467d8772181c634453d8e4a2a942f785f90e4a1c9c557872b155612cc550867d1546115c035844d00ca1ca455688b90bea0e2c1c28c650c3e)) (q (ReplayFast.packedGroup 6 0x42409581270d46036c5778a5502d213d40c945658e4e1c9462d838b0bf217d42f785e707120e140aa8b1f12ee010401e8a67124a088c55280f1039a1dcc2238c4b0b062f642b68af2887f1bbc1cb87250e4e27ac0d6864f0e522be403e871b071617e42fa85ef0bce0e143528155080225dc02682ed0a8a01ac4918adb0912166c62d86ab10b2216c43a885d0ffe209c21f85df17b210142b2858315e5248e48f87290e4e0e8c33946a58e4e1c943948af90d4a0bac1768a6700ae25da352c7270e4a1ca457c86a512ee15141f980310dde06b4327807d0e3617d42f38b9318b61aac07d885b10c22ba442e882d0746209c3bc8adb028e12242cd8109228a149c57746a587e600c437781ad123e193c39387250e522be403e871b00a6249413c848f18b6310449186a510b619cc42e83a30ebe2b6c03780da92471c9c39285f50bce19fc27c852515dd0b9e48f829f05cd1d0624585410e81247e30487ed8e4e1c943f68a890f231e445fa48738e4e1c942fa85ef09ce2ba45c98c270996316a3c8c23518c91bd65338a8515991b762ce8aab0dba1bd2343c687031d1cfe1c8801507e60eda377c60716e51b7643c8599905a1e42139c3f300bd01361bf8377009a0c441c885f90bde09cc2cc861b08a516662fc85ef0c0a181c22b42738d72193c13990f5123d09ce03e818f091217bc1bf838b02fa1c9c392871b12d225d44f589ab0b321bbc13988730e7e20fc324441b8c0e18121dcc3b913ce274c0ae89928773248c514815915810ebe1c8860483232cf45ec81691725013636e85ef06fe0e2c0be841b07221ca439387250bf2179c1c490f5048a0ebc36d85ff0c3619cc2c18453096212d40c883d9001e013407843af86fe0e2487a82450bde0e2c0be87250bce1614890800f075e063c1dc896912ea26aa1d7c5f90bde115c1d78b728dbb0dfc03e87270e4a0e2436e90f5048a276c4f48ac5149e29da4f4c37f071243d412285ef071605f403e87270e4a27a45798a83149f187c5fc49e986fe0e2412287270e4a0e141bb815b13d626ac35f8b4904662ffa4edc37f071209143938725165a2f9c5e1823315122a0c35f8a768dbb1c9c39286dc92030e8c22b4799872203d486a441b87120dfc20d90f504891d1e3a387988837106c2f7837f071605f403383910bf217bc1c5838908a6063c0c8896901e202e46278b4107ae10cc1f98c2a883717bc1bf838b02fa17e41c480ed120201a40c884150836233a0c8c18f12d206424bacbdd168205a45cb495787e60172491c15b02ae293a48fc38906fe093a480c38906fe092a474c30b0455233e39587250c710646392838906fe2d04125819111d201cc480419180de01c44d5407d8e561c942f7838b06fe01f40c8817d13d11d161f9805a8d0f25a45a0467d8962139a1dcc37f071209140c7896917f10afe30583b883232e4c03e867d167901f639387250e562bdc3948af500d61d144ba81af0a8a0bb40c88a9b00fa1f0c56c407d8e561c943a28975123e294c0878aeb0212064454d89db00fa233c2fa85ef0bce0e2c1bf8a650a5203dc0078063183603e45bc8183169906464ed87250e56247c529807d0e522bd43a2897505da1514035872715ee233c2fa85ef0bce0e2c1bf8a6512ae43d4343800f00c6248c0bd89e90b3a0c8c54b80fb15ca0afc084810f021a2bac0c8852909620a3c57886dd158605648df42bf8e4a1cac1bf85ef0716276c467874512ea01f453289570d0e003c0bd89e900ca193c48f8a5300d60afc0c882cf051e2e8c0ab8ac28d0f03cc07b8291179a1a1c0c8495793b61c94395891f14a61d144ba88cf12ae2b7400780f305222f1c5da4add8e4a1cac48f8a530bde0e2c1bf806300ca2db40bd8be1030627a45a98bb492af01f453289db0e4a1cac48f8a530e8a25d43938af7119e1ca457a85f50bde0e2c1bf865115ca13bc27480f7001e4404032817b13d22b745ec815702b22b0c578828f096206444ab8aea94cb1ca439282d10d31248e39587250bf20e2c1c483850062088c0778a650076248a5dcc8450f552a5e0d78a968d0f1c94394872b15ea17d42f38bb90a521a1a5b9c7290e4e13843394b5986da051c3e7877590ba1dd24edc389070a005c4ed491f95221c9439588cf16e6003c00c80170e8a25d43938af70e522bd42fa85ef070a0dfc5ac891e96e7179c1c5837701e6068a5acd0f507120e144edc011044600443a289da95b327a42ce80f915561e2c0a24ad58f9e0db2548c38b00c6468a03ec72b0e4a233c5b98ad921c61cac392838b07120ddc0318b5904d2468c5488a530146248c03f807d031e25a456a8c1895b31c94395874512ea2ec456c8b59119e2dcc007872715ee1ca457a85ef07160dfc5e68a9b0ca62f445cc80f9183705ec4f44bd18e8a2ec4392872b12ea2b645ac88cf16e6003c5e687290e4e17d42f786770cea181c07b84e6979b1cac39285e707160ddc1488191034604345294bc7821a06425b9c74507120e1400b80110432276e8d989da923f13bc15d8ae5123e2a6a5acc7270e4a1cac57b85ef0bce0dfc1bb806300ca2d6461b83110b0e2dcc56186bf15e12b665d887250e56179c1c583770136069c5298183178e2b56395872507120ddc04d825704d22a42438c72b0e4a17e48c3863e8f8f06bc0a480db0e931dd442e875e8e8b) (ReplayFast.packedGroup 6 0x1b123b0c0a7015a23ca3accc4118da13e462d47418bde179c2c3471b97b2312c37ac57108211bce362912d095d1a963dd86c50f9221ba351c6c10d7e0102343c727031e2acc35d8ab08cd7240c48d80ad11e1192605280a71409191e0c18025016a000487b87588acb06b407d82e90291150633586048a6f0a1407644f58b9a1492244c2cb053a0d3c098444f893216842fe443f8e46191a1c5c4a101d90c8607b84bc85d70c8c379412b82560bcc02b42e78a92172c24985fc85c3177c3b08196847f06c4037859b02ed08260d6831f00da05da0bfc001222e057a0bec0650845015e2a68150809b038410a805c80830104393872500ae013403188d10f8627ac11f800e80af05fc008801702f901060bf80410e4e1c941c4837f0412015c009824505ce2a245fd82331685015e2f785f902fe015c227804d00ce1c9c39288d1001e46ec4f5823f82fe0104393872511a217d42f784ef15d208fc07d8aa712ed08fe3938725008217d40bf85ef09de2ba45cc8b87099203dc5c740578e4e1c941c585ef07120dfc56d824b15121a1c039805684131c9c392838b0bf20e241bf80f1124a082412587250e4e2b6c54480710d0d08262fc817f0bde115a0bfcb930e4a1c9c1048ae9008231a40bf88d1099a1fb462d801b0f9908260bf87270e4a234410487ed0036003a104c0410bea17bc07b84e882ff1c9c39285ef009a018c1bf838b02fd064622983b482fb01043938725071617d42f7838506fe0aec0aa82e709de2a744bb8b9901fa2ba2026c04d0fd9013e1758208809b013c02087270e4a23441c585f90bea17bc1c4804d124a03bc0768013047e31a40be860b057e0edc274807f0f990136393872506fe17bc1c5804d05c205fe0bf819085c300c403e848f04f206c402783bd0e4e1c943948af900d6036c3b287d70fe20b84566854107d50b86027823f80820fcc634817d972608fc613404d85c2005c5c987270e4a01ac1908acd07160e142fa815512ee032c02085ef0f8627ac07d8ae909de05f402643218e4a1c9c1c583850bea05544bb80410e522be403e803d06422c8c11f8b0a85c31c94393838b070a17d40aa8977037601042f7837f02fe10fc4f580fb01f22ba454e84ef05c201b40378a8915b6071c1d186f485c30e5c39387250e522be403e838506ee2c14190803b159a299c1d18b310d0d013e17087250e4e17e41c4838b009e03bc4928b67163e033459e443f96522c2c0668b4c86d7111c032809085c31c9c39287c313d601ac2fc83890716013c07789250e522be403e85f5070a05544bb82e1072e0c842008acc864315142478279036200f406d83ed0eca1f5c3f842e18e4a1c9c1c583850bea05544bb80410bf217bc1ff84ef159a2ba401e80fb161505f602087270e4a0e141bf89eb01f603e45748a9d07460aec0e3809880af05f44f5404f85c20c8403e87270e4a1c6c1c585f90bea179c1c483fd009e191c2478485091224945708adb01da111c23f404f85c20104634832100621c9c392872915f20e141bf8843109221143eb87af009e25dc02b8a6705d608240dd8b9305760a9c54e404f8eee217c5808c410e4e1c943948af90e3617d42f382ed0a8a1aa40a3867f09fe0424027432180fa1c9c392827704f2299c02a892485c300c402087270e4a1ca457c807d0e362b34245854105c225dc6348b93047e0fb43f7882d108e191c869827914ce0144492423f80821c9c39285f50bde0e5c268823e85cf010439387250e522be42fa85ef070a0dfc15d84ef153a195457442e18e4e1c943948af90e360bb4566854100620b8408481af028e01f4245877b0fae20bc1c585e706ee0b9c2ef8321034a2952190cb6703162f62173c07d0e4e1c94566848b00621ca457c8541021206bc17681470ef61f5c3f883ed072e1c6c3bc882d10c21aac02085f50bde133c11f42e18e4e1c942f383770716069c52a8b671762060c5ec423f89de2ba20e6c847032720b43b1417b84f2123c06b404f8a5a2bba020c38b0bde0dfc0bd8040809b0c8453340418e4a1c9c1738a9d11a20e2c2fc85f507120e140c9804f02aa100c4bb8acd14fa28f44928b9310e62c7c02680ef008204f40318a671762088c07a81cd001d013e39387250e522be4027854505da00c40c989eb035a193c468871b0716179c1bb8b9310e61aac07d886115d220b43bc814702120b84008823f001e12d40d18bd915e6056452a423f8e4e1c94548806314aa08fc5ec42e18e4e1c940c8c19113d5013e01881930e4e1c944f581ad0c9e1ca457c807d0e360e2c2fc85f5070a25dc0a8804f07fa014c02b804d124a299c0358279091e0bac06d88730ec614644168aef10c214da027c38b070a17d4392872712ee0544018819305ce2a744f5891f0c9e1ca457c88d100fa1c6c2fc85ef159a122c2a0887301ea19cc25f804f14ce09dc17586ab10b6217c42e884510821eac324820911722a244b4823d15b62cf42268065223d013e5c987250e4e25dc468804f00a2003c4928bd9032201945488063020a312c52a8b670ece056405288650fe610420c9c7250e4e0b9c54e89eb035a193c3948af900fa1c6c1c585f5070a0e5c377843f159a122c2a08b9318b61594018874107da0d8c1b582e105d60bb43f487ef0fd62abc533897710fe20b442e805102a21e4c430875f124a))) (q (q (ReplayFast.packedGroup 6 0xa6a557c907087d25de305884c90971d644ba86170c1e212c6208c3d1f2215b44bb884510121ed420784312292410a4bbc4f1155e2acc07982cf124a098c09a8299061a25da570c49d01dd212e3ac884b10e60e444ba8617094a19fc5728aeb08b22b843fc9103108a3eac30284ab0c1613247c34aeb8c2e20341eb854922de14a4574c70f0c712b961c88617059e03cc30281f9039e0a62570c40d082210c42b691471f0d2b6e181822a92eb097c4abc20b03ed212e43983910c2e13c427e83d9101a0f7422c89571e9e181477a860b0ada3c9420884310992212a4abc4f1101a11ec23b845912ae25d42b68adb22252b7622583ba95b709444c94ad988620e72566c0cd00f12b2e27c84fd1dfd2b1624a828b0c992b0e21884cb07412b0620687d50c512ace4c98aaf89f213f47994aab88222a9e278845910192a962b683d707b211642788a7d8822453c42247598c1e185c3ac8a7d1fba08d45529043086228a440488451f212a9611a860f0c2e21fc8438f91108a20143cd8a97a35a3ada542c235086a28a454b4a7d8eb229f45428fcf1ed22a76218885c950b29f43ac8617046a2a144228a4f1f0d2a5e3ce81c494fb19fc3ac8617094a21fc54b8f690ada211440487b50822116440683d714fa0fc429485e10e1e170c54dc6e10db20c343804a978c2e21fc3ac8235150a21142558fab099a39ea548c7310002435c3cd8a8984560714181883a950b20244028a83a1ae1e6c4794a7d8c2e21fc07982cf05320a740fc832505ee0aea53bc3d7101211643da841094e3007c39b4a67a20a1e8252ac7530f71294e13281f6949f10c448f8a2908b21f6c1eb83dd073928f623d83d69453435c3da88270452103431482510fa927ae15e89db83f607e412881fd13b527a6128822893cf0f7422c83d693b71ccc11449d38dee1b7a4d5c4cb10b51d9e31e863904a21c0c114868d0ece1eda4b4c01d019a1cc43a880788eb3183c252867f09e213f44b487591e6630f4079916d059e07ec14c829d026a097c192897785f20e324b4c80d08b211dc23d89750ada10444bb896893270b3c0fd496992d23c124bbc235123525d677a896981e645b416781a50271255e181892581e60b3c14e4923803a331248fc2350862103448dc7f30ffa1e6c481c73d11e70704468c229117307f412881f690ff0e3c20d4875845e0782439c617072244aa435c82b1105219e30583ba90cb182c00d83ba90bf08ec21a862a909b006c0f04835906a183c80a8fbf20620e4430b884d0c0a182c80384311ef221762b691511089216e2558859a2160e8242bc4350819215631e86430c51213630b860f202a0e44278880d07b211641ee86050c12182c819900708621324206884ba1d60e6a41ac835206120ee14f829a906b183c80a8617106a20ea422c56d095d20ee1c886170c0a2114425883b046a12bc402879b0389212e7bc8e9d0ada0a9c20790330862181c80348458ff2440c257883b8ada3de241ac60f202a0e44302823509e213f43428f17101a116441a830304563de43dc856d21de104241ac0f305360a7c0e287a10f3e43bc41484110ab6129c36f865b0cda40ca411c907104520c62d08584905f06b48d24191871e064236ec1ad0db920b62c88aca903f06b489b45658a7e1592244c0f3091109ce00a8272903700544ab42eb8e3e0baa3ebc1ad15551aae39086aa8d531c843544175835a05d20b9c1ad02e505de0d681768e0f1c7438347098e3a1c22382c71d0e0903560d880d48d4f1c8435340db8362036a06bc1b101ad05260d78148828b06bc0a24147835e051a378c71f0de1191639186448f831f5c3e047ef905a206a3e4c82d0fdd1cee3e4873a8f0f1f243c3476d8f921db23aac7c90ea91e1640f87848ed7207c3b54753903e1d4a30ac85d0c29206642e8818905320ec426478390761e0a3b4c83b0ed1209e42a88348ea321543a8474d90ce1d32412c8651095185641886148bbf20bc2ef48239052177a410c8270bbd1f4e41285de8fa3208c2ef45c1904217021b6c7d306d91cb63e8836c80031cb4000473b8e760002397c72f0001210e1c79100832b06ac0ca40d9836203620cbc1ab032d2106394917a8a6f06e429b438b83720e2a1b5c01906d50c861ca832080af06dc02b42bf80360afa0bec39302f91ffe1939198809b004c026417b836205ea3fdc38f23251fc60d991a681e306e407840eb837203aa074c1b901d103be0dc80ee876f0e3c1db40ed837203b20bcc1b502f110961c98424834f06cc0d341a38366068a1dac38f07690eee1c783ba89730e5425c44b7872a12da3f6c72321a50ece1c783b287b30e441ec43d787220f5a25dc395097512f61ca84bc88430e4c2104429872610a20aac1b702a9053e0db814e82a306dc0a844238726108a213c393084d1c0639387008d6f1ca435b46b58e521ad2359c7290d651ac639486b0834b06cc0d247198e4a1c6237fc7270dfd1bf639386fc8df71c9c37d46f98e4e1be2095c1b702551f3e103836d0f9e1ea642e87a88fd71b8c36f47d58c86116431e47cb86da177c8c187d48f871f2c1b647bf86da1f5c3ea47bb88f620323d7c06301ba024a3d5c83d0f2721fc3df42d98d320b64538477ba29a1fea39ac73500011de606680b28ee71c9c392857f0db11d9e41d88568ecb20ec435476390de) (ReplayFast.packedGroup 6 0x12ea241c01f0e610a8615084830917183c7ee43b188620e8204cc73117c21ed488040958132000c04a42a185420e5430b860509062fd45f983b11f9e183421880f70916137c26d876108ca46bc1eb8f0507ba0fd45f0801f19c5122e2188bf317ea12ec414855b08ca103c1eb87f307ba1f6456c43b197e62fd43f5891b07560ec41d3848a92372fcc5fa80f7105312ec25c850721ed1fae2328b6c8ecf437c0e04761a1ee17f428884bc8eb30af4579465b86621c02241c75909060a8430b82350c1e196c821891b086228a420787db074212fc2c68a4f09e21d9a32dc60f0eb2185c2418235054221fc843891b16021d844ed87eb152e12fc75b91ad054e1e743cf90d7145220a411582290cb6197418182510d0a1b8c30e81f70dbe0bc411184b106f60a2c15d8a988fd700646d58eb7054e2a123b0c60f0c2e08d400a8761152e12fc2588eb7235a0a9c3ce879f21ae20a411587eb0cb92a5e11a83b5085628a43ce8a968ec3183c61e8c410c2e08d45da84bf09b23adc8d682a70f3a1e7c54290d7105236ac11582290cb6197418186850dc61b7c36d855b0af612d487b87110822210c07381a50ec238b25dad0fd225e12da580c617072a181411a867f074e276c639857b149e1524167852c949f03dc25c475989060a841ca86170c0a08d43ac860d12362ed41ee8a4f160200c460291af101a3c942838403093e18f41288229181329c43dc4c0588b211941e984110806156c2a784b6976b08d448d83d707b2116423284770a0e247c2088c27184a156c5da4a4f872a185c30287590c1a0f7452788cf101a141c2888b01184a33fc1fa90f7176b17f426f8c72960308d45a04a4f846a246c22c846508ee0f4c48f8411184e309467f855b07ee302425b4759872a185c30282350eb22c041eb83d908b2141c206841101ee10ac21a855b09760ec45274b018c2e30141d483f107de0e941d388cf01ee12ec2ad90f7081e313c21a8b3a949f13745278c4f1675293e2328617091646a439386d88eb31fcc3fe879b0e7a08ac114830304a207dc0fe81bf053e10be07b829a8543120c3ac82a10eb23fba150c60f0542185c11a907d149e415a150c60f05410c161eb8bb507b10a868a282a120fa1014217801507e60f5c23b85830b3e16841da42a1a28a0a8483e8617046a316462d842f07e60c141eb83d90a8e119423b85fd0b523b3436f91ad0606189e3ce90d7045510be11a8d1f13b60b3c7668f43235a007c86f430587e60f5c22c840d002a10ac1da42a18c2e08d43f987fd0f3620cc39e8b01045608a4217830304a20cec62b86df0dc607dc7d0862703fa0c1413881bf054244ca8a2c61710fe42c289bc3f307b144be2ad91218856103a61bc09104f60ccc1234c0d82ba02d2241c6110905302626f85fc980b185c22c83d30822156c61b448389063efa596c55b097612fc57fcb310741122e1eb8477076a0f5c26e84d908ca17f2241c759046a2cb4218860f0c222bfc6048c050c2e28a45a0879d0fb607140e083a10a76122c3dc87b121de20cc206840f0c52120c2d9858d10461fb2245c53b05c610c411a822b04520c5419d848b04da1fcc3e7840d081e0f942d9858d0f952bfe218911f181a08d4114822b0862185c5a083dd07ae0f6422c84650a0e10343f9883309162c040d48aff21ed303611a8229045610c4606861709162d043f99100a23f1ee488ec7df21de445e1ce910193ce1032596c6111659306660c84baa1fb0ed400284b8965b2cb461550f78aea15ec2fe4c4f870e0df40da81b9048e026261bc395096e0e9c3024c2b8c1e4052596cb2d0eb2313c1eb8c370f72184461590d30a320fcc78b8a7119e130de5968c4f07ae152430b88cf046a08ac114830304a218f4320916f093e1c3c1c385fd186e15d436f90d58b5231ce07b84ba989f1d6422c83d30b96119462787b921de10343088c2b21a610ac21a8c150a0e31ca627c4650b960f4c22c8617186e141c62790d38c22401a627c23504560c0c627840d082210ac21a855b0dc21c94639c6111822364c2fe801909ba0ed2627c2350fe620cc3088c11182a17f42ba84dd160212ec2158005076930de3ac8c2b8c22409a596c759080a2cb260dc4e10972306600283ba965b184440683d9204e3054608900708ee11ec8c4857509ba12da3acc75916592fee3ec839c97f312ac40488050f6a1f6420689e707352f9e8a884ae97c32cc41ce4bd1803e1cd25e6c411178f453c2564bc38c2e21fa41fc4ab003a202a3b3c2351236103422c89db057a1ae430b8a290f3a07040e281fd03ee094411487b1106618a4315864304ee121418e8767087e194c41f4bb588ee14a25d1c01d1bcd2e6626684aa94fb15b453e4b97a29e10425c7c80b09552e1e3aa87e089170cec3cd87d9106607140e0839d0c520c54171826d091644ca5bcc73d04512dce00a83f323152db61f783d696cf07fc0e04b53a20612aa3d5c7ab04b52d360118cba9693440c2574b438ab612ba41fc6f1239620fa5a0c431073a28a43ed4b318fb20002596c61110692ca615e829c9647156c2074b0b84ae08a2582c0dd00b92c06115862b0fd70c0c3f54af980364414877856d081e12b421584bf10cd2bde10781d895eb007439d4af3827a007c09087710e692bc600e873695df1cec3fe840c95cb1b8c3154ab3861a)) (q (ReplayFast.packedGroup 6 0x477c16c860f18d90b6639487250bea179c16c48cf84a20322438c8270c5101f603e861d00811dfe03380c88ee7060c01281650efe048a338c8cf10e2107c2ff91fb0ee618042fa85e7070a0dfc1bb831108da299407b842f0a5a12e4007867103ae0aea888c025222121c62ff91ff119e47ec2fa85e7084e002403384bd08da21c4902852c94cb1cac3928a6523f147fe90191ff0bfe233c23a8871240b29948ef5203a3fe47ec2f388cf082617d42968320a403287c5078115127147fe2ff91dc919f17fc46751fd80ca111c21251fb8bfe1dcc395872506fe0ddc18890e5059e47e68ef863aa3ef091c04751f584ca47328f5c389070a0dfc1bb8c75046a2ffa62ac01323d530c662a8431186147ce2fc85ef23160ecc00c8452a3e313c425751ef838e091a8f6c7270e4a1b6436d855b0606444a5d8cb1f17622bcc5c951eb841e07728f4c2a70385479e4078b98a3cb1f643d851e38bde179c25885809237246c20651e18fb20e7a8efc72b0e4a0e241bb826908ea18e260acc410c1e184c6368a65182947168e2839ca3bb1cac392846d0c711a96352822c8f6f1d943db4b4996921f728edc4c9095147665fa84a8825b04b40d147338e6608aa0e9c00503a60a6a8ebd1cb0fa54756483878ea3a710ac25f8864a3a315ac25751cf84661e6c0e051cd841e07da8e4c2f50d6946fe2cf8586a34f006c1db51a586b206925aecb5b16ba17f28c9c021005632f265fc0c9018630ee13f80f0985700840158cbe975f0a440ec4b79880617942944b4197622ebc1c64ad989fa2bca560c4fd095528a621883a1081e12fc2ad84ba90974454115476182d201ec12cc7510e61033e12c91a5019e0a84009801716f2185c1ca912b0c0a07443b084310c1e184442587b9223e1f7c84391011d6d212e2188229047635646458dc71b2613440fb82650742351457a87e08ec3367c67f823b086a08a456087b90ea6313c86980cd04ca387a067c611232610c430b91a50c1e1d8411d8229168228a488f87b90f622b043ed8c2b187630fc3a990ef10660e841328c4f081a103c314853b0b1a38b406782790b66208e411843e8ec3464c218825916f20a848d2884b15b21ee43ef90ef081e156c07b876095b30e5430b912b080a08a4116822f060603dc8c1842f21ca0ab432d83530e4a18dc8d38975071a2b6459d51a78cfe30ac8d782da95b317c42fd81b50372113404a484ba32610c430b884b158208bc56c484b84b22de41ca82a10c2e44ac30291a50cfe08b418180f7085e43940e782ad0cb607dc3888c2b05b6212c8d7519384b22de4803860f2086464c13291a6a32709641ca8405237e01ac07b9192a37f0a8412c8b79200e25d46138c25237e098c07b9183071a470e10682c103f146fe12c8b790542401c1ca86170c0a07dc0e58ad8a37b21d411551a78c2e11ec320863d235e0f5c3878711034645bc14680c6a34b1844128861704b20e541508605234a08bc11d8ad9002e07440fb8d9295b30a8412c83950c2e18143078ad91856310461e897503ee08340e791a695b30a841ca86170c0a2de456c81cf03ee434c6c9843101ee003c4258063235e384c78b91bb804a026256cc617072a10140ec8ad908f6119407b842f23060a64187800f05e201a44258975041e1934077863b0e4a466c1c680950be21132425c84b21a52b6631e8ad907ad212e2188c11182a1164232840d10521fcc25f884aa34b0a8430b825916f209448a383950c0a46940e781f721a640cc2188a290fb63a748d9c4d10741469612c8b790542094430b91a504562b042189007184a25d40fb820d184e469e07b917123060e32560c7b110661ee48778ac0a34b09648d1c303085d464e034800ea28f185c1ca912a96f3185c1ca914705412bae39a878302c12a5e0d180c8906b0cb413d838c84b3464c12c8835054219fc3078a9720fa415c10784311a3e2bac71f801d01312bae1328b7884b3464c12c465b8dc21b6c2d1865a84b320d412c82a10cfe183c54b907d20ae10c45758017223e36f48c6c23b04512bae0fc81f704c625d462d8c5920ae2bac11781d905de4632575c43104521ee4877840d08b20b3c5754bd597aa2f4c1c65193a2860a828c4c431135520d63088834a30f126c3264ea189923a8287ec435086236325fcd0fd0fb61ed4206845917f220328c1c2b1156545fe000884b8fb20ec241ac84b106945ee2a98150a2d70f8c66b5169857a0a5a8a6c5a708a5452624a83d6a28b008439d512f8f6a103a62bc2b505312de630b847b07ae203431e86410a9245bc24f870f08060a2c146852900260164094c129018d2b66145916e84b3183c12c8ad9109641f256cc25910a7184461547f596622b0a15bc2b715251a862ad84ac84b309441508259152e07dc105884b1c7e185c346c47b0d19189600b90d884b30944150825304b22de454b81f703f6082c106820f057a212c82b8c5918b6315c68f861710e610c48588625081a1164346c3d722de18f2312c4310c2e1fd43f988530fb220cc56c83b107ba0f941eb83d908ca13c4326863b0e061c44346838d0ca21a8418991330c49440626883b0a1fb0e6c1ee83d917f313c45fc4c4f847601e2602c4ab17eb0f745dac4f107b12de61508b018c162a661c8913c952f184441a9026950b10ac1dd491b96f21ff23b0c3a1097e) (q (ReplayFast.packedGroup 6 0x6459d5263861a1b6a930c2f705de07e292fc56f095d093602c805f094214da124c24906f6093292ec02908ba2bba92dc38106f20bbc12581d8a4b3017c02c8549094217f23a4c279091e10fa297c2ed0a8a051c3a480d88a5714bc2f1852aa4af0e541c883930b9611fc2f98524a4ab0e3c1c8919f8bf617dc1fe515385e2467a0d3c5d5034d43de07b90f7053a454c1a781a50a2a495287bc0f706aa43dc0d292558b9212f2929c56f095949460fd81f905320a741a6827d05ee0acc1c6524f8a9e151c1ec524d8b12161c2e2924b8a222032924c69f0d32143435b42418482090c1c652478956442e885839ea48b019c2378424a43b0e441e9921d234e169c15f5243901a18f431f8617154d45268b791490c9949061eb880d247f1524201523d8c36181291dc61908ea109216ac2d503f548e627d84aaa46f182c0ef523585e607e2919c3d7101a1524294523188060f62917c35d0baa0692916c5a30dfd45ce24c917308ad48ae264896aa453171c36a8718a44f15542a882be8ba31744912c3570e31488e31c92218c82487e140864ca43b0b9c2e582bf0a8e17f2433c01b0c16219c21391a70a9e17142cf84930bf9486e1eb880d089f170c22752198b9e469290bc56b179948562b68bcca3af475c378521383c20bdc0ee52118026085c0ee520f8026085c0ef520d8a8e14b2905c7870ff94826009820f2405481e13281faa40b169c2fe520383ba0cb40ef51ff8a4604d222ac32503c1114622a85ed08a12bde0098af6a3f71a6434f91f98a961ada8f9c3e3073947c617f8222a3db0bf409851eb827a01228bec56b22f9478e2e285cb097946be27c8a7ca33715fc25e5197851607da227c549089d45f6208914f095d111622283f10bf9459e17890e8a1ef0d5409785cf034d43d62e985d50c810aa68be82a8a1d30a0c193838c98f313441cf4c75895a31c63b6880e98db2e945868c65837206dc0098c6498d306cc0db91f898cb083c02c496b874224f688584ac91b306e40d981b712d62364052893c98b7173c0d04c4b8a8e30c62e585fc984f1c3434b4c158daa0a72562c63b0c822b140fb4bff8afe109a5ecc43108192ec603180dd00221ebc0488b9f8666467205dc639017618ea5c9c0670c36109a59ec2f50d6d2cc62a586b4963f151c258852895db0cb4193842f0a512b7e07a851b09712b5e17f86b695a7049c0a84aa78b9a2a9a568c0c71563173c097835503452a9e1ab86950e3101de0198076933f0cd437f45598ab20c040aa48fb933e01bc03988fa933f267c03888e0851b0a340784a738ab2153434e4a5b8a92155c09a4a5985660a5a52ac52310191e2e3c58144946f08ec6278a55045126562ac86b69283250452c80fb132927f619886050c2e1bfa4fac5a10b4e12ea4f6c09701220a140774835804a1d5c3b780b5154e048a020c041106920a6020882893b3010487b444f8082113a173c04105cd269e020919692e301048cd45fd808217f21c6c04107190496092805692872cc41cf48c387ba0f42412c23513b51e463518a4c85b305644e8404180820e4c16c87658c3218123a0ca6709591cae461839e8bdf083c0fc40418bde0104638472997a21c9e3b8811c8e37132442d46ef90fa1c22341c9d9146e055c558461d94e626840ab89f68bf347ec4d045f592f227f40ad89f48bdf305416c8a988bcf037402d43898c3a269a1c2c7b508190dfe00d81dc86ef007c8d8418f882211648f8880c82a72a9c254407d90d2435c11586230d85010662586b9182a0b64632804108b22034278871b0bce17bc215807d086a2cf400c83bb097e478c0a98c5b0e8212a440490d710d2063a0a9cc1507ae0fcc58f880d09e21ca42fa8389070a0dfc1bb90e9235e2e4c6368b4102a62ec409e868312e117be38d8c4b081e1ff439e87f90eca1c6c37745e78e36319462586b90bf217bc2f3837f06ee1134613843117b20c442c3830b15611c6e625857117b1010638d8c4b0ff21ff43b2873d0082316c2b586ef8e82063e63286c304561b943c890f518d101063fe873d0fe620946328c150e521c9c8748c6d031e1bbc4a18c690dca01043408ade831f3194625872b0e521c9c2fc85ef089a309c218818f0d022b5c56986bd0c3e08aa4a1cc1521d231b463282d90e521c9c3778c690dca0104340868915da19641e984bf23e5246e185822c8e830c2c5ec472593da296c08789428d472afc0ab89e48d0f08d454842d98d0e0b6462546878bfe1cac392863b04a218e422c82d90bf217bc343842b22ce1e4448d46878bfe1c94395863908b218ec12891ed0d462b4448d840d23d61ff439e822d0e821a1a568c6a30bfe1c94395863908b218ec12891ed05b20e241c2837f06ee30c45ff91eb15a208a430387b118f21e6c8d68b9e98631c942ff872b0c72116431d825117b22f762b8830b22251a8e2ff87250e5618e422c863b04a247b416c860b0e821a8c5688c3118ea444c2b88bdc98eb0c2c5ee4c318862309a568cc3118e91a8e2ff87250e5618e422c863b04a247b420687fd0e7a08b4638868786061a8c343474185b21d02343c727031e2b4435e8686a3f705644fb51f9859e04c23d7c0110f5d477e2b684aca3bb460441050f187ba0e7a620d0f1081d299621580968ce310ac04a42d98bfe477462085ff0e561c9431d86710bfe) (ReplayFast.packedGroup 6 0x198c549c2d115171c3434c91f92275298e16886990a960a5c87286db0dc2249433192490361297e186926306620a5a52bc447003247f42139245134e0eda518c2ef05b528b627c8b98945703fc1d04a11870e0df40da81b923ed282e1eb880d07ba13c492349bd937a3a442658fd293eb16945cf49ef81e6174c0d1836f06e20d541a782bb052d26f626484cd1d0926be11981c09333260491841b18b86149a03ac1ad036201d2272c2fb0cd21ada271c4e309ca17f24c0c3d9092620324b2c22b12c744340e24961a4ce0f424afd25f0ade45da4aec427092210a24acc0150769255611d84351881254e3fe841080ef01dc0814945856a19ea49dc01915b924b6223842292330d2c0f091671525245e1f8918a922b12444fa84bd189612ea489c4cb0959244630c8428857f0e3c15f490f861e0b348724909846643fc0e2879f8ed21e7a482c01121b123be2b588e1895a44b436148d585860abc14b47d7837206d41be85fb0be20e1c2268095048e06e40da801701211e5e61e861318211e3615a8a928f17132488591da8dfb183c5d546ef8dca1ce233ec1b90366030a1b4c5f7037217ec0db805900c200541fe4361837206cc101c46f018505d623684248283184c5e541198bee17a42fd85f116ba132c5b141179796183c5f140358bee06e40d981b50be206dc0029265006a238446a88ef022e03ec07c890f120a13bc334866f0c9e245448b82ed0a8a0c8c2ce81190cfa244c0ac81750f1a46043554119837206cc47781b711aa0e0c1be838706ea04cc488810f1681045e0dc81b3006a06dc46a81b511c22cec008801724ca00141c1837d070e0dd45848afd170a2df408b86ef0cfa05044878b750b2e14fc098836106d22ddc0dc81b311de06dc46a81b511c206a41ba815712121bf448c85bf032e007408c899905d2080c18d81450ebb1dd456a43698f2a1e5c89a877502ee0da40a246fd8d2a48a21b0c36106c61e2c0bb46ef837206cc47781b511c2244c0ac8b7682830e0c59d837d06ea0e1c00b8b7d00222c2401a9265170a1bbc0ff8b8303fa07dc1288203037206cc47781b711aa042c0a08005022e2bf40da88e1035219f448785970e62266486b831b037a05dc2cc836d067a089a377c1b9036623bc0db88d502160df41c1838706ea04645be4117837206cc47781b711aa04cc488810f16e900d659d8011006a2c2408b803b00660df41c18017070e0dd45be9265170a04660dc81b500022f843cd842b0eba070208bcb3b24ca00d40088b09000a06cc0da81b7125a24ec08c815912c21bbc2cb81168ddf2e140d981b712ba0e7c33e87e102661cec00f8b74822f2cec01a9265170a04640db81b3127606d4496815902ae25643778961002e1bf44a286cf022e258c43c85990fad25160db81b5125a06cc49d811902ae2564395c37d06ea0c4237ec38306fa17c40db864f09920aec5c689530afe195c37e89628ddf06dc4b081b3127606d449685e90be2161c35c86d50d9e25944b185bf06921f5c3778788823300d45bb41178d721b3c4b1811186461bc201ac11124ca2cec0db81b3127606d44968011002e001400181b90e56045c4ac8157161e2efc08c80350042007c04e8945178a2e845a8926b0261045e002801700221cac0db81b3127606d4496811712c205645878bbf02320014010801f178a31a45d041199332000407f91e0822f1cac0db81b3127606d44968981022e03fc4ae867d12be25544a28943023200d4586495587060e1c111411787060e1c0db8953051e045c5d28b0d044606dc4a281ff03f22e9a08bc1b712aa06cc49d811717e62666000879b037206d45f081c508561d7611780948e572c545f5872b0eba26045d4801f00021d2c02481fd03fe300c0fc82bd15e613c41ec8c2109fe0b446164981836e06d449681b3026604c433e895d01fe0a3c4a9475d836e06cc49d81b5125a25640ab8bc88e5706dc0d9893b036a24b44b081591791044659d8011002e499400281b3036e044458a813d00762ea40998c69162a04f45d485f7070606d42f88387180608643098999184203ec28c84e714c5044600180051676005c00889ef0e5604444de800500762cec0088b0d0eba009c6348b128ebb00ec13a82e901aa1d7c3d481eb040d044659d8003000a005c00889ef130203e407d839f0fc21e8c0e2831f0e5609d401d92650bee06cc2f889bd0216044401281131456282c50880d5145a13bc337828f0eba19f43278a31142e472c517859d0d7e1bc24c0c003000a2cec00b80110e5600ec4f78981135e31a41698b130c222c924c0c1b503662604586810b137b06e40da873b00022f843f0879b08560e7c04a80fd045e07124d7c1b5036626040db8131137a0434586472b93de0e0c0d981b5070e06dc39592691302266410c89af03e604c44de810d161a00cc00049af836a06cc4c081b9018226bc0518b07027a31a45a749ef870606e40d981b5070e06dc588813d00762e9409889ef1302266410c81f30182297c4d749ef836e06cc588813d174a04c401d838303720e1c07c89ef14ae282c10c81f301822a2c52fc0a316a927be0db81b302620e0c1c38c69051e086452f89ef02ae2efa935c1f3018149a63ec879b073e03f40e15267a3c21f8a088c1b3036e045c088893a8e5703ec07c872a8cfb17dc2f8867ca4cb))))) (q (q (q (ReplayFast.packedGroup 6 0xba418383b906c62924391848f067a0ce45098533149605243e380db01f21d7c50691810f521aac027864f142905261748275007606cc0da837d070e01ac03681690bea0524127877703762ee4027433d85d209d401d836d0b2a064c19e4363837206cc47a81a90c5a18bc51f80c7140a121c324833b15f61e42183c6c105d206e40d9815711ea09d401d831703521c7419f85950f7e0db40b488850326036c2ec8708840706cc1558157037223d436080d3035206d41be85f1060e080c1b182df05da0b945098a4b141a297c524848f0a660ee42cc867f0d26291c2dc8707110620ac435861f8cc61c022ccc5f707061ad2299c5f707061a4435a42038556055c0d988a301a606d4101833b06720cfc5028a1307720bac31985330abf17a41ba86df0e3114ce3868c6e85d707cc1c1837d0be20e1c37f87010d8e157a101c2ab02ae06e40d988f50406082613c820884070aac0ab830703660c5c06985f703521efc43d8203141a0bac5258ad70c9e198c43584d78de22932175c2ab02ae06cc1018a0d0d8206e447a81a9060e0c5c56a877506da064c2698a5f149216643df881510f60df42f882eb0e02193c3378a450b2e08fa101c1a90556055c183831715aa1dd436080f90406052211fc0fb029208fc26b803317c10bae155831702ae034c0d981b506fa0e1c4358a4d05d61bc4329861f141a47bc2fa44d3807a12340a4833d82d2036a183c1b30e46082652f8a48840706cc15581570bf60e1c10187230c9a2922101c2ab0366055c36081b911ea00cc39d880f007a28bc01880f9062e17dc0d481b50bf61efc56a836d102a1dd42cc8145047e1a0c10191651489080e11f81b9036617ec2f88597041205dc035896908ae114c5a5839700ce080c2698b8909f612ba155c6c1070606e40d981a9036a0df42f883871316239c19e830713ca1c0432785330cc619844dc89df062a0b9407e853f15fa16544cd8a5f13c209e456a87750f8a052415580310376088a2cac03b04ea1d740a445338be20df40da830713ca1bfc38081b313160cf444c86c10bf60e1c4f1864d13c214cc3638595062a26e433686048b2b06d40dc88e704f2151417687210c9e06a43df88630d55157e895821a8a6706d418389e50be20df437f85038c2e1b82183c1b3036a262c19e86c106320c1c4f182ed036a06e447381a90bf60e1c32689e104f2123c899430786321c7c0d981b513160cf40dc88e70d82034c2fb8383035217ec1c383070772193435a86b713c219fc32782790e0a220444291cb0f7e1bc41728595137219a44ef43078dc617a41ba83070e320d9e30b86de860f06cc0da898b0d82034c0db86910d1e270409b810d0e1a2eea069c5e906ea1ae42998719060e1a4434780d3061606cc0db85f106fa1ae437f81b9035206d42fd83871442242c55f89cb12b62ae454f871f0b3a0c8c29c85bb05be0d0c3268abb04f2123c3e540d38d7217a41ba87190cfe17c41be86ff036606a40db855f0ade15a41b3892b05b21c7c06981591266480450f85391042206428140d38e3e06cc0db8137037206a40da897f11be26ec4e4810d05be0d0c29c85031766207440b86eb23821f0c3e880d3028d0d9e0d981b50d4d0c1e29985f106fa1ae437f81b3036a0c1c1b386a782ba056c35f899086cf1ae42f483750e3219fc0dc81b5127e0d9c353893302b2237c2478487139a18b44e246a79256151417685f106fa1ae437f82d90e3e15a42af81b9035206d42fd83871056218432686a70dd21f2c49c815911be09e44e64939837206cc476827914450d9e2f8837d0d721bfc16c892b0bd20dd438c867f12720d9a49fc1b3036a28940ac89ce85b306cc0da82d8927306e40da893302b20d1c46f89ad091e18bc4e64933837206cc476848f090e288c3168a1a925706cc0da81b71256056449c436786ca0d8c1b385690abe06cc0d481b50bf60e1c2a2882b10c2211c32686a70dca1914511815913990c1e35c85e906ea14cc38c867f0be20df437f81b9036606a42fd8387036e193449983071442242c55f895b157a2aec38f832305da151413c848f127e1ef48e087bf03120614184c17b02d20512183c1b9036606a418383090d82055c5258a4d11ea2a4c5244933837206a40da81b7139627944f188e712662784183830915271c7c176854504f2123c3df893f90c6212435386e50c8921ae0ab859d14991b060d981b5036e24fc0ab89328d771c84176854523ba1aa2299c5f106fa1ae437f81b9036606d42fd838707721b0435d890b0a6609e45314533836a272c2f8837d0d721bfc55f859d064606cc51085bf06921c740d485fb070e14cc3df88850e1619fc4358a638c9a2aea435c1a9036e256c0dc890b0bee0e0c24787cb0a8a1ad455e4533836628842df8349036e256c0dc890b0e3a17dc1c181a905be0bb41728a9f157a2a5452f8abb091e1ad4272867f0d262adc3858ab90a6621aa52fc5fb070e19323c8c0d90e861cb2360c1b3036a1b0435e87908d7706cc0da86bb05b30b64513412585a2185c386913b0d32297c2a58a6322e20a64002800d01ee03cc0fd81f904be0bfc1c69195024a2a4c0dc8527225647c48a4805b07a618e2531c2d10c2e1c3452f869922760bec56e8a630db20c3c2e18a930cce18141c983950b0607ec2f8825f07192b7638682d10d32) (ReplayFast.packedGroup 6 0x59c11780968acf10ac1ee8be08acb184c716455f901612b218fc609063d062e0d7818a8a8706bc35d453f80ca295a29cc609123114ce305921c888b0fbc222452f90ce1092191c3230db90ba624882e881af09e406b450385e2496a272c0110bcd135e3038c1a82231674088421f8c12251210ec21f07020872269c0651259121e1798ad2887f170c58f43b98c362ffa1b6c0f318d1093e079824e86cb1544272436180ce0d820d3c35d034d0d8e2aa8ad686030c044ca4349871e489a146c4a305190d161a89228867f16b44cf433d8c16469a19cc55b09e212f218fc2b5224a0a64181800523790c7617e81508633125c0764309866a0c1e2d486fe85d7182415c81da85d317b42f98493076e0ed430384e885bf138425c800523150b663e487ac82d703cc14c40d7891e035c0e6816a8557162c2f0858884e3097c0fd424f85a60a6211fc27b04d108260d782e5231d080e138843e8327177c3de80d8831b148c1ec418b8a8a0bb45ac4189a1fe4424000417b80ca109a0b8c70d0dc105be28b84bc82db11d4488416b84f219120aec3950c0905662fd85f107260e3c226414980ce11d433e4145a22a08a206dc067037206cc01d40d385a207ea027d1d502e500ee12880c080672f5c2fb8383037206cc0d481b506fa17c40db80d3009e00cc0ae815b124e236c52f898d0e46123c01d80db0772140c19f86ff0e122644440887d0b1e0c648e587d10de2151432786b7131d036e01d81b5009e00cc0ae81b90366056c46d8a5f131a123c391889303520df42f880db0e92211c415858f0b1a26444c386ff0e021b1c2a040db836a06cc0db89270a7215144c48149131d00ee0da804f0066056c0ae81b311260df42f8803b06320c544c8897d0e0219b44fe403b8066013c0ae815b036606d42da83b90b66261431b897b067606dc49385b1131205244c782ed0372236c52f898d091e09e40d49132806706e40d985fb070e00cc476815914be013c49580db127e15140d481b3036a00cc4bf8591028a00ec1dc85b502d500ee2fd83870c9a06cc0198145009e24ac06d893f0a8a06d44bf8591035200ec0b5c82b108e288c49c843e8077013c0d98033113e034c2d885670b66287c50d863102d631bc386803a82d711b4624403b8bee17a41be85f10a4a14b407a86df007612ea06dc145036600cc02781b502d605b406d85b10b6a287c0a483b8828b06cc01985fb070e1c8c0a2416d836600cc0da897f009e24ac2fb83830a7e14e42a18a1d143e285c0a483b914be24e40b686b50d6e139434986611412283c16c831d01f20b941a2881e82db06cc0dc88ed036a25fc2fd85f100d601bc4808a1882d706cc0dc88ed0bf60e1c0acc48f0289036e02781b3036a00cc4bf8591035217ec1c3882b0fa6177c43c913510221ef48e080db028b193451140db809e06cc0da803312fe16440dc88ed1256034c2fb838304f2036c32786b681b706cc0dc88ed036a25fc1be85f10222289c38086610cc6287450482e50636134c11f4033837206d4027815911be297c4e6848f0366036c1dc871d006616dc49580d30bee0e0c0d4837d0be21c2444185030dfe0b642c7882b0a8a24fc35b864f1102472c44181a9036a163c378882b063a14fc4db8669138d036e0da804f02b217ec1c380db0c9a273206dc1b5009e056449580d30bee0e0c0d981b701b624fc2998149137604dc0868bbb0e1a1ad206dc1b9036a056446f848f04f21c8c2db892b0352151441181b506fa17c42c789d10dfe1b1c0da889506fa17c42c7858d13a2271c01dc5410e0100ce0dc81b5009e056446f88951256034c0d98365069206240c2834706860ee44d689bb0c5e14cc4e6893f091e14bc019803b0e6e265c3d382eb03e607c460e86330e1a157a027c04f0bf60e1c53181b7009e256c06d8abd0a8a0bb410181b5139606e448581b3144206a41be838704f2123c0b6814506360c7c0b5816f152a29d43e3803b23de29820b6c1b712b606e448581b3144206240c28347068614bc5468a9f006200ec8a98a60828b062c24782790f960db40b6817103262b1c0bd81830289062e13c818d0316061c1b68193158e0c2206dc203009e06dc4ad81b50372242c0d98a2101a617dc12780db05d20b7c1728a61153e2a5452f853315760ee424785bf15ae06dc4ad81b5139606cc51081a90c9e19a43318ab70d46165c29f91d68407013c2fd83870e46298a06dc04f0556093c06d81b712b606d44e581b9121606cc51080d30bee0e0c0d4836d231e2b1c8e5820914c200ec2b28ab704061ada104c04f0556093c06d81b91216034c52f8209091e2aea155c1b3144206d41a48343077214cc54f424f836a013c4e581b314420df42f8831b06462a5430f86a2841306dc4ad81b5139606cc51085f703520db48c78ac723962b5c1018ab70b2e14fc07d87cb030e0512101c64f0cc21a8c2ce86f081b706e4485827914be2aea027c0d3037206cc0d481b50d820aac0ab831711ea013c2eb85dd0bb614fc29c8545148a291c52580db02920ee4101824f04121efa127c5f703660ba417289f3141a19a456b42038bee0e0c0d9888510f61c1c33f86b30c9e198426b41498bee0e0c34786b481b706cc0da8339067e284c29983b8809f06cc1558157037223d418b86c101a60e0c0d481b506fa080c4f9803b04ea)) (q (ReplayFast.packedGroup 6 0x1e6c890858a88b7116c374c3431cf5116e22d87bf06863eaa22dccd7068700b4152c4fb0d4d08060798f3d1d8608043df90a285470f8c26586e9073d08064c88d18832b03cc6718023141e06547848e5b14363ba20cace8d09f6008c004813d143a116c50f8f6d17822ef426684ab100e20143a6876f2212047c090810503020d0c15e82a3054a030c0ca920701962a847af804304021f0a50fc4fb004626e42668ff8943b284c7b44a0f9d123c044c88fe8940b271c2f085e50bc62ec418e83a507f90c7606e800506391ce62c880f301ee1ce4502860713c6279c43dcd1f2132415c43d90ae940b1ce407980f710d627264f389c901ee3b3407b89ef940a42c24b0c4d1216d21ae4f78a0e8e7311642c880f30e72181c4f1840b12c221ac792496192c22894761496189f625848278a131f0d258601183e309962582205ca1d198e32f46528cc1196e2b0c218856d0fb61ed420547398e7211642c880f313de283c50f8a211cce008c79e8a270fc63bda513c023099a3bd4511c56d0abd28865108a23144b284c73d4a239d8628863df90a314263eaa50fccc5143b34545098cd6943715b450cc4cd0abd21ae0118a171cc639a44358e58942f132c506c73b0d811efe09e87be8fc715b487c47bf899a0a9c91c8c7102091ce622c859101e6285c30389e319c61efc77e8e5b09961ce23dfc4fb0f7e008c39c83e309960f447478e890fc610c43ec91f293c7001400480dd13c603042e981a306de0dcc123898893c7037400289e3092211342f583fd1419285e0798f051d1a26447fc4a158c263efa509c4fb14f9283e002800901ba03044f1860d074a2836272805d05fa09f4132821a863b139418e805c93c703740028009186e1eba39cc02307c62584309860f09f61ce22c8c0f70b22278c83e4a09931e01624f1c59101e603dc00485ff08ea47f421484250856278c82b89e710f2347a05dc0090bfe02ea4f1c00913c528164ef90ae90e321c43ed49fd846a27ce185884a93cf008c0168cc293bf0a9c48a49cd805a032c06e8d1f07c604f40224591939a181c2c889df2085278e06e89c70b92030a4efc59108ea277a05dc5c90b8e0324061921f0175278613f838c93bf270475b45918b2227324e3c009138d276e2ff870d244244e22c8c60708ea184c30789db1382401c2c8906093b73a742c88ed893a3032c04949cf899a05ec2ad84ad100a44243cd858b800a0024153858a939b11d44e5c5ff23fa18324e4c0f70c26183c7de85911fe5271e06e90e7018627161ac81a29383132c4cbc0090bfe17623dfc6130c1e3edc2c88fd48e733bec785859185a2481a196c0f71c7e265c19686071c3d0cb6704832d0b2238c43df8dd71bee38a4266856d1c5e1ce43728e330e4604942ef459181e6392c6ee84cd0b21265e07b8e3f1c1203cc4cb49bba25e1f6a4dcc56d1371265e39185df05a2265c4128e2e9373202c254499b85a2276a3b3c2350ecd0cb619686070bbe38244cd8e1e936f0b040fd499b81ee38fc4cd89ad9c5e08d44cf89da933703cc4cbcddd099616462c88dec865b03cc07b8005001217d42ef899b24c2265c15d8447065e0cb404b499b81ee177c2fa8005001217fc4cd89ad23fa111c0bd80970b8a16942c281250e4526b607980f7132d266e07b80f30bbe266c1938297133f0b443914941854e25024cdc5ff011a266c1b58285048d266e2fa89979c32388c6ea8e1d1bce26462668590811b46740468990932b467404389918b4a05ea4c7c14d02a2155c02e465f8cbe1b6a4c6c54709cd262e2f085eb0a4d262604780930b5e46724bfc5c5237d25f64f38bd892f744743d0495b8fbe44144a2cc05073d24fe3088e4c927311645e6493388620262496c429084a170c418492b811e2b8404b4927865a091a48cc2fb0d6d245611a90dc921710c45f04901836a06e404748ed85a22092473c601001d237e0168736913f1b0444ac02d0e75224e16881f4910715ac37748818dca1b0a43ec8270f39177e2ef8e2c90f710c443cc3e317c121ae218861e90cf098c0fd486386b61a6242cc46b2495208e0328443084a125c2eec091173e024a2ebc5d70bb920861a5881887ef0fdc1ec481f8a0e493c25c481d8852257461842c5858a47b40fc4819869a07ea40ac5e10bc613ba408c5ed0be613ba3e9c70d0db11f1e3f0839e8f8b17240d047bf9c620a9c6eb47bd85e605423c8c4b90f2212f23d4ca4f06421e462cf84ee8eef2d3c5838af316951dd612881f48ebf07f40fa475d878e1cda391ce2d0e13183c726470796de183c5af46dd81ee1b72382c93d073d1bc638686988dd715b420746e98fba440c91c46dd85a20a620b5c2cf02d51b1e37288e08d83203c3f084ab078a0e7a35dc3f507ad1ace07b82988d57167c2d384268d4f1cec40788448d4715b420846919c9a1844709468390b212a2337c06508c6110c212466988b22d0c214453d8c0214f2330c57f0772245421446498b3e17f2322c55b064118be015873a8c5b447c0f782288c3f15b487d44ed9016494a275c4ed0bd613aa2fac3970c19179e372862a8bbf184c70945dd9bb6134472145db846a1e848d645d9884a10a4215855b12d5175e26484cb1bc116d62ad858c8b3b11b42128599a43610a22cac46d14151646016858f89f62e3a2c6c42b084d162e08391ad0b13) (q (ReplayFast.packedGroup 6 0x3b443048e8a952b37043048d88952703cc732405d81ee01723e1cb8700f5017601f805d011b03cc7a1405d807e0234016805d0f8629d41538a8d81ee3b323e1c0f71b7e277c891413b82761f0a02ec0f700b929d611990dc80bb00fc4c8802d007e298c46f87a100b9298e01f808d1b7929860798ef294bf03dc0798d6a94af03dc82b4a4d8ba6068a524cd9f0c0e371a4c8d0b10c0e415a3e1c3dd00bd017600087d90e621d4400290af087a08f45f091f300f207041ee805d1a3d1ce607b8d7a8cd310f411e807a807f00fc39c80f30cd21f0c01f858e8e7300fc3e1808d01e61ce430387e59e9e35b443587e51de91ce60dd87388fcb0a9c26689088f9f1f3c30586071e111f3e77e86091e5119a63058f048b1f03cc79243ed9ac6182c6b3427584da1f3a01fca490f8600fc01683cb04ea0b66266858e84eb3aac103c60b1d1900fe524802d09f61f0c2ff8005037618344c882330e6e1cbc398873b21ba1e843f28751101e26bc91c866905c612fc29d83dd076a10ac03c848d04ea00fc30983ed05b2081a4c8ca49011a35644c88dc6949708ec86d4a498c0e18243e187398c1e287c39c905c948b08cc8d647c38f8621ac51fc4cb145f27bc50647c38bfe0024016873b101e13ec257855b085248e426587e70cd20e6408484750f863772515c4c9247106261538188944f10f457f49ef879e0f1c92349cd84ca2b12485c4cb09923b72476c4cb09923b5a44fc2870c9921267fb860b20b91a862ff800915fe1cec215880f0d42109a3f6ce090c16387a1e5c89f1ff10cce2669238865b1fb41038aa31091065648984af09f63c9205ac4cb0d8102362ff81950c16111c1e589ef013602341968332811b0654303860b13de00a42ff91fd08b2111c05a87370e5e1e843ab890b139a03cc04680cb0162060c7818e6511da3d124e6c0f3011a289c7a3490b9f4a3d9c73c88ed1f45065607b8195016a415a0cac0f71216065405a85ff216238fc76684d101e63d0c016800115fe1d2c21589cd0119242e05a8195216200a439d872f0fc21d5c2ff80091d9a134407983a11e863e842158183084a023422c890a944f032c0c180b08b1b17fc004816502be156c2c68a2a944b08840ec4a21805a3bea430c0f31e45065605a83bd0c12065407b8fef215e02ec11a87a10f7208a40e08b0b04a207f40fb90268fdf1fbc4304a0f8d5a1a5a4e7c60f216501760fe80cb00b9272611a87a10f7223ca403c7b90455110e3dc8b0a82f7056c08340bb80521cda05ac0f30886111c303860b017617fc05a8f05139e3d3a05ac5ff0176110c3058607088e183c507861302f60ef415180290ab613ec25789c9100e02d409289cf1f7d283e7fd89cf2189272600284430c160ef422382a3005217fc8fe845902f6156c25788070fca0f441ee8009076a1aac25285c50b09110e2218f25141e182405d84430c1e287c830905f099a48e48818bd1139233fa50fc613200d283e221905d0c26110c803860f08861ce2476c23523591ce683088ed1f9d02ee22184a50bfe002439c8a0f0c16387c33784750852109405d883113b628763079060941f1ce44f7c3bd0545272e14487048e731ce430584431d55242e06580b08e731ce432786130c1e272c73d8e9d1db2399c22c818305a2049448581fb1db61ecc4f1c25112351ce62218738913f182c82f40b5939640cc7d58459030602d243dc45901691ce676b86071d55110e44f8443138221ec079873890f721ec22149c985a217ba44fc4430996227a4cac0f31cd5208e06e808e8e7311d46f6444390d6208c30484a5072e13ac76b84c90886377423a8738888713ec25588071cf6042425283bd0bfe002404d81831216116421484250f8a110c3df8a430a561c34496490b805a13ec05a86131d3921f6014873a9047208c1de82a310f7132c0148a0c9047208c435c0f31ccd208e2ff882302f60ef415184fb0ab600a48db482388560ef415180f30f8700a45f0861300520f741f183c1078a26ac7338e7b000a060c39a87310e5e1dc48a580b5023e02c4678813b0196016a05ac7570ede02d2334c0090cd20f4205ac0b522be048a3dfc5ff24451e7e09d81048e7313244cb470583ee07ec17882228dd31324382459180b20f740fe89c2896b070443e8628866700140048425011a125c07789ed06f62652046c0050012024c04883330119102e15384cd08150cb68fe844702f61714002832c879700140048a10865b15cc25a88230bfa0fec4ac42a381ee0cb42c8819505460f2c303907d20e61ba475b80f31e66007c82187f521091ba667d8cab19a6342c341c56d086226ec56143cb81ee41f40798591054641cc6848eb707963cca22dca6723d10f2e1e58f90881704143cf91e88797007c50d9086854716440798a0510d6181c4f14195865a164407980f70e7228140ca89e70546181c43d42a381ee03cc4e4420193de3b320cac0f3065a164439c8a05032a181c10082a30796008c79283e30816242c734440b80460f8c26589428797329465b8cbd198e102c2b684cb08621fd41e58682854703cc303820108b61ba430382a306863e1a22dccaf005a13ec3038cff099626e43fa8cd884033cf468a8ec30546413a0cac0f3032a080422d8e67040203cc3df8ef50046286c7a747bf999232dc266856d095a202440287b52212) (ReplayFast.packedGroup 6 0x3b4604980970196059c058840702c13a4628b87ba88f3037400490e7018211e40d14e8b8ed204125fdc1f903ee0af45fd4e43805610b401f90af20fa390c735c9332131390e01f842d20fa00ac6258e3f03061cd43b8812309e238a6236880c9c4711e423385fc9c2b147423c880c92fb10c43ef90ef12fa0e72706c431237537fe2ce8ba095070f7455249bb8b9e030a467c4c9156120be467822c8d4326ec1d044c58ada13122ccc56d0e76131640787fd09832aac422442d885a1a842cc84c1098a282c22c882f15062e562b68b9712252a0e23d8dfe905f116490a8e7c898b166450b44c18b323852216ca83004a2ac454186a1004a166426584c1098a39f45ca856d03061cec398880f0f0221140b2816109e213dc18b83d907ba3084219842d105d2e1e28e847710192a0e01286a10b3200fc5418a231f25265e23d8e38925b032c0b380908d431a8449689970b3238e47068c1a932f265c2cc84cb1896377a496c6a1125a2e1c2cc8e0d89963b12496c6a1021212944964cc38aee274a4cbc46d132d1a863508599007e41d466185991c19385601f90849c1b265c01f84751c5d330e2cc803f15051a8601f9073007e16643508a8389963ae22ccc599099600fc541843115861f6c3da86eb17f23e42479c23511e52a0e7068cc315061664265901f00562ac2661ce0d1422330a706ca83007e41ca661ca83198638da0a9c1530811376e11e8cb69987330c2cc8d6b804a33262658ab0998700945418599007e1fd48394a83872e330c5de8a8299870e5c2ff8a05150532de21e81690f860e82541c59909962a0c4cb8475007e38b2541ca830b31110e39b84428cdb19b436d4c7190e20e82634c3350db50e6e218856d0dd61fcc3fc87d9220647641cd4c4b8bfe00241004c4988622fe261bc4311cde1bac42487fc97d710c45f54c31821224b22ccc599086230c45f58e7a986300fc75b4c21804a2f822ccc5991d852b961178ae4983711ec5054c0589e21eea4e5c7bb08f609949038a531806272c5684c038f7611ec132920714a62b4402a83d697ff1e0c0b24bfb84a220d25f5c6eb154a1fcc1ee8bfa979b212471b4bc1803e32725dec5ff001211b42ce8abb07ae0dd41c3836122de09a431e4bbb86a609a25d9c18322f12e1e0128ab0970b0e5c2ff8aba84030d841004abb801211b42ce85fb18ca4902558c73b151b203c3f089449507132c35049c188da2702350c0250d4116d61d085b50959284600487bb04ca481c23d8ab1019124b62ff800908da167440685fb0bd217dc49689db0a512816002800908da167421285f10bf6284422b4995846a2186012800115061cc2424c0250e75143628683d88b3300fc75b85ff00122e442ce43f78a1a0fda100d24508de16620cac0f710c100fe0ca82010c1600fc2c743ed81e6397a01fc19501ee03cc7a180f3032a3d34424803f040218240ca80f307da10c456187db0f6a1bac77a4849807e065435343ed9cc639a44ca83c11cb10656100860b032a295c0ca83ed109203dc5028431032a00b410081bb12a62a82502c195151921260ca8b848fdb03dc7604195840206ec55d884915762e1c08482010c1606ec01f83bd1f0e413c2b6819514262024881845908ba1ed43f6840f086a367c5028bd119fd2e1e100860b1d552aee27d802d0402182401f8abb121642844dc8fa8957700b41008609007e2aec5c38ba9901628aa5c3c4fb2312428a55dced7145620243da8e7b1d862ade2b690ec952703dc55b42a581ee2a4a100c201054a1f3e0798f4c854b0a9410083ed81ee42ba16ccf890c0e3ec2152c3ed005a0a9410083ed0f9e2c7c01682d91cf51f3e27d802d0f9e26e450bc4cb1da91f3e0168a171cf50fb601f90a1040300fc1de820101ee03cc55d8ab71cb63c04774856d0f9e1044207845d086210d415183ec8f9f1fcc3fc87d922062b0c3e78b83899a12b255dc20115762b4e07b8fee95772aec569856d09f608041de84af14fa202422e87b50546103c21a8d8a95a708047b44abb840200fc7f349df8862254e2688afe878310c4569420184020f043f2c0f701190f0610083c10c0e0ef40798ae112a615b419982a30fc9254e1008aba8667117443e895284030f04303833301ee00b4100433393be0f043038343005a00fc1de90a31d86133419981891705277e1e08607005a3eac4ef8e7a87830f045c3858e974f03cc7764ba581e63c82530c0f714c12e1e55d80f701e62b847a184310ada103c3f987d9158621aa570c0f31de92aee01f86a781e63cf21e0cabb078203dc4c884fb15c20f0401686a71f0d2b8657083c1970e00b41e04b87970e2e125d0c0f71f352e1e27d803f077a3b0c26589ab247210f45c1c80f10fa2e0a5c2c03f01ee42625c1c2a31b692df621587ae96bb44e44ed864b22dd2d6670a86071c192c7e82e8607217d2c3627d884495fb11743234ae1807e428c303904e95bb1e4c12d4ad79fee182485f4ad38ada454455fc4c923bd2aee327860c93df13244f743c18e761f843fe8431081a0f041ce4a638c12181c7b0403f81ee00fa02ecfd10c0e3ffa01fc03f00ba298c55d8fee94c700fc531802d01192ade0798f0294c7298c55b803f0e761f848578ecd087a46ca55ec23b04552aee3059056956f017401f8aa0954742dc3048ff0954342c43048fee953f)))) (q (q (ReplayFast.packedGroup 6 0x1a36882868c910b3b2c74c87ef805627ca354c59517d614146ff46898d52054c0dd83971d16281434446a982a63a2c30c868982a637fc4ca8a111bb1165673c86891ce216540a98009046a158422186a88d131a244e0815300123a2c4ca86a99cee08046e846899cf2165630c86171cee1654740468388de2032298c025030614c439a462d8d121b12282c39702a606ec28245958ad6087a2b0c235086218b404c4555804a060c5ff87348813186480f421f8862087c22c84090fe61fe43ec9103073a2fd4257421f87ae20341ee84f116920e720a9cbf102a616540a9821f154114c63b881228a0b1864502421f82a62fc42ca821e85db16ac4f6421f843e054c176800916fe1672176c3971575054e5f8888515622b943418c371cf600140468bcd08620e5c2658ac30fb61f743da910302a615844d584f113020f641de89990bd614c492785550aae113456789670d0a0bb428287ef0d5130de5f8888517d62b92341cbf1043e22145728ab101e639743418eea95cb1a9c558cab1186e2b9473d46318d3e18c44064e05804a35ae27e91b6986f2ac47614bcd98ca3ca2558cab10862132c5fc4ab19cc610b423d8bcc910b22145588bf10996312444280f31e0122164428e6f17e222146b58ab70ff2440c42284f10f7630dc6e94d6b9d1222165f884cb1892398c23d8d6b1c09087e10f87478c32023400686048e171c2c0cb87471109398e2658a0a843f087c5f88e7b09963124265842d141611ec6fc8cc9804e1cea1c2c0f31de1087e10f838517e22b946648ec29bff03cc7314cc9899621ec353421f97e20e146648f9d1bfe10c47b68e810ad6087c2074f6d811a2dea6ffcf9d00561fd2664c38517e23324572c431156e087e5fc87f3106612fc046800511da0ad410f8ae503c133260158cc91d852dee006913c954310145bd43859d1a37fc5508bf10996282c22c8f6508622b0c1c287da95432a846ffc0090b3a37fc1b0802716a92a865f884cb10f6282c23d8aa11c0939ae2b8840e97e32fc43f24c4b8c2242ca5f8c0f717e2312c004859d1bfe0d840128b629bff0024236861907ae159c2124c4b800a02346ff8c4b003e39aa6ffc02b1cd533860fc829103bd0c2633c83090ce91bde33c86750dee139a625cc59204e3ca468f4bf1821203dc5f88fe5086202646258dff003e300c6704f47805624ca794d209239a083c62a81f903be09ec1a9926107193c2600687649de710c488b4edda4c201025bdc00916f616747444abb8c322aea768c5ad08ad2fc60048bf10b3939a600f91ea9cb311ec1329243240d0ae615c81e09c2319ec33982fb166137fe781802b1f79312e78180251c0d167630c859c97f730241154bbd8dc6087a08ec0f31ddd023608e80f3007e02347994b759fba1824843487b8ada10c4350408d823a023443d89c181e6396243dc08d023a03cc5ba85ff001221ec046811d01e639a408e808d17d60a92046c11d15c203cc046439b8a461eea046c11d1e9a02341cd89c1023a3cf2221c0270885023607b811d01192ac60798e5a9543009c55849d181ee3cea43dc59d1cc5062e390818a90c3148c34d47398996282c22c8b948737132c1cd468d89e2497a2cac4cb0b29191e88a9118885b132c546411d81ee10b476680f71de603dc08e842d215d11e607b8dfa823b047421680f7154211e4015873122961cdc3dc873b0fc224cc2168005001213441d0839f085610f41ee83d708b2191c12b8b0b0b1a02cc11789d10e71191e1ee83d7085a38fc23790988b1b095c323447981ee047421681091de621842c68479205210c443d8cef0d1a13445ec86a108b220341eb854907ea3ddc2b8902f15471efc4ed85cd0a511a362168ef310c23a6c2c6caa30b1a10b43468e3e954710b408e858d1396381a43dc01f12651636216802510f61cc439789332376452c3c08fa30866060c6df8bfb0396163243dc025023a10b489f8f670306212439789330fc22a8c268839f07ba0f641eb84f110f52e162c68dbe90c33bcc08e842d072e21847de8bbd20392186779811d085a17fc4308b8521311a362ff897504ca1a32430c00917e216747f244799f7a1824815411d823a193c0dd85f4823b10b44308c4b01ee04740158933215d047621680f7215e10b407b811d10c2312c6ff8e11080a06ec1cb81090bfe10c44be80990f7220dc00f847900d608f4228824914223a6c815816904562684181830b02f240bc2d289d288f317fc5088cef1b2208d4114822b0c560944181830b0dc611e481787110db538467088e411d1725f44e44dff885a03dc7d04c4b81ee3b725e9c13d1d162f42430cf09085a047407b909901ee312c71f411d9e120474706802517a61cc43c0914b0e6e1ee40c180f7085a46ec2198dbf0b1a08bc4308b0b20511636215800500123b4208ec0250e6e1ee407b842d1bfe163408e909b1c87095c618c235045104765e98f0901ee17fc004811d1c860794323845907ae10941ee842b1841163607b842d0b1a426c4ca901c8b1b3c2407b8c30823b00945e9872f0ede1cc43c087370f42000442487e103063c240e1829f0b1a0c0c14b82bd023a048c5fa92689bff3c2407b842d18623b025e9cf0901ee10b42ff800917a637fc21680f71e1238347d14f0981ee3bce2168edd807e41f2468c8d1135d2f665ec90eb0761) (ReplayFast.packedGroup 6 0xdf41c38246a3b706e40d991d984ca03028ebc22b23ab156c181803290f3008c43c51cb862200ca5f4cbe90c262fb20c7d10521de063a8e0c283044146f61a88310a3770fcc11051b385fa015a0a7c553029d46a62d384e8a34f17b4200434986921ad28cec27103f60d641c64285856a182433c40618c16006c10a828500c1465621986a0a31f44fc0a8518980363d1c87481e0a3030c8463985470b9614b286ac2d104e11bee37d87010aea43528bbc52d0f2145d607b91710dba0d9415a91f9149d45c635a8b310aa212e28b3c25f03ee0a2c92151658656457e37d922d1efe1bfa8a9c63b08ee1c628a8c2f90d6544fe2a68553097144be34c902b225b152c48c50d18a924342891c5470b5217f2890c0650b0d3e361a9834d05392e7e2d58b9e8e7340bc7c6873920e140be40190830ae23e3a401c56d0ad63e623e0c45f04b61f0440149e186a62782229c60b03b9021e24e80870b5e114a7f6c56d02c114e615a8538850b0a140ee4f838b5613a27bfc4df0975255e12e895698eb133463a90fe85ab098c16a4f77859e07e2723c0f715e62f4415e876905320a7c7d94dfb9bf638d42b88e469eeb3dd47bb856d0ade41527bbd05b0ae241327bacf8b1f0a15ac7c14f659eea3dbc7b3856b1ec93dd67f685710ade3f927a3c01b246d15862b0902f1eee15c480e45618ac215bc2b58f748ac315847bf46ab8d563d1a88bc2ad05861aca886c5a10b0d442e15a860903b543b607b851b05a604e286cc2fb0d3140ae168869e94634394518842ea0173a84802900b099a3a52750d02b1d423a6a815c4d1099640aa3fdc7fb0b09409629585290a920f5a526c0c1149a03127ffc1d9000a0a6229cc53905353fa63a581ff24d201227e9c35305020e32574c47715d13ece09e81049f63143c0aa81309f37309c59e913a9edb138425c4f478a8e20723e9c6170fa53ca62cf85470b8617f2770cee123153c26219840e9de725748d484289de30bbc17a86749dc30eec22784ba9d1317142fe4e81a3160edc2a392049cfb111c1db4e778ade15523bcd14b0ef1398e15e81f09cb313242da45d988ea17622f3c43d0bcd265e00b89969c670e4c91e46618c361982191c71f0645383e242820285bf181c16f4745802a1d12337c6190cdd2c160088b049c1b18446d84dff872243626fcc0dd00c61eec23d80c321ce173c4e24dd39cb2294c6e8c28b229132c60258704986f0a0c19a824a97ff115c2114bf19ba6004c6474beb9d0e004c6554bc78ed2040a378c361178d197e2ff820108da1c3489c8641050209a41b88353069a492432f86f0978f019c2ce4a1388ba284a5bfc60f1f892d4e86f8b66969301942ce4ae587261d92567c01303bd16d640787e10b6927ae11a89ea87b70f6c4884aad87262ab2100c06704012ad62648b52948703cc7974157956a27740ab8a429587009c6f44a9d8c1e3722517c60f1f59271e14f8908863b0034046913d063906be0d681af020527063078f1a932f077c0f0820d04811f3e2b587ce927b15ac2188c408f9f24f41d84747979a34b223cc6111d790c7623c831d0e8e1f3c4e08e771d0239d427d856b17ce10c473e47cf8e8e0c744cb886b09f600b43e78ecb153a3b824cbc31d08f23ada3e7c80b24bd0c762658a2f0f9e132c07984791dde3e643a38f8d242e15ac22c89130d422014407910308661f644248bd11af20e7c6fb8cd3138e0f742f1831c8f9f28fc079874708f2265c2658913100a1f641d09103101e202400280090f9e212439d8bd100562b0c688907b203638cc5ca843304ca11648738db2958710ac86b87810616441c0b1822b00fa059c11780971b5926364c5898c932f15bc2b6907a8f9f132c797887b1e691ce62b7907a8a0b0ad43c681e1042e090418782cd2249120e0c1895e88f31f3c046800d0eca11e40a98ec51cc610b4424899688f30034046876508f21ce4262848302a61cec424802b1962377c6018e9e88f311e473b8e63085a11ec2824479801a023489e8478898313241c2447982a639f423c8fb2890715b400f84830e761ed440784c09577128420147cf82a61f3a546c675241e2a32558c02512712aae8ba9106954317a42fb8529133120d60c18834951b154435a4121803e04f40904a8388663652505cf790c223eb2502c01d0b3127f62f8858493db060c0b249958ada2f1c3754385870a282a4b3c4c9151925162198bf8927315ac499c73b236e1ff455548f3886608cc6204885899225123f6ca830d111bbe2d584e68dd31cf426246a98ade1ba2344c4c922162afa2b0c56d204911e62658e63070b15ac49c41e7846a07040f3822882a71d1c07b8152854b0a9c377415381e611e42b0838502a60234006913d054a407479d909f005627f2152c4790ac20e141528e63085a11ec006808d227a03cc39e8689109218bc70746899e263d046f58595861644622b0c38517d6054c49980f30ac200ac81345618ac23c5223cc2a502a628442ca842d08f203dc71a80f3132a27422cac1530e7a1e8c47944798fc21ff47794385811a3c2407b8595070a3e6c706847902a628442b08f768b2b0e14152842d1cc6116423d84cb17b214164248df8870b298415284cb18920e12152c0f7011a00343448505054a3a6c7a387650fd91416282808d0d521a242ca8beb02a6003411a913d1109)) (q (ReplayFast.packedGroup 6 0x9160dc81b5038e0254516802b16222ccc219880704892c464fb91db13ee28b400f802d162231946e98b16962306e40da81c7012a28b400f8b1516062c44219823304892c5600189f7037206dc02d8dd3233d27f60dc81b5038e02541c1837d070e0dd459f8e8b165d27de516802516d228b4012801f160e00ac5ab8c6516aa00b45af8e8b16c123ee00f8025160d234e2b890fa87ff15c42aa414186fa0dd41ff408b80ce48ea01dc141145a17a40dc81b50be200ec4698b35012a022c890822f136208ac6048b1491a723ec8f540d381a6234a4eac1b9036606d44fb897900de23aa494c0ad223523ee01d814102922d6c51680250e62435c115823b185100ee01d91ea848b28b40d981b7045625344fb8b4f0f71034e0da81b7125201bc4a6403b828200ec0698b65145a036e012911a81a7094401d80db0282034c1228b6487ff0c444fe4245945a00940ba81d481a7094406d8141048a095c4ea814101b628b42368245004a05d439b87b9045608cc11d8c430c1e0ffc0698bfc87ff17dc2fd8c6507fe47bc47d49d5945a009439b87b90456201e11d8c16848b2d9401dc141037206cc033803b06c2019c0dc81b3045a1ee439b91d91489036e0a08a2d048a201c59389d5166e00b48f580db223527561b091ea900f28b42f481b9036a17c404a808b224208bc0e38a69100e0d845fd8b06900f17a404585f1224229a45168b41162e27544034245945a00940a081b9036a2cec04a8175845e212a0a0c303006605042f485f12242161c0ba8067083e0c0c4fe842f0066156c516824506162d1c5b88aeb02d22e72122c29f145a2cac5a88025048a2efc15a8b7717be254c21e8bda848b0df41c381bb046609140e281d50f3a094453c4a45945a00ac0168c06828305040bacbc9061630ba0a0c303036a27f421781b9070e291418189fd21ca05045b782d10bd217c401985871712045c30c817497130c0c0d980330ab628b40dc830b173a2d1c0b48aeb23b22dc2575c02503062baa5b7cbc5061630720a0c30313fa050421781b9036a0e1c522c095148a249a0a0ca2d00560c0c01989fd06da0004884837503c628c42f485f10b0e10bc14f814117ca2e745a390ff097e293c28b8613188d050630c842508da0c2c0a049fd806617a44fe4b6b8e7639625a7c10b0e6d1de63bc87309683237c4034b258c0e2b92550c233045129a60088a69136129e686b8228934b01c44d24a6982b22402522c0170101189e52282330c4d28ce1ee82be945b0db41c1837d070e0dd45a049d586da29c45d5404798d6011a4d9cfe9000126c60dc81b5002202424d4c0270c8d26762658afe921b132c6ed4797921a30421b6c0f306da1e5c4d98c10921b07fc5f9466b8e6a1e0c88341d5837206cc0da81d50cd62434534806d1361243605180a7146502060dc81b51202020404840fd933a24a407e89a491f706e40da88fb13aa24340368a78930b18648f548fd838e02521d6c3ad097523e60ff90e091c7183c63048dd8c6e1b6246cc01d236d0e261c489a88faf10cc4a941cb8396071c1c181b9070e06dc8f5913d000e0774110925500b51e5e0d981b723f11bf66288b8b12a6308a0eac1b90366075437e879700e623ac05688f88f2f06e40d981b511ba02b446d46fd836606d403880a500de25e20eac1d500de26120eac1b9036a23f403988e2838f1e5c0e381cb824a47aa0e3c1c70f2e0df41c391db00c6092a0e3d1dd0f2e31941b686fd0722071c0e5913d23e1072e3058aa0838f071c37e839123ba0df41c380f70396092c46c8017085e003c0ea87d691b31e5c0fc81f704a2477463285f70bf617c4181828f23d63d1c43984ef248231cc22c855b22262d848888bce839703dc37e839123ba07240e59204838f1e5c37e836d23ba06ec1178c6d169e2eb400e88d9222a08bc114822b04a20c0c0fb81c7085d23662fb85e90a52203439d873708b21ff43dc91d68dfb1e5c1b688d90dfa2eda46cd1dd0f2e0db461685f70bd214b42fd847f18ca2e2446c860f1649236646c860f17352366900813d14e22f443dc910311b22bcc5b78b63057a28b418f8b6aa40313ec27f8c6097132c5c5af8c45171230e409e84fd11b130b68ee85f70be21e5c1b685e90a5a293c1909201185a13bc30580f7072a48163eb800e985b03dc1ca91dd0c120ad414d8c2d0c0948061be8387002e092a3ebc00b0fad31ae3a6872e9367184463547d7936618123cbc7d70f2d47e61698130a3ef10ac62051efa3c23092616c6d723d526ce2f4837d0be20e1c30b824b2242022a49bc115023624da4c2c1b3036a26cc05189848faf0df41c3824b0fae018c8fb47d7a3ba0df41c3824b23d630b458087d6985b47ac8ee8c2d03962a62631c7b30f4a07c2616c375047e47ac54c91dd06fa0e1c1258017036e06e402c800923de47ac11785f70bf617fc30581d51332100c326829905360f5c31d830308b21a5461691590862318a616cc2d019e30a28f7d1eb06fa0e1c1258391045e302c30b91ef00c6110c5b051f7837206cc23d80c2a3e317a42f88581011547be8ee837d070e1814125860b0fad47b60038604a3af475c20851eb8bd217c42c3808a8e5700845a94159870e0df4040824a81171cac01940818102022c8f58159001e0c7462c51eb8102056404587cca3c32c741f18c3ca3bb) (q (ReplayFast.packedGroup 6 0xcc09f85f706da17a42968a2d036617c40db85830282311461c8bcb186613f44dc856d12de042c5234141827e28b4900802d0e6a440c25588e2822b28b409f85f706da17a4019852d022a12dc08d814117c6314c1a18c608283183c08dc0331879045609f85f706da17a4019852d0be2293c2c14033806a0e3c2f485f1022a182c302811b0066056443284170281056609f8035022a046c019836d0c160e3c30285e90be210fc406841d02832a642c3411b822a00d4305837506fa2a6418841158bd20db42fb813f02b214a40db803503721d1451683830bf60e1c1ba814103520b6c10c86170f7609a4326863d08b2045408d8797161e2c1c2c68b12823728b40d981b70e4904561c38383043228b40c381d50396046c08a893483ab07943cb8b12839728b40d981b7128e04344f84187945a06cc0db8187145a06cc0db8936835317a41b685f7027e056429485f1035200cc7148582835304fc2f4836d0bee0564294880d036e00d40dc8745070e1c1431b8383044607e41ec8141071e0df42f882930c2e0ebc43f83a90e02003c36c841f0b0505660ac8985006a0e3c1c1837d0352106c15d41a982b20df41ba81ca82b300d40db81b90e8a04fc1b6838306fa17c41c3837502b231cc27082bb0d660b6c30b83af0e0a0e9c38088dd07ad056607b8035027e17dc1c1837d02b217fc36b86cd05360aec27086b50ce505662bf855b01ee00d40db81b90e8a04fc1c7836d07060df41c383750446181443f82bb085e1acc18186d5057a0b6c0fb815909620e9c1ec415984a217ec51684b909e21efc4e5845922262f3c3b98b60827f00d42fb838306fa07540d480f7027e145c1908f6d02b20aec21786d5100d056601a851701ee0c842fc83ad0c16006c0e3815903b904fe0ea861703aa06a401a85f707060df41c38125027e0d8443f821b05763e6c2588be906d209121d6c57f06c106a60ea8035071e0db42fb85e90bf60eb430d913d0e1a21fc0d487be875b07542f485f10b060d8601a838f06fa17c489e87d30c0e1c020eac37d06ea472c01a838f03aa17a42f887650b0d09160da81b718ce2c745c88797128107561be8375239600d430586070bd20e0c1be85f106ea161415d81cb862210ba0d4cf9b08da149a0c9c0050759056601a8383070e145c8dd83d8827f00d4305838f0c0a18640e5411996762d9409f8169172100d65eb8c25032617c42fd803508ae0194534815903aa0d840d4842b17c20f74397876f0e62452c57f8901000a28b412281191696060c1eb83b908b200f4058411987ba28b409e83b9030604621dcc3dd145a2ed408f4119897e064c1b08035023212ec20983d6848b00d42158193184a05642fd85f108ae019453481d506c206a457f84bf0e5e1dbc4808005145a2c2458384cb030604fc58d80fb023e13c425c4101827a2f443b4810083ab30f45eb8a2d005a00d4612842b17c230943988781006a10ac8f08aff097e075462c84cb172107562fd85f707fa07540c98035145a12ec2ad8419082615fc33e8c6f16ca0c2c4f641d5837206dc002805a835323ec51641938bf617c42268034830f280c0868950806b00d4612413f945a009439a878309dd034e0398162807706e40da88fc806b00ec1c3837d006a01ac5168bd70306092c122403b8076034c516838306fa0e1c1ba813f16a2019c1b08b9307722f2c2ad8bd5010313ec040413f806a00ec0698a2d037206cc0d481b5070e0dd40db81d500ce2bec37e877711b6235c5a5826902d22394498898713ae26d409f813d030e10dc21d826f0325236e2fb85f109cd235e516836d0bee17a40d981b5036e2d2c0b48931130e043408789bf13ba0b44294477782322d2a37ec61b06da15fc21086fd0afe11b409291808dfb11b42ef41d58076034c1dc81d501162d8a0eac0d30076186c212846d01a628b40ea84fb01162d7a2fcd02b05a230520eac0d30076186c213855b006a28b40dc81b301022d7c25791b71012007c52290d701822c5c632825115422fb2040c02d236d00d659d80d30076186c0328081136210942fb85fb080600d423691e081a706e40da80d303aa23f459541d581a607542198bce83ab034c51681b9036607540e385f9048a042c39d87310ffa435c5e7840d08b22f6c37e80c6848b09144ea45f9836a06dc2fc892e83ab28b40698b51004a1cec39887fd21ae071c5e7840d08b22f6c0ea86fd847627a22fcc1b9036e253403688d689df060c0af91d515d509160dc81b3036a09144c1806d11e109160dc81b3036a01cc03888da81a7034c12284ef038e06d42fc8b8b189a05a421e823b134117e639b87b90e761ff41b681b9036606d42198f09081a156c2b685f908b200cc119823b06062fdc62e911b0642182415a831f04a213c40f082bd03aa031c009877689df071c12280d30bee17c427789fd0bee17c427781b9036a2e2c62886fd02d213444d288e493fb1cec3fe84331e12156c2b68c73171a254c62f49f784662a42403c6b70d2d09160dc81b5038e025459d40d3945a06e40da802b005a007c4fb81c7012a034c122880716662cdc5818c6513f9201e18181b3036a10cc30e8a2d003e00b4119823b1622201c5904b11945a00ac60b480798ca300c5f640d3837206d40e38095145a007c01581b716722c646058c6517de08cc4ea810b01a5) (ReplayFast.packedGroup 6 0x2bee15e853095a31a6c33382988327181c27083b30326462a08fc771023d29a66358044948f17fc2124a45835a06ac7f641cb80ca072a519c0f3026a156434d446588ee1192516c00306d90a0630b91390c820a045dd4a0384ae318c88c49fd8a4638a24f8c27103511dee207877b1101279e2e185869257098c562835703f51b368e1916d0d57460c31bc975035110a607b803287730e4c8dc4335872a44f20e9c2db041606a20e8c3730592088208bc703238609441ad81d3060618dc132863304be06a4414830d064e2bdc0e882d1052623ec16781f3154e1c6425e910b022e076440685e10bc6000c00b83b9066907460e9835b2386097c0d483270c6620a457b8329061a099431b830304a21c0c35981d103c218043058299001217dc046892b08523dd4355880d09e21b348348da512aa4152366c08d0d8a1bcc436819514e233f2355cf7513f907468e181d304be20a41ad81a9064e3ffc319800703a2181219ac9f1045a1ee43ef83350d9a1a9219ad1050fbe0cd435589e71db50cd67c58e27066a41524f3c9131f4e370c4f3866a93e31ce4352908a92ff388471280cf1c350cd657e845d1e5646bc79141d386b6470c12f81a90562074c8c1829703e627c412083351405074e1ad91c304be06a4158863304ca18dc0b5829705360b440f98aa713e2002438c880d048217842f185c70772074a366cf750d571aac366856f0ada02ec71e46cd817637ea355c6ab12fe0e7c63c86cc93fb3e042f4904a83a73d1c21781d30536480c00685f7011a1ce44fe4a038c66099431b842f0e1a460c492870f052e1b7c00685f7204a07cc2ad913d101a3d1c04689fd9b363a9c7c08f1f0bf238624f8c005175d1dde4068b6d0eed02fe2e489f10b0a0aac03380bf0b4210924f8c5c9234927a6017866a882b000c1da841507ad129e1e884a70821278628b818693bb148c169869b0ab247fa3c8c5170f2127662e28491036527562e5843e937f01941be49b5869607840ef82f103c926c63058bcc934f154461349a5888e022a4cbc61b10fd261e8c785530f7a4542134c36f06f609a236ac43d047618aa214c5ff084a10a48c385a10c720d1438986d50b09213600d860b109a077414f81fd1f6639a425f8a32930b12ec25c85730a1206ca146c47b100e0a34921464b8e1a185c89c92230c96461a10cc3d707b2124410c4981a34a04e24bfd16b1f2125be3078f5092a318f44948638929f10f411e91c4830f061c25e494d8afe12ea336c5ff051e19b24a5c321082631ca4a3d0f721d91c9e39387348bab0d742ea494185160bc40d4470b8e1a185c31d40ad8b7e02b43854485890a383c894845e926f0c3c3708357053924d61f983d6926309fc076492f8c0e3062494c35b0e31242e1b9871892031374639485988da2db426e84d910b206ca0e6c749039a1922019c03318ad23f617f81a881f723f44a580fb14d523f607f80f9129d19f633e8d7304763daa2eac5d5034523ee168834491c7169c24c81b28c93123c32448dd91b63f7c11d8d8491b708d41198dac91af144c25e48d183f609c4930829d10530c941a681a8903b07840ef8295103320640f2480788f62b443dd4453803607dc0fc8f4708a60d4c22747978f7e0eea3bbd10f075a134a0e5c619088e072a3b7c6e10ac11c962e686388947128c31c459b8c26337a18dc5cb0b9a1902104cf111e3613e478a4177863603e42cd8177170244d410447078c264202232c4650365051611981448dfb3a3c11d8d4e850f0a1c31e46d98f721e140b146d79d5a242c76746cd899239e235ac2331b291aae7cf8fa50ad63ed233ec233046a35fa330c3570d2d192613c80d88c8b0be40a645fd8fc21e8c3ed90d70bf708cc46845f982d22baa08cc1330272154c08c45f7807e18122f8c5c90b9e0c822f4c30b0d49084e1088213035105c630b81708b3b172c1db8491087d163625c897f097914fe27084e28a7311748be44e389c612e2299c493093e44e2297c5770365141614e829910420c940d444ef8f3214640c34033806614e2271c0331dc1113e0198edc888b00cc4f0443f80663a0220fc033224510660198fd2882700cc35543b980663bca1d7c03310390eb60198f28875300cc8c4438d806646721c3c0330a090e0e019899686ff00cc711437d806619821bac03316910db6019859c86d700cc27143698066486a1b0c0330a7d0906019824085cf00cc92c42c78066113a122c03324a10866019853283cb00cc87441d5806611120e5c0330a5d01060198040838f00cc41441b9806627620dbc03305cd06d601989a6836700cc2fe41a980660e320c3c033101a17144c084b9103e19220b6c6650aa20c0435b82c7026905262b58be682830b4c14e413f80ce05b208dc0330b3e139c28b89811d12203208cc2f302a9045e305837e80771cec3fe8929082100d61818162806704fc01981170076052401a4115802a2ab201ac03b006a06d40dc836b023100ee09f8033022a00ec215811b0e0e28b4019813f10921ff40a08c53188a056622e840c828328b4012803317ae21243fe85e9027e17dc1b6852d0c1e30cc30f840f0c8a30e208dc0350032018c0e38900822b00cc09f8117006a0504516811b005a1cd43b4813f022a138425f81c70c1e2d1463b80351736062487f8bfd053e25da0a0c115097e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac92783b50322022404380fa8b1705ec004858b195e0fcc89b83d709e211641b68c0a8b1721ac205823514e21e843dc8b67038208a445c8e9c88173b5407b817b0cae102c5f78fa304e63362205c65701e605ec3038a6b08163d541398cc6881700241b6817b0c0e195c535860b14de0e941f98d171a5e15b45e084cd081613143a08cf303fa1db43d1884914a6162c5a54a6f82f6181c32b8a6b07b20f5c2788459147a29bc1398b991a2e15b453b4a6fa15239442b68a6d804a43e2535c65701ee03cc0bd8607216e3d1469082a707e60f5c22c8bcb213628f4720802503061cbc39890dd14ea2bbc3ab8781045e2e1232bc0f7215e05ec30390bf01e60a9c2668bd31e9909ce89b84f104e519561448a4c8ca729ac3298a7f0cae2a1a329c6550ca62a02535ca6f14da194453542a58ad60a92601c7eb101a0f5c1f88aa294cf299c0158c0294cf299c6f280211921299e0138025180d1e7e0128f1684e713341538b9914ce20140fe91090f3e09ca608c02b004e37aa605cec314fa39ea533d1e914ce2e62604c4470b152f06266856d144607ac22d450d87e214320d0cc5b0342174c4064861978237b2180c2fd246904de2918b8710c20e6c34f83010e2a04da603c01d1975300e012801f19292ffe1f98aa497fb15b40c74bfb88960ed240bc0251c01140640b850097ef15bc5c146958bfe190418d869520492fce1eb880d0a922fcc812853315452fce2f28aa28dd31ba448d4bef811a0b625f6ca3d08f62d7202ec05d0c1241925f4c02b17c9116e22d8b8297cb10d430f4be38ab604fa5cbcb9717052f7e37488e897b715b45c14bd7899a2f4a5eac4cd054e08d48d687410f421e743b590d7020e056c115440ba3d21e8488284cd081612ac0898736979f002406e8b3f14cb0d3c060482f885626520bdcbd5011a03dc82b8eab1f0e03cc7928005001220bc827856d02f6387c0128aeb0bf2187c0b38a651b3d05ee0bd829117aa02340798f25007e410c0028a1108f61eec51e9007137615240158abb00aa03745e781d91b3e08cc7e7482f811a00fc5e5904282f702347c380f720ae3aac0798f25105e0c0c14b829f17ae401c015873b0e6a203c3b48bdb099a05ec5c14bdba0be2c7c30489151f9d2f5e4178303052e0a7c04680f31e4a00fc82181f903fa073c7e781c30f421cdc0128bd697ab02340798f25007e410c5ea802b004a401c5ebca111c3d2f561178bcf811a20bc7c3830b20c603dc82b80f31e4a00fc82185ff00121cec39b87fd0f720db482782290ada09443518d6b08b245048304a57906a1cba417c08d105e295a5e6c56d222120be0468f87011a00fc821800906da413c0798f250ada13143c3873d13da059470f818108f620ba5e5c00906d926ee004880d137627125e4c57303652f1633a867b0aa247225dfcfb1027104b61aa812c977709ec13f8988976f0a6c4da829893ab005489b83f314d227541eb4a6985d22db252dc60905a6063414c85230d36296c15686b68ccf199c8964a03803e29a20e9c027140503f617881d281f703ec07e49dd81e627725dac2d1225d2ebe0108fe8870f18241c342bf802a0afa3a0c4cd0e8107461b881d0975b470c8ba43a98c160ea201bc48d006d24be270892e936300544d845f7801a17da574c61715d12eae24990d0973b006473e4b6f80262f3204fc32b013d27662d089d889df03d427748e38a9e238a0a0c0f302810e1e00b838694d304f45344b03800a002406480c316062dbc61d498b8d3e1a644c58b270b9e152c0d94b0380122c0c65f4b9b801209940644b938c1e40325c8d13d1d492e3621a856b21f52e2e111821d05e207ea5b8cb7119c52d2e5a58233046a351a251c3e3039911f623484a308f92e065c0805a946f10f451b4b89892a19025b2c549094206ca392c5cb0e4911f6061847d16c92e060d9854d01da03ac14482e696ef38e471084331a8d1bf637e8233046a356a5b8c2351a4d2dbe24e83b6841308245b7901909f640b25b7c4fd09fe404a5b4c1b909792d9623481b28fe317243f84b638dbe171c36d4b61869a01025afc23b15990afe1fd82bf0aa6016a58dc0f70ffa1cf43f9879b046a2a2236ec6dd05a22c6a5adc70d237914b62e1852d0bd6161a5abc39105a618c430244a78e761f9c3fe84a70d812d5615782b303512d460088dfe969f186c2bf8420969734f411d8e0a96931f7c8828884968f15bc55592528db323a418586d88e831d048d64b458352090410a81d8968310c49154b338bca18645994b3f80c6037452648e791ce078259dc2fd02992cde16788d09593008c39b49c581862714062496d8012000c29fc6070a7d24867308b371cd904de0d28136807b2b244b6803d12412ce60fd821a966f13e4732471d8b0a10822dcc5b90e392cd630990428e3b1c748d04b3388e2488a056c34701591b3e6db82351b0d027e367922c806f00dc137809f01b12cbe07a82cf16572c6c14c4b278bca17cc2934b2188ce0fbc1ea4b1d8d662c6e58490e4963315e42f285e10642172c5ff4b1789c212ea230c46116d92c5662b91c905092c26192882104e22c221bec06706f92c4e25e84bb1623144426e81b2961f10c4879840e854b133415249f5812227d40494b09a4c206a220ac0090972144425d881f082a15cc583c3ef03652c0e24984a10185) (ReplayFast.packedGroup 6 0x11dc6da82a10e3106fe3058d8b1b8a08d41cb8a4918621ec43cd91ad1ab102ce6e2860b1b1608d401f802704ae2c2c3d987b10eae1e943cd8b671916184c6d583f307ae116405980cb103607f40f8842d037d1b062ad865f86161552253cd6d0cbe129c6c9465f8bfe08046a281e3004a1cdc3088dc90d82197c6e546c18f7217fc1008d4504ae246c6be44a78bfe08046a2846d0eee0d844068d6d057a13c42988d7c87a31c7c39086588787089c85081bd1c920f44842802908ba2c7c1e1873b0e4e42bc1ccc4a707321b02393c227214206f472483d1210a117401490f90ab61d2c818803f097a13c47d4876b04a207ec15e85310e4d1dae3978757181a446a3a5c3d10ed50f8e01f873722361e842fd43d1837a392443583e307a240c40de8e4906c21ddc15e8f4d14ae3ea21f1cfa907a240c43bb8f4d04a207ec15e8227214206f47248ad7007e14c40c18735152213c43c18225030e0f8c0b243d1844e42840de8e49007e3ea439d872f04ae446c181829d057a20d47a684c507a117ee181883b03850f8e2b690ae8787089c85081bd24ba39220decad70eda40c44bd87a10f7206f42fd8dc4837b06f41e18d27044e428458f8879210a20b404c801f1e9906f61e18d2713d642140118b1f07c61db4818803f1daa2b5c3bb8f4d02020004548874b037a39a24f5c76d206200fc76a83c31a4e2b5c58f882d1e9a007c000874b02020d8454882bd037a2bcc5fa8e688203007c21590dd17a60404117839902ce280c4f4c0cb012920b63b6882c92f70f0c693876d206229c439343c38eda40c411390a115ae2c7c01f8601120a37142198799210a23443ef90ef0e6e0e741e1840c91a31e843dc85fa8f3310cc3a0911d03fa1ee40fb825115411db611390a1163e00fc300876d004200bc6939085120a3714219911d0f311db601f86010eda349c4828dc50e6e1e663dc87a115ae26bc0f48aa08edb184c8428ad7163e089c85081ff007e1cec40787fd1daa1cd400080990ee21e6c5d781c307ba0e6414f83d907ae0a642788459057a1044090855b1e9a1e6425590ae8e8310cc4bd89ae87a313bc85742278eda2b5c58f803f0bfe089c81883d11b8a1d04724820100ce42140178ed514ea0a7c14d8303132242bc4a58fa90ab627a23a0cad70466110a1e8c3d11a4e00fc032853c844f0f44693803f044e371436fc0110771089e11386df0e4f1ddc7a646df8bfe009401686de844f2b5c119803f00021cc453a879b21ae0a7c4d781fd03ee0944113830305350f4656b874111a239241e880651b8a3ea44f590310eee0d847a682bd03061c9c09e8ed493d708cc5a9442d853e0af414c43d191a239241e890851daa1db458f89eb085a42ba4f5c741007e13bc0c38fa91e9a13c407d49918bfe245626585b487a31d043b687e10fce2c7c01f85ff07a123463a0876d0fc21f9c58f803f0bfe0804033908507a30f8c1ce839f085612fc212845907a213c425c8a17215d1db62ff88d11c920804842876d0bfe23447248201210a1ddc44a8f4c91a31cec435c025004e3d34416d0310eef0b3c1b0476d8c2640c23b5c61321091d062ff801d00461b7e724820121091a4e0bc85a51efd0bd607b84b90d6619dc17a869322e1199e30082a3849e0b4c15146578e621cec3da86558fc228a22c5c4fd0e351416468829880ef1db40b480770e7511c61b986548427084c0fb446b811e024411791f68817051445c89ae879717fc54d43a785a20d86138803f0a0a498414c42ed88da459a151c70d227644f43338698840f10d4525417d95660a6416081a882f70a7436f829b06620bbc0d4412b807e00140048447221e2e74095817d0e7e493c1f7846f08d60bb40d9412b807e0d8420e8776823f008c0178cdc810f136c28484b6807f00fc043817b0c1603cc782403f810e00fc103817a807f021c0bd860b007e3da2089c82d020502361f8850707b100fe01f817b0c16021c569403f807e00241b6803f011a007c043817b0c163f9c5ff8ce2811b021c0bd86070c1602341e58a1b1fcd03ee0c1813d023e2f4201fc08702f6182c01f8fdc810f05ec303803f010e04ac07980f702263e4c75c8f35211a41fc01284cd01f61cdc0008a230f4244246049074823b1b94500411381ee021c0bd8607007e421c75b8f9117aa41f207dc087007e236c15390dd010e00fc46d91ad0f4244143b582a7099a03ec5cc810502260472095c08702f6181c305803f210e3adc07b82a31f2241f407dc2a717aa13344848dac811311c40d94087810e02240bd86071f5639ec57084cd04e60a9c5e98cd681130224043c40b01ee05ec046823517963b344c887e5054e46b448a87a114e200ac68f902707e6021c89b408980120db4205858b17aa03cc0bd86071e9e102c2c58bd502f6181c07d8089101a44dc22c812b003e1f8c851412b88b2346423d856d14da328207dc40b0b162f5411a80f701e605ec30384430056392c39b90a30f4228f423d8bdf16ce0fcc6018d34811313c4205858b17aa05ec303808915e627ac81940898816162c5ea817b01ee001453480f30c0e02241d283f307e20e9c1e98cf515461e5c55388248113102c2c58bd502f6181c04683d708b202240438aa51a3102268108a3d0ada29b45ac4087881608d40bd80f7000a29a4079882505a20a44095830500b6)) (q (ReplayFast.packedGroup 6 0x28b43cb89290e3218f41b9916e80af015c7a1405d9c52015c236805d1e4603641eb405d885600d4236861907ae27f428f83750932036482c905b1b3a3e1411d830b00b9015e02b806d80da216420a836c80db00d4236861900da109421080650af215cc1eb8e290a92145c1d2849f12a101b60368e28815702ac911406d88da0f5c28882c711c631ca02ec22b0f6220cc911892910a9015e01a846d0de2015c02e806d122201941eb8e2901b23e1470e905b1b3a060c185823b04561ee43c2815f02d23aa206cc1d50b9a2cca055c9290e3218f41b99186813b126c22b406d88da0da402ec057006a11b430c86f1084a1084032855b00ba3e1470e905b1b3a060c185823b22c501762368619084200d42128e290b861c742d1859f0b4a17b408490250de21f140328a2d126a1fec3cb886501d6181c347824900ba349464d8cd51912348c0c1823b0239017671f824900ba060c7d38d7b1f4a19f406686e511fd017604e805d11e228d44c18a3b147201b43288dc0813b27ec4ff8a0111d619440668dc080bb18843118a4111ee2944053921f140d015e01a846d0c321bc485d8e4100ae10842ad865f1f45015e236861920b2118491183d71c5217340ea4035979611b430c839306ea0f5c71483dd09e2015c895805d0142027401a86fd01561ee43ef9105073a10ac21e84211686355a01ac0d9099618641c9912b0c0a193c1ee8179046a02ac3dc87b10f0a1f7c3cd839d038a10ac21e829f01fe10846bd855b006a0a6a0bcca951ece10f411d81690f85036630c8393225613c41ee839f0fb61f7486b9103015608ec11a84ab1b1102ae4cb85490c3208ac114830304a218f424f8cc3074902861ba8bcb08da25341d18b4e813b0e4c30c80570eda181202ec46d07ae0e4c02b86190c0a0dd48958249132e193c71485490d721bc40bc803107ea488c1d2922f0aee274c2108303085616bc04e8dc500ba0b647568e210466436c0b4875112f2268c0558730813b250411587b90f621d4c419862b0c52367c627807b04f2123c08888770e86036439b809d014227e20bcc46d07ae0e4c02b86190c0a2d741ba912b0492265c714854909e21bc420191730bda127c5a7842102f218f431c855b068a1b241289219089e41646ce8f851d5208ec1c4444f889e33fc2978a631bea35dc00e81448a5f09248db801d1a7e37545a5838982d20e2430e444f9c42236468043a58366115c2e1842080af11b41eb8e290a921864719805708c20e9491184210e1e14ba02bc46d07ae38a42a48bcb00ae25348ab8b4e80af11b4719844f037638a4278837500ae15f436b905d10b642ba2bec3d707ba15f44b0883f131e26ac1ce8ed7156a1f724c7cf8702d23aaa4b0cd9f1356356241fc3d707ba20fc11d8eab0f871f0c1ce483f9356417c5cc823b00f61d54407457d9b7a415c1ce87db0ea215f454f8a4b1f4915f67668fa109a208ec65b40579c6611b41eb8e290a9213c41ee83750c321bc421584210ab615f42bb81b307ea14cc2948057107e10f482b8cff087a236470f483f931e1b5c41f839f0fba440c25490ae907f416441f8e208daf1b5c4b09059099a41924b0c4cb12c1263e6808d210f1634ba227c60d1c6508fe227823e92f707fc7e74725a38a08d41198dbe87470f5c1d18724928308ec11a8d828e4b0f5c24c85a708ad0f6e23686190e4a171c1ed4931a39e1ec2143d199050e092a495c20b041a06a2205d0df0815240e11987a31205091607982cf048924761d091c70fb60a7c86b8adb085d23f60e291c70f4212fc8778b2318e523964f78a0c90d7462c8d483b690770a0c47e482d80260772038c82d11ca01c44eb482d80da01cc48e481b80ce022c09f84750b4203240cd858486fb03dc1be47b38bfe4394336865a894f00fc8f1433986720e2e3098e0c8673365c3078d8e824f049c06040b7807e14c419c855481670e2c05b81f706c212cc6cf86070166371a1c5c0b703ee08441b082c9042612cc01f83970c1a2d5455987b281b708d439940b786c207cc529825f06c20b2401f80b702fa036c2538d4a81b71ddc01f80b71ada0a6c181825101b502de1b082c9016e097c5aa40b78c0200fc05b800f002a12cc30640b786c207cc1608777016e0e2a3d9c4a71b9502de00187bd131e17cc05b893089670d841608777007e12cc8e6820f00261ecc40d82b1088a263a40dcaf70ffe0a6a403c29b053a28c4177836f057512ce01f860109651ece8e6820f07151db632783c28ed72d540be438b8006017c02c80b704fe0e2a3a5c027005e350237dc0f70df60cc4559472782e21f4c18686fa894f0d841688dc9094e183c6d544a786c20b4435c847705820b243bb85ff0ba20dec39384a707ae45bc31c44a7894e36d4128845917ba35f2393c36105a21ae423b85ff158911de55384768ba317fc0d4916704be07dc4a0915288ef174440640ed899a2e3a02bc6f11a8a015c3bb80ed085b364c176c6111b9104de1698136843700fc4f0412389f6048a076c03f0a46296c1698ad10c1902ce178864f0c1a03b46c9821b016609f41448d45100e06fe3098daa81db193c30682d11b92183c6d580571396351202bc0b31b26026c6e2860b0bfe06fc12881f7136e1fac4958ac50eee0e9c176837b171603b489b80570e890bb66e481f703f625040d4924305da) (q (ReplayFast.packedGroup 6 0x4ce00a83f302650afe002813387b229a428e843e817b08d422140618c1600541f98b730e7e21ac28782bf0aa60f5403f8061026602f418c4651802600ca321cfb30ed244243ee8805110912861908a4f05a643b489d84a08c570e544b687cc89af1a6436991bc896f12dc26b808d13b220321edc5170a22141c30384e108c20f6c0d946278a2e1692311c815237d188635989b5085d074615a860918ae2f140e882cf01fa0cac14d44db89b60eba30ec5751efd0fee0d984650d750e261fd83888bfb03dc1ca821b0a2e05bc1fb86050da2118a2fcc70d184e154423145cd96120a622d7c42712ba3b422bbc23310950dfe283837e8a2b125431d44138976104c25e415b886a08ec0e087a10e661d4c877807b02b6103a269d14f235512862f891be88c71a5c59e869e88431a0c23780670962108a1d7c9850af212ea044c6190842118c044430786560c1a0dbc065036e15dc4fa84a1092e291c1db41b789b2137419083af09a606dc2ff83b6833703d428a819b0231169607b81868a9f153c2a48a4e89d317842f184e88afb15cc48044258c321094213846300b903c61f8924f12b1012e144849d0106012c078457789b20172297c1690db112de27084b68a0314043f4451f8256127e00c83b88933005c1dc446d80ce27145b283d687f300541fc80e300b511863038e110b5a168c49744018366100420c444f8a0e146428883f3083206cc07391b30e89106600c84dd17f50fd6326921f232d0f6e1f783b309222db211ed0a11fce08f46da40e581ca031a1c4c3f903650dd6002803f23150db63dc875321b50b664e280f118760dcc54b41d58616246c8ad89ec82f31ef48a8815082431ff432a40ff86160b6202bc1a7131500d630c846d006a015c1eb89fd101a147c07f849f2292242c91140d981b233fa02bc37500ad03664bd9006815712bc3fb812080af015c01a846d0c3202ac0bc8e2909e2036483181d51f0d0b662b786f281b311b471483d70c32036421041799c52156c0558057006a11b430c86f109e20b6449a84af22060e240bc8da506da3ac21c4c7351dda00946fa436d82f205a47138aeb1e590b6602b84a5006a170c2c285ed0bd611b481283d70de20b645338403006a015c25285c3145a0e9c3fd42d980ae13c42ad91b68157186423680571c5202ac1eb83dd09e21bc41c982d90f1646dc257880f06da44ac40b8ef686db0db46f18df11a76240c1c4436d804a009c6b08ee912063baa16cc46d0c32156c210846d07ae10ac05583dd0de20b645f0839d06da3bd41c4c025005637ca1b6c36d004a37c42fe8d3a86db3ba42fe8d6085b3015c71484f108561c6c23680ab07ae0f74378836d05b22f846f18ef7004e18245b78eea86db11b41cb8e2907ae126491f42d98e362f84012802b1c0237cc163c60916dd07562b781788157015c23680350c3238a41eb83dd09e22f2c51686f1015607542ad856f084210ac38d82d9058e2f2c516803283ab02ac23680350c32015c71483d707ba13c45e58a2d0de205e40ea878b05b300cc72b42c798423d6a0eac057006a11b430c839307ae0f743c5912b1eb6373c2fc8ee48157015c252803508da186437880ab08421f1471485c30b0a1864210855b09e205e42d284af0492203c39d81d506060b1c72a8d4b169610f430e42c7804a009c7868d7112063c720eac80f0e76202486b878102ca08b411580a9169505e6185925f0de6202438190d713c61902055c057094a00d423686f1085602ac2f085ed0b5a169c1eb8e2907ba409427883970c320e4c91183db154e1a3c5728677053e0e745f087dd2206497c0bc8c2100560d8470b41799e1a3d644a78d70815711b405583d70a9238a2055c39708da18641eb8e2909320e92036c30b1ced015e236861900ae0e5c0ea8911084201941eb8e290932152403685a7074901b605582d908da18640ea842112220f5c24c8e2900ca015c0368397006a2f2c1c9845724461784553912b058d02ae16c846d03aa24441eb8e290c32108424c83dd00ca015c03680350de20e4c215839708ae488c0bc85e10b5a1c94055829f07b61a3c33b42d988da07541eb8e290c32108424c803513fa147c05541d583aa18641c9912b03aa00d41b6806d1c52170c2c285ed08da0194516861905b20e246e883f50f7e242c8a443f583ba480c1434389806a01b471485c30b0a17b42368bcb0c320e4c4fe86050f7e2a9c16342d9806a01b471485c308da2f2c30c83930c7203fc55389fd058f0da41c441d5806a0db402b806d1c5211b41eb83dd00ca2f2c30c82d903aa190c31c80ff154e1c5414e8369062107560ea83f5216a08cc20a8fa3216e0c2c3138ece83ab3fc46c482c70476075220ac43d03a90fd66e18dc11b7e35ec3728235224e23a21edc60d0c090e261eb8549204a18141d18aa7071218e21d1c29d05322d6c48c869887130b0c20c869486d30a74192829885b301b401a8e290b8616142f68bcb08da18649118aa705320a741598b5b06890b1e7f8843d1b110756438839c82f33c0c6108e06823b312c81340ff806a11b430c863d0c720f6c494405780da015a02ec5791791015e236861900ba108401a84251c52170c38e859f0bda156c032805713fa03fc82c905b1b3a3e1411d830b04561ee43c291071d5103fe2368619084238a42e183d7006a) (ReplayFast.packedGroup 6 0x4406e8905176227d404885ab11911f7678487f30ffa1e6c39e87dc8237062408d805e925f184c8394145828a07a44d7492983de07ac4988aa0924b185c3868c6912151e46618823512c51dae7558eb707b632ba10ed07d20ae0f6c68f411b8236063601f8b7a8237046c0c681890aca184410e8e4c8237046c0ff80270e5e1e9438e829f1249046e08d8b710885046608c84b8843b2a643b58517043a1e42492c299057a46423c8c5170f22269c25c49038c2e1c345c4870a8d9f13c40c3416d872a44f428d8adf02da309a2fec2330d9d046e309811a82df1284471411b831a0e54481811b002a003c4b685fd02dd046e0c6811b02df13bc492411b82de145c1fb811b09712496013872f103e095c88d8303165220d240fc6111ea10fee40f81870a220fea3d9c70d0f6610ba48cc2d72275244624a847e921b1844687490b8e1a185c0b887018db6168c38048ff8c224182417c18907c71844852418d8c2606320f3c56d066506360f3818d1c7d079e0c680270e6e1ee472190ae831b06241f18e370aca06240f181e7105e39243438021005623fc067818d14ce04dc651418d87e637b40c68e4c91ff25fc09b8de6905f078c41786870056033c47f86071c9a148c0998a6691ff25fc2918de6905f38843038a9888231cfc4178b7283cf392455b84310fe61ff430f879b0e7a079a1f1c903031223fc48580270ada1cdc3dc8e43004e1cec3fe825708222a6422c83e3126a07fc693490b831223fc013873522061cdc3dc8e4320ba2a6455f83c291ff009c39b87b911fd240e01387370f72390c8424901944612fc1dd842b0c3d23fe72190a091f3196c14d482f897e20ba47bc7b90f421f72478c4cb09923b1a475c02b12a52396309907c91b326fc01f8e32836b00640da8b9c8313062430980351f2106263098189006a3f72442c42b0b1121c604584750c950626309803503110a0638682808e57008464c4189831221c41c98e33007e2414684872b046a42120c4ce33031223743958871007e2364327860d072e221246cc03f11ca410c4cb811511b123966d59085121a3ada438d085046a21c2471c6112111236684685591a1922166848115208521c62218e2c90d700ac78f485b804233ea42cc6112091205e82b8153215d02261d584dd0111062601a907d0afe38cc09f803f1c5a25344df8027097e36ac12b8189044f44548c64189844e062475b47dd84662a223dec23308662472315c0150c551db6168851d03f200141b1886a8eb30c04111453d87b6053e01f853c80bf1db43ee87bd0eb2017c0a788591dea0b447ce9207102e13ec7d7917d08ba37f242cc05f029e1b747d0485583fa224a3b6c05f0eda053c26bc6dd09ad205e16888251f251f763ee805e8f7b1d6402f876d029e3e7477482d1024a3dbc36e8f6709ae3d8c27d917d240e11746f8475980be053c34bc0f30a39176e530851c80bf3eb402f86f086330a9c5e9405f80be3eb2152c01f1265017e7ce831900be3da42ed8fab1f5e39ec1528fa88bb70c643b6805f1f3a053c30383db048a205a02fc76d029e21543ac85db07b61ddc02f8fa08bb71a5c7d08e7b1f521ef42ed47598eda053c7b38759165e017a42ac3891f4120fe27e91d0902f3ebc66b8ef50ad61fda3decb2f1dea29c466b46979f4a336c59780f70b4a3bdc59586971cfd1d660a78f67199e2cbc07b85a51dd22cac737869789e21d62227c6f11f590c667ce86971f5902e611981c480bf03dc59585a5011a0e3c00a83f30f9a1ef41eb805b00be0a2405c844f0631071e04680f70b4a1fac58881c68fd317dc28e476d8eda053c16887e91ec220947c447e98fd20c743b6851d029d202e00e89328fef13f400f91b68fd33e843b686dd029d1f76092814e8f8b00b40148de28f6f00fc89e479781e6173616785cd12491db67d68f870de23e740a7876d1ed11e2e23291668edb3a2c7d446f18c1e3e42368c0df1389199623887048c8b10cc119911f04561b4447e445b84561edc440421d89721994613414f9ef2282c7ce86f10eda12942ce8f690c8a0aac7d7856b029e44dc1f984f107ae11648be414f9ed2087466b81ff029e3eac22d8e7a8c8b2f0c7d58fa90ab2335c1398e7a8ab308d4395414f99ae181c37e8ef51cf604f44a485590c8a053c33c476d8de2282c2ce8fa10ed70e2428b872501ee1daa043c5eb0bc6161c043476b8712145c0b784b909b246fc231c5c708c51c962fc8a4e8e3b008447c46f18de23e1a37ec0f30a451bc637e86f11f3a3ebc7d487cf099639ea38dc80b23551bf67c38fa114163ea42ce815313c11bce5f68a988de316745058f6907223ea411a84431bfa2fb489e45238a460b4c5688b568daf1324472459d8c263e4225bc02b005e3bba250c51b0941086e10d833485bf03dc230419389c2064c16f83b30b864432230c4e11eda2c5c23089e687b7005489b83f30b3a0f5a1c4c3db096d06461c481908da713c48e84159886205622d9c629090b16cc24246c9846a10c436446d1853e468a364cb1b123a103c35dc4bf0ab631ca34bc2a11f511a562198afe8d1f0d8430241358262486409a467d83f6045c924421984320cf226bc2d1071e0e9c0fc90d513aa1814111837924c20bfc26b82968cbf45b43b54655874e18122a9c31d0a3b0b44282450f96aa0a6a1eac1990181)))) (q (q (ReplayFast.packedGroup 6 0x407c27781c71e7a1f747ce4987838e0f8a4c2c1c71c6d260e8f2891a92ff095c4bdc30b223525e62598b6e92d7201c367c6cf127d201e07b8806927f0a641b4892385760dc418847738ae20c2c3b941d584ae075402f46238642188c527485f9a062bcc75747d18c2234aa3c5c6112191119602f841984a207562b881d485b71844837421b81ee315c15a8609085e0d2c16d837922be3bc20e3c0f713c2071c49f841904361192339c1df23820782232c46508320cd43058673038d106607b89e108ca03dc20c8c57056a18245e29165085d106623281c7083218443c5879f8c1641823c5c4ef103e184407b878b00360f6c2718ed90c4225ac695478b804e1cdc41b87a70c2203dc835906f20ce1b9442f82570886446c6d1822f0606005c0ee829d03fa398a367c34b05b60de41884419838e009c3088419218119de30890c088cb11940e380d9043611da232c0f713c2119433b46aba0c224dc6e44465838e1194277881f080a017c07b86ab057a0a7418183ff21911aae07b805f0d9e14c233bc93f038d19ce01386112182106483044778c223fea232c611038d0bb66ef8af3193d0b7e6988af31dbd071e3cf85a50a0e03dc28281c705be197c30e878a85bf03dc4f085050b4a141c8e482c1059211dc16f837b05664524217832b178a19dc2ff84df0fa10b7e4f0915f03521744339916709be11920e3c79f01ee141416082c907220b7c89e81c70d56183216fc79f01ee14144f082c105920af42d285110a0e13c4277892305be25d40d482b115da2bdc4bb82ec92471e7c07b850513c20b0416485a50a22141c27782df12ea06a41588aed15ee1e7c27780f712f2048420c88611092248a4bcc4ef1f5239243ee8f4c842706a412f82128f3f03dc4f089790f3e0e4489e9007206a40c430582a08f3f13bc3cf8419206125e62778e13206e3c5c0b78f7892d712fc14f8bd28f3f1e7c70949638a060b6a49bc0f712b9238e131892a905f0094491481d8a62017a400c60b07b51f9600b80328fbb169458e84f115f51f4623286388cfb0b4433e47cd81e62cda170d1c305c105b607a816c8113136404442bf807e0afa0c9c607032511c61c8868e836f00640db417b926e05ea13ec27d08e11bf61bd8bba865b00fc581427784ee0cb223cc5e108f11bd626c8b1081f7007407d417da2da05f235dc03f15a1168e07b89868a47184c47141378dfa04da28cc3950f9903660dd80d888fb17cc23e42e186c220720d5c1ab05c1145e1698a3289e715c487c441982a6195a16fc5a505be40dc70984050a323c5c208c16f00bd100e2688e4685bf03dc2028b2f0b4a2cac27882bd00be0b7c78285311c110b7e202805f01ee2cac15e85a50a0e13c459784f305be11641e984650dea1ff458d873d11d208cc6e2841908210b7e202805f05be2cbc2d284f101ee2cac15e84f307ae100c1f9841085bf2cbc2d284f101ee2cac15e84f313c2101416f841089e73d4c2988e4e882313cc7458e4902de3d32201c0f71656459c1eb840500be278423b82bd0b4a144428384f1165e1c14128840316da2c44589841103661efc2ad830b1276145c29888612235145e6b689551e99100e2d28507080a100c2f6924d102231ca279ce1f02de3c9223cc5a3083e31ca233cde71baa2bcc64b445f9e16339c5798e9288233d4c6968af31db50bb67928cff15e63aaa153cccb003a37ba0decba3197905be18583fe81a7034c115411b973e0242080c46716d903660c6861302de117c08d818908f204041ca802b03c61a1c000879b09e63714482884308223aac06c91e9037904061ca802b02120e5c35d86570c5e37143f08063120a0bb489e81bd054e254c63c810107ba28f468442ed8b563ada0b7c61305da1f9422f811b02de148c28b45ab947a1eec23d858f8a9e2aec28889c48a2f1eec28b881e8a4713bc0b7c16f1e6513de643884319f505be0c4816e88bf046c22f84f708f62fcc54c44f785da148c625445fa0fa0bb630982ed08be13da208ca9920850bb630982ed09ee0c742c78ae1007e0014480802101e633142088f328b270fe40d944f785da062401f861312c513ce01589f685db0bb430985ab08bf046c0c4805f0ada00ac04d862f0e6a1ff43c18a4521f2103c2408a23236e164c27884f709e6117c40087d10f7630fa2d5c18908f300ac34390a085db184c23c82ed0b561bcc08d45ab9e660e3c15142ed88f2046c42182ec88f311e44bc88ff08f311e42d587dc8d471a8c02f45ab8996046c41785910b56148c6b68b51198a00848bf8f4c8b573ccc41785910996046c0c4824f0cce0a7c4b5871d085636ac2d58d08905f062441785231e7920be0c490728fbb046c471882f05da2d4430881891a5600843ee42ed8b220bb2333c56d00bd11e623c866712f3410c2918f248ccf461423cc4790cce00c475b89dd1ccd199e2c8811b1d6e199c5a885231a99199e4ee8ca488f3199c23c802103121f7602f873b098a238a23cc6670fba046c23c82ed16a232ba3eec18900be15b43ee4667905e062479e866712c5148e291813692c72a64839496181e627422c8c929028b1cdc3d0814486db08cc1b68aa089cb03742c884e48d771ef435d87dc92bb1cec3fe8433165a3c224acc4cb1835254627c84fb1e55252613081a89283038402c4931804200ac66045ab80c6) (ReplayFast.packedGroup 6 0x17c14982d10a56097427d830b1571097605580f3240e0b444b74181824622e405580f31f3a15bc90382d10102207a091c0ab1172048c079920700be0b44307825c824703cc7a0802d0e761f9c016873522061dc490382bd09f600b40919239030212fc5cd837508b2230a3acc03f000a1d622c4c00500120c2c474858902c522e609680aa90e7494c8da88e8825b099490384750c321dfc87a812c908b412c82a83431e591ca62198aee8ccb10cc0a4446b887a2f82055c9cb015502b600f813d0e5102ae28e80ab20fa02ac0258fdd04ca481c02f82ab0e720b3c0568ebd1d7e3acc73084fd0b0902b690382c9059e017c15e826506520c2c3eb83bf08d6161427e82df1b62132c0568a23003e343a2c2c30b23a2217453e895f101201f422c81810192018c2c2446b94a609946b48063015a19921dfd0791e5e369c56c8b3f1a0d0ca683d90971e7213f442291051392424216fcdb110864122055c51d0156273a056c90500c6037400888bf08d6208419440ab80960aac4038265240e294c02f82cf059207f40558b3f015a183c12e82df068639b216fc56d0fae0d0c6b7425d86863d72056c0ad0ade183c76487d71b7102b67a08dbb11be1e844d740aba40e0b3c52982bd04ca09742b6852b03fa0af430780ab015a13ec4908ccb0fae008c1df80631add02b6185856d14fa21744228a8f01fe257c40480ad00fa0b7a055cd371dce02ac7ae425d8c1e097427d8f3e877f43e48db8459077e13e40628ccb008f032c023485f8c1e42f242bc60f214916062d08580903f183c79f481181ba004402c40ab89f602aa403c60f1ff5012e0258aac8b0b236c2c247d7846614ba2c2ceb91b5a3e4c84881690b091de618584ee8b0b15bc36c404b80ce11d4132808b018a012c0fb44738b0a019c2f28473197d1d8e2f285f30a522c8232ac3910ca91d6600f8900897b03d425e46fb8ae23c2490591068deb0f6c01f81148da300743bc46cfa2c200fc8c589171276385458346bb9d06132c7db46ab803e13ba341c571066519163ac81348b5731cc90683208b4b0c2c39d876286530ca4188458f96aa0a62069c56d00461cd4564861f0f061ee406944bd8a3612f2283c43515dd13be88a8abc89bf24fc14e44db805e288223cc30b168d11be50a8fdc88bf146c16986ba855f0b0c15744138c320194337841309b60172048c0cb012110b664b80250379108639d83fa880f15ac40544039ba6387a1fdc4c500bd057e21587310f02452c0c1855502be101c0b389e901610f4e0468dbc85eb00541f9808d226e0bd41eb43898ad63c221bfc02712a50bd62e583050be60bd21b6c2330455063e2b5818e85eb15342f58b80838f23448778856830f023408e410188ee3efa046c4ef0119028687e8a82811b071c74880a101ee0234305801b09c6071c08086f5030d023634180a101ee071c04683890202201c58981b90d9d0806806846f02f30af428240a18402028407b81c707220bd4312817906da41841e9837d06fd0f4e85283d3199635bc010893687a711e46e4437f87a60fea0bcc1c701ee0e4417a8625040202840098979155a05e41bf906107c610b423c881e86ff40346cb903b1efa408c81e837f1d450bd610080a106da078c7fd80d905e90db605081c71ba640d212ecd1b1e7e2bcc764421b80561f5a100c2011172086a100c0a10402097481a8421038e018c20185ab038d09762018201014203dc2d2850504ba017c27882bd08be11bc26f8f3f1ade0db473644df81ee141415e85a509e2137c7648af31a35137e07b8505057a16942788e8b05bd11be42f8f2a88071f7407b81c716a2080405088b90806108685280a11ea200ac3554403a01a408c7e286451b2d028630880a0843721cc10d437f8ae213448ca40a191e6071c07b839106fe189421080a109be22e410d83fb09e20f4c2018f1287a7071c033846f07a60f5a201ce9919da100c81044df86fe071c07b83910c4a108447988b90a0d028621088f3038e03dc1c8837f0c4a028426f901f0a0f3c5c6c98937003e33c2210c8f3038e03dc1c8837f0c4a25e40098179155a407c0e380f70722189481b8f790ae228f41ee898508590fee0e38321149e188c2b984211022115a1b3c30b0cd505e60e3801301ee0e4431291830852061c1fd85070aea1bec0bc8367061e258c14c82ad035208544a045118ae20c2c4aa44dfa306470c8b68957035111e60158936855f0abc14c43d387a6163a1bfc61109be22e47df42f581ee25aa12ec0f7038e141416485a500c60dfc12e85ed08f20bd226fc4df11723c5a26fc4df11f90dfe0e380630a0e14441bf86d1036523f607b81c7117233c400f89f7085a018c23d8a3d030e163e2c781c684bb097413e81f691e722e4869482d886612fc47e8c73053e156c217830311e5137e30884de8d07272c0e344df89be22e42d6c035203d137e07b81c716a2101445c90d30b5a10cc26f812104761d5434190db00bd1a0e3648e8289bf19147e042f596aa137c17a45ad9b2a1b246c0446d88ae038c4e24423842a20b2100c1c700ce11bc10086830bfe1444236857309be108c2d68e109173374c0e3474189a20c621b6c4330e8222e41b64985886643cc784425984b2081a054c0a902c9189e917819f06aa1a7a0e3c035130a071c31389868fbb004c21441c7838e)) (q (ReplayFast.packedGroup 6 0x1cd4407886f0f721e0c180856f061623a4489816286030bd43438f5885eb0b3c34b82d504e2163c867420184022b92162c0f1058a00d418e851d0e450b1617a80f08387070c116829f05890bd617a830086c7173479b4301806a2b943bb8f3285eb009401a831d07f502ce078812501661c241c9913d0402183c3cb81251ea10806014831d10921a1c4078a2b078502ce3cb831d22da186401a839305ea37dc6f4836304021a3c05982c11bae0c041094363863a1a1c71743019566132c4e342f58f2e00d479980350726186418e80250d0e0bd412fc25f1f250bd601a81252111097e27e8531057a1a3a0c0c2d10301088e2b591b68303060414c41358c321fa2078c13501e20b4441290ae829f0a7c18181b481e303c44e7813581e204d40a78697024a088c71b8ded005a0f22111c1250d2e0f2c1114181853a0a7c0c042239e7a429c0368f9c829f03c438480f1026a0f2c42b4135826a053a0dac23512c9053e38481b50446183c4b7814f2181088e30790c900da3eb20dac18d0052183c34390c083030c0c1b1414f859e2092091c4fd090502ce719803f0dbe02ca03fc9d50eee01fa078c12301e226b209ac2d106c22b92078c123080638fc01a818109ae03c46f68993059e1ddc12f81f9026a0f6c11141359bda264c07982cf026903c608481b500ff0bd41f989d5226e053c18280f10a9a01fc3a241b58212393c43089391c6d060626b818d03021e5c43086871c9106063f583f515d2063428282c122da185c3cb803507e6084c182837b061a17ac2c1817a8247060483e8181024606d434b830120963c7c0368f8086c7446c870825110a90c061c782d10d2e43541b081fb03f22b94302826303fa017c39c86330d320bfc0d491fb14b20c0c2aa83751e7106d60c0812320861e5c0da82a78e72017c153806d1e6506d630c81b51e660094845806d081635e2153d0971c0a3ce20c0c123006a0a9c32a869705a2135c28e90d503f607e412882630c6618d402f8f750d320f5c17f836303522964181855503010a9e153812320ae12ec18090b51e8600d42084301806a4262162c30305290a9e24f85fd15620a9c01a8f2513260944374805e854f2ac42b582a7007e03cc40583db19890a9e01a82c506022ac402f856b06162a9401d83f3054d0b162b5862d13260b3c3bb825104be07e41ed822324c20b1417f82950fe20c0c352868b0d022aa2316cab10ad600d402f8aa510160fcc66245fd893e00d482780350b0a1a9c01a85fd1e7e0c0618089928bfb00d42fe801d1e7a34543bb89d48bfb00d402f830b0ade1cdc8db886d0c591616036805e893f048c1499063093e3d4c25dc99301e60c06167877704be07e41ed8644826b0c0409a449f806a00942104293806a429a0c0c19503023cb20e3c0f3059e0a4a091c58502461e5c0c681250976071a1fdc6872109048e09190570f2e3c9442483fb209d048e0c68797024a1fac1fa8ae92466116424f8123004a1a1c857449f8f2e127c79e8f4d139243bc351449f804a1a1c24f90a08b0b00d43cb818d1e6612ee84280250d0d0ca6386832909750e6622e83988aef10f46a144b59446017a1ccc0290e760e6492e449f8fc6017a1e5c1e700bd0f261918e4e877f07f43ba4175860605d2194c7d30b520f2a191c735220615ac8e883c921f10b7e2b590c6851715c4185845a82c71b0c0b1857705150a4e0fd8135060205542f1854d13010a2e11a832280771cd43c1803b02c906d60da849e8423183419a4089866a15fc044894c836b00fc00491fd088e06d42134201804a007c64c412d8ae21f5a06bc85720e5012e096804a8157272c06b907d015604944e741239e923d141508f3a81af02ac0c680ab01ae14740258a5303fa099430b83290402423c83c829302460b7a100c04b210a033c83941c79e5e3cdc1508f3481af02ac0c680ab0652080428e87970a56185c529920704ca026c30781c70f2e183430280d709f625ba06bc8af04220a0c144828b1152221c46682350466035a108c17d124e0a3c45482251179071e28e804b10860e3c89e82650c2e294c108828b0c7a116485290c1038e3722108c8430f2e14740be8705053e02cc53a802d12dd080652981fd0f2e012c30b82650a3a45b40f18bc30cbe0844144828b0c7a1164307820109f63d42100c2010536017c52683030e6629f403185fc84030a7c0e182010f4602d476c43299fba02ac0928806852708d448f84310faa12d2091c15b00bd036e1e487e28157272c055812d14a607f4903829305a202ac079852b0246017c194830b077e036c85c860f20fd0efe1558fdb15263d947f984ff15710ca60918ff5210642ec11a899b10bd09762b88e6b08561622091c9cb01560c7445c81231eea0aac07983291f92412c81f8ea71e3e017c18587d71b360974824852b09fa1fdc55c8cfb04ca2f3a12ec2d122ba0972194c0ab063a22e40918f75055603cc903805f05260b44295895115720c2c4224181863a09745d24123917202ac07981230e72017c0c08265240e294c16482d103fa0ca47ee83750eb2161427e8d0f1d7a2cfc3eb8db086eb3cd418580da86530ca47f1425d923617a43dc8703220a1b4c8154181815622e4091805f0e7203cc7ec907b1d661f5c1329207057a0b2416883be824722e405582ab01e6048c0c0856b240e) (q (ReplayFast.packedGroup 6 0x3eec7e082a11f8a04dc77d80250969067e03f80b5015e3ee401a8fbb1f8e067c0e18fb70d761f3c7e041c39f8e00d47dd8181080e33720cfc0351f763f1c2b58e831f8613345c18b97100a203c22c87d9033e24d41eb90f11f6d067e57a8cdc8303181c1ed40b5815e3f7405a8181016a06240138420830306247f340b5815e02d47ee417ba28a203c5c14163804e24ca05ac163016905e662d862682c7058c2028ffd03aa3c120b1c13708ed02d67f380350169055e2028666826b1c4c599412584ae089a07dc3950c32181407d83af0be6110421240fb89b20eac21240f1872a106a05bc08d016b02bc7ee40b3872a44f430b857f129a0ca42a087d2815f01fc50a40898c262dfa03fc0af00760224059807f024a0b441c780f1007e43540fc81fb0c0a2b9412882630c663d9402f86992056152c17f84f10eda06a45aa8a5906060cac116867b0f7212fc3c2910513da12a454940b3807602d401d86dd100d0226059803b01123fba059c0b3007602d60468fdc816700ec4038089007602cc36e8e0681671a5c044803b016602dc05a8fcd011a3f2205bcf03011a3bfa05ac0b3011200ec36e812505a219fc7ed8ff51ece00d405a841903f502ce044803b01662a4c28e40b3811200ec0598405038502ce05986190bee03c2059c6dd1fc9022601d80890166154c70140b3824a02dc05984fb0aa63f5c09a85391f9503c61688369053a0494188837106e6098c59c8892816f049416880b30aa63f247eb803503f611947e540b38d2e154c77e4089811202be01d8e08811300ec7fd860f0076129405b8089015e017c05982cf1e0902ce0fd82511fba3ff43748fe6815f00ec05b80891eca3812044c18d22da1e5c30b80b700fe00ec02f819f01121414160821306f60c34559865f02f60cc419784eb137a156c5b184ad0b0620142f587d90a52055c56584fd060a43c477e408980be1e5c0448f01015e3bfa044c05f011213f405940b7807600d424540b399be03ec743407f80763824059803b00fe201c7f040b380fe00ec245407f80763fbc01a805f007600d40598feb0ada01fc4058ce6816701fc01d803500be071c0448f01015f281465c4089806a0224702818d1ec9022627e805f02f214c201dc03b0dba00ec044808d0e45022601d86dd011200ec597896f0165022601d80b30112017c057802901ee03c427884ff0642156c0b140af866a023405780d68113022405b84f109fe0c842ad8fad0aaa0c2c86441638aaa1a1c18590cc816f02245178029016d03c657d8b1c816f03dc29882bd0d6643941b4829f062243841a6875e816700ec0598b2f011a3cca059c03b0166009407b851d01ee0234343908e816700ec05b8405082202cc078415f8d66053c87240b7807602cc33f808d01ae02343788619004a03dc34380f1061627dc05b855481e3023484540b78ab63714032894a816719fc044805f01660cd4057c02501ee1a1c39b89f715221ee46e280af057a1acc872829f060643841df822c815f08bc0128731229621243fe81830a6202dc2788225064202bc2ad80cb15d6103c0b38670816719fc044808d20e5022630b8b2f01ee02342bf894d137e466c04485ab2302151c2f085e5074902a63de8233105900ee01d8e3f007602cc05480f102c6057c85986971e763d2c34185da82c703c4054803b0166057c0b1818103870b4402f915d15f9060601d89cf0151058e014909f213a058c5d0851c82c70b448ae897a82bf03c401d8125216503c630780a8816b427428e8153213502a601d907d01e202cc01d80a921321e5c7458f44815302d4054803b0166017c0b790b4816b00ec0599098815300ec05487971e8502a6059803b213241f40c68617016603c4745879908e2371415e805f004a2a443978099045e20d4112815e807703c401d831d0a3a1c8c07880b3007638dc7458e48807703c401d8399016900ee078831d0a3a03c405980a9016a00ec0b1831d06c63a2c18e81c3031e3d5c167899303f209440c041c3863a3d74167899305ea07e41288b49030307f40e14163863a00940c081630b0a425a0b1ce8b1562433201dc0f1063a147407880b3015202d401d87971ea100ee18e80250d0e0604847831d004a185c5488471057a017c012872f0ada20d4112803a816b02a407880b3063a02d43cb851d1e7d02d618e80250d0e147485540a98c1e03c405980b5015219fc06b831d00be058c16782d504e207e40fd858f03fa09440e19105157e421a0b1c67f054d02a607880b3016a058c74580a883871e843dc81c28153017c2b68599098a1e1c86186e9061602a20b1c0f1016602d40b1831d0a0a0b3c79e416389fa00946b58b8f0996017c036856d1d9502d63cb80b51e6602d4059805f153202cc078816305422a941ee86890785058e3cb8f3c816b1e5c33f80f1016602d429584fd004a0c748b6861700be067c0c186871142097a05ac4fd0c2e11c415e881c816702cc01a8619016a38ac0b187e91c89058e01a860f1c5502d605980b5005218644e785f7030102d601a907d016703c418e82c5016602d430781630d2e39320b1c51d1bdd02d60168ba90c1e0c7472682d105322b9414f83c3046a07143d180b51bb902ce16280b301e2183c36b8201063a058c18082cf0d2e0b54138858f21890c0628e8ef882c700a418e887d0176) (ReplayFast.packedGroup 6 0xc2417f867280c3006c1c78113043a03cc11082e721c6018449742e784420874173813705890b9e11080430c26341c83b8eb302261ce40bd4221843a010c3098221022603cc1c7801b21c6018475b811301e60e3c00d90e300c20bd42919087049e133414f888321090a4e40487f90791088610e80430c260a4c11042d58c223b62149c1370f16006c30581970fa108861108cab0042006c30589011ce908861108d11212a200c0bd42218036182c0cb8d0d099a12a438d880903de435c48d8cd2843b010c305821d07b60884149860b07b63b0c68a90a302f615bc7ce42218086088411c801b0c160b52110c56b05ce3b5476b82211cf50b9e00d860b05ce065e010819685cf15ac6948d27099a1b94470830b19ad0aa649c80210056331211cc02100563332110c30b06c5087630990730c26010c3058397043a00c417a8f330ed6421c015816c843b184c021801b0c1630ac10e819712023e6210ecd0d1a2205b465541ed85fe46ec0e3834883d3420c79887ef1f1d02b6099873f16e60cfc54640438c2602b408986130086182c1cb80310439010e08981b71e86010c76641b78226347a056c11303c641f409b811c808700843088397027a29c45e8872f0f721da43a6884d045e08a40f481ed0092010c57980ad0a6a12342dd850107d1065e8a2871b0ffa12fc542839882db133438d41138226182c19a816d011a16720b6c1130c162b94309808d0226006c3058621053e03dc27184bf036e0bd44978dab1d6e15c4185877c8287118c46b4113811a167408987dd002606dc07b808d0c26050c8238ebb1b5e05b484a819720ee0df44a68e31097e009c513908c832f03dc3ee808d1d7606dc6d7908d024304843aa820682db0c2c37d9077155a26a47184143822605b404681430a4505b60898613036e023400980f702da354c75f81971d662ab46eb802712fd065e2888eb882db044c3098407036e023400980f702da08840cb8027002603dc0f18403155a0dd20cbc4d1011a065a110cdb31b4e0c2c556874b0c8e35020b6c4d1011a05b48ca857105e905b60db808d1b660c2c2b8841b1b59050e48780f723061f74009911702da1c9428987270352463c2ba821505cd044e08986130286088401081b7011a08e415a842f060636ac2779084847302348434221811a0e5468686092279050e3098407028613fc01081b7011a13446d58197944e42120a1c08d1a11044e07b808d03c6184c0898f81028608847ca4143811a39d42688cd3004206dc6bc8a271f25044e3098113036e02340a18db31a22425401082b50e6e10bc3dc8303157a42420a1c0f7011a078c11c814304423aea0a1c021061606ec39a911b10961da412a825705d605a4335823702fe156c2b4832118e613c425f8e470206041c0cb814305521e52175c1b7011a36aa11cc0f7011a3434110cc57056a10bc1a5831106f60de4193822105d5044e294808d2116023475b853300420c2c0db80f7011a13448a2911b0fc22144437861103da095c1e881130a2e36c43bc908e822731e41f283e70e6a1da439887810616212c268808d02261de44ae84d320e9044e6b48dad027a02b411c8113110114ce0db808d190e32ac26885331856145c4864533944e342a294c1b7011a366c8258cfb00421de482245178a36145a1a6c34d084511de188837906220ac423b450d8a0a023429686228a0b31cc40a81d489db02348bb44238352090421144e5859a1c548fd442980c6438a0dbc4ed066a1394276801701ee138c0db84bf0c420a7c1ca8613085202340f18505120a148c843908b210a177c25086e51e66197442488508a0b184c00b84ed0c42139407b84e3036e13fc25f829f011a148c68484a117a63cca27fc08d1d6d139627683950c0a186400b84290c26023475b90872086139484244ed8c26005c07b808d0376182c5ba90851d6e410c1dc84e5811a148c309892f094210c44758f3289af132c4ca44d39b5a38bc5f19106897714446b444b58856436a254c56b1705127e13389488917006c29f44858866120e26584d3073111f62bf84bc87133b941c48ec688ef0dec1938a2488e318640ae4465897a2b7c8df84638bc6170c231444181ba0904031871501820d544c544258c321762210c02f0042341a20dc4310ef510662768f9c882315ac8ca440b9c5a24146844407811a410a201c08d125d0f5e38883d6880309040ee43fb96ea42141e08f9087eb1c2c481889e87c7254425743d78e021b821eac26707a90f2e38686170cb624940f043b58a1206e423485330c960ed21e4c6eb23a6477a1dfc02f00562b0a1d7c50d170e1fac0d94329804e0ca21d5c9cf20f90e96242840e873315ac2074135827e022c09a883086eb00d42ef436391022be443643318c221c1a194c02f0e550c163098fdc8603078c30880891fc10bd6309908a85ab24047d742c587c600d429142bf80321b3a050c39701410a9e046881684e3470c33e41d1841e074212fc08d0801084e0468304840302343b141d5811a16aa0e3c08d057d06de22381b6838702348c04133811a04ca0cfc0ab1f7900ee0dd803a815702ac03f40b78bda11f205ac01109c902be70480b71fde02bc03f80b5033e070c35d8fb71f7200d47dd8e831f820a843fa8bd91f8a009422c8a551df5070e741861710fe3f0c2668fb9006a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2a04ec2b50536315c3048bc5060e1bfc2f58b14813342bc71f8ecd213242c4218837e80e701cc73d87f51f5101ce0138021192501562f981508087010c02a860915c901560218035036e010c056805500861864039809900ca0e4c0f18905013a132c2da8cc906e90276021809903962cd2039c043015a010c04c80550396005c039861900ca184c8438b6b2085026604e8609013102760218035013a004c02181d303c604940138374824b078c30985df210a04946d541d3815a2ab20d7c02f00563ce20bac60b15c9046e0138021191d02760218035036e015404e801b0006010c089811b15ca075c12781070e76184c4c890428237046c05f83290c321cec309891510b102fe30c813f0116206c2d080bf08e5046e08386190e76203c08d855b084e10ac309899d10b1046e4898b8307c6411a04ec2f5008602b404e4107805e30aa056c03f15c902760f1809d05360a641a58476813b010c04c860b0a460ab415884e50352027403981e30e6e16741ba87b90b29027630c813f011611d413085a1013a18f204ccae5008501ce556832880ab010c01a80548087010c08980ad0132413c0398ec1063a0ad414d83030066004c6568021002e35542778ec480e7010c0568099209e044c039801700660c7408d909e80e7010c0568099209e0ad40ba831d099600cc62b829b00260af418181d3221607f46da8073004234745a38f9c80e7132c39787350002212c3d2876922061f6411b82310c2607c40d78255133a0e7c25684ab087610dc03983dd09e216c429a8103020e0f641728c350f95074e05680430132413c18e82b505360c0c0198013045e074c425802106c610820e9c0991b6905d60ba910b03fa044c84f811b000a315c15e82b505360c0c0e98e350026344c010911b0c260944146907082eb044c84f811b0026344c0108005056a05d414d411b856a182401981e11742046c4b04099815a0ad402181bb013207a410e831d0066315c14d801700260af41818239221607f40e98243005e00845f58c7d17e232d4602866484873b6c18e82eb006508e618e82b505360c0c0198013045e08ac86b8731004232d415a831d05360c0c117822b0f7243bc01980170ad624f47848d5a843b044c76641e99d62044c75481e9002632a401082ea83d30ad4304803303c20fb4739811b845e1fba04cc0ad056a046c04c831d0066315c14d801700260c0c0f4821d004208e409b8d2d0996182447786e3178908e601580210472121463f421d863a00cc009801709960bac34a82e683d30c740198013002e132c0f4802f0042321c2428d1083d30c74019801705d6184c34a8db28133046c05682b50c12044c04c801700660784079822f0c2607a40a98f451f461fbc85d4099823602b402a8099043a001415a829b0606004c08980211912349437d8cd48133044c04c8433086236fa10ec113006603cc10e802b14be3d2c530830b0df508760198153022602642198dbe823702b415a86090086044c08d821d002e00cc0f080f31eea08bc1218443126600ac8c98df91bcd090e00b803301e60ad430481e106121e34121883b05fe08bc08981e306920cfc8258f8b1e5a284c16d8e2704ce11043394349805e21aa19fc9f3236e3e0427d8ba6843b0ad410e800500260a6c181833f1b4a341401084ef20d10cfe15a800505360c0c009856b05d6008464289551a01087610e82b50c12044c01981e101e6367c7ba822f067e3e2c796802b17ca41a219fc933005614bc5d3421d843a004c19f82eb0c26412a19fc02f10b50bae2b582b5000a0a6c18187310e3621a425f8bbd0d85087615a8609022600cc0f080f31b3e3dd4117861320963e0411083668237044c0219056815b02b408d82eb002e087419f831d11e237fc1a490ad1c76009c20c434982360bac056833f043a005c18e8dff1c6e33244b3433f867e0876175811b015a08741a48ed706923b6c1a4856b16823b521a4c017063a37fc26583851c9e009c3fa90c285d70bac85180ad05d60d2408d8967058a1cec09b802b1e790d8e3088d1b026e24c45138d1686930bac19fc043209d0bae08d80ad043a0bac19f8d5d1dca0e243fe8665199213c43dd8de0867f13244a28d5f0ad62d046ad42eb85d60cfc2428dc6867f0bac26589451b9d0bae26584c1128a372a173cc8d00421fd46e6421d815a010c755905f20c61334254871b101207bc86b891b1f0d046e0568043125e2cd408d81b78c263ada08dc11b05ea132c3e790848237132c01786d70fea1c6c86540ad82263b3402180550236044c84c80ad022606dc10dc1e3023a42d47d081371bf20c2c7a183ff1c7d06de08990b1022606dc01089df215d046e08d81132161046e08990990086046c02a41eda0b63e147ba83668237044c0568ecd0226078c08e8dbd026e086c7a140ad8226415a030c2ad241d015608988e48087184c00d860b03c6010c03080330f1a0ad40798977045e0a0c02a80ad03da0c22056cf9d1e5e1fbc83d4055856a25dc305821d015a006c3c6821d042e0ad44bb822f006600243058113205e0b9c1218b4506120d2416691250606310421583b70776015408d42e79d6e006c089902f006603cc1738f391b663e640158be521210b9e15a8977045e16742978daa844300ac25b852f1ad1087615a801b0f1a078c4bb801b0c16) (ReplayFast.packedGroup 6 0x5760ff802101b204dc0238843209e24e48314047947a0f7423d80471375051651e83dd03c6061c09ac1ff0042023409b8f4323623b32096c7bb09e205742c8802101b236d41118dca8237014c01a80ad01b2014c0a28135063a06244ac8391120a026c096811b127232d20c4c13501b228f41ee85911b6a372c2b58b0f1b8904d60c4813501b21f4468a8d2d026e0aa20c4c1890b2228f41f98d9e83131644645414580a602b40ae8135028905762c883d2828b023468f413580220e442148df8815b014c01a80ad000e02bc1c88135028a0c744828007015e28f41ee8ce31d1a132c8a287c6828b001c0a24135800e02bc51e83dd015a023409a8fe71b16017c2b68984826b001c7f740ad826a001c0a286110312338c010815d015a06547e589391fad065600380af03c61fac1468100826b001c0c48ce30042362c05781450c22026c1de815d015a3fdc09a82271f9504d60038fe7026a3ff20c4c0af147a0fcc7e7415d800e02bc3dd84f1000e3a347fc914523cd05160468fee826b001c0578a3d07e61eec278814912720084640843519c902b6057847b147a2f0c54c8b5d1fa9014e1628053032a02b418e81450c9e04d4013868707862b9209ac0d90a4612940f1813506e905161c980070bea1d92056c195058a184c02980ad072e05141c9815d004e0084205415d831241f4343864f02b9062683e87370d0e1ee40d7819722320c0c872852305a61b7c0c48d0c835f00c438e829f0a46093c0c4815d8c320f0c0ae41978726102a0a2c197015a05120cbc0d9000e078c010802b12521d2c6438d691b520ce411082e4828b05143438dc4832b24bc0298613058a065c18e80d9035e07ac0f78195036e12948178912835f036439d880f036e132c8d582f4832f014c30982c511ca1b2484241959012201486b879b0bf608b20c4c2b91d6e1d04684417b8992019c21240cb83fa032a096c2311959032e58285670f5d014e029856504ae009c00380af01b2184c845897b1f21014e02980ad00a603cc0df82c501960d2406c8f75025a184c8258c1f1d4e3e0481f830b11a618443f1871b236e169488d8481098e130c12a85b8825b3dd4820905b209a3aa40f681951f0a234c46f87311b3a10ac3dc87810b11032e079803f000a0024096861301b2269409f84750116236c3fd85c90856030c3bf80cb04a208a43dc87530e6e01e415b412d81b2184c096817b0312290c83d802b13e608d483a418981e600fc00282c3120105ee003805e825b036439c80f320e23ad47988f8f21061f5c015873b0e6e1cc46d487fd0f721e0412e405380a62cd2071c369053a04e40cc8310817f091c4938c0080a706fc02980e3017e0cc44d2838f120a006403580d90c2613dc308909720f23af42b5819702f6181c84940bf825a0e2c08a80d9017e041c0a2412d8c263adc06c81e3067241cc845812d1f21038e003830100a7014c1628843164a0454003818905ca041c00382da80a706fc14782c5108603641578607000e06bc12782d302820a7c1598303237a0c447c68489069e29cc09c81550a42005402980c708b20ba41b583bb0856184c46e81b522b241d2029c01501c6014c21f428f837e210c003828f01b206bc172c24f02820c9449141af81b2001c30988dd0e722a440d782b7805635a2147c00700be0a3c12782d302820c9415d8b5b21b10a3e00386131fb636147ec8fdf17d23bfa0dfc1bf0a4508860338b1908e204fc23a808b08be0a3a0dfc1bf166a019c07dc471007e03ea0d7c23313ee00bc01581af044239820dfc2b7037e2cd20cdcadf097a066c8df41bf802a00642508107037e001c00282db8c26237454841bf802a006416d8613000e36147ef81bf1fb10b6e003859a856f0adc0318518858b001c18242b789420adc161c02b05710ade04d82b6857f168c26e84d90b250ae63098f32856f184c4979085044e36aa156c0170486182412082b908450a3e2b9846c82371844010802b023632941cd8cb2851b018c70a836b057d0a061a988628487085c15b40f5872a03d4312423980c6208a113c23b086a00043988aef1066435c3da8629074a46320dfc613004245143fe883900021d3c21a823b044e141c5af85b3081d010e15685030531001e02180070c360e4c89581be846f0ad430488d505861abc1428a5d0dee151c365869c837f001c01a85230086001c01a861b07262b9438682a310e200fc47c8303000e00fc24c83bf037e446c425825704763922089c0170801026614882cd04820782003c043000e01ce3048617031a47b401940078086001c01f918300e624bc16286f3026e242c71b8c110606191a039c0070c1600fc300811303c608e4039811d0cee148c4768c4880e7010c089809900e6049676b8ed5078239ea039c1130086001c04c8613007e460c0dd81e307f6242c09286f3061e0a6414082c308b208dc5ca80728133239437980988473184c02191830226078c47f905720860a8c48581250de63c9418182990502387c7c3845904ae2f3211bc1a900262d1410a81d90ffe0fd2118c9051bb104961568124800f010c0038a990a45001e02181130462004c030913d07962a2c14780068463184c54c913d11ca24bc0db90851a120e3c01087f520850876187821c800f001c0068bb6843b185c1eb41e98ada31d2092c90b051e)) (q (ReplayFast.packedGroup 6 0x1a7c27891fb0cc6409c473822f095e29e4404412786ae049c09c814b09e9049e1ae8357026103561c8800b0726004406a41058722002c1c980110a42035623f85ed092e12442ee40c1872a0e442958209110e22dc13780d506822b743ad40b18ac20e541c7900b09d62322056c395001a0e4400580c30272172c292409191662274087888c80a70e541c8800b01ba2cfc060814d0baa262a020c0210726017c1ca8071071e0e44008804100a602bc7098091015a02c4801901100520004884860f2046093c14f8e9921c2132c08281fd0276250a058c39300be014c1ca80711c2602b41c783910ada02c41999000816302b41ca80710722079c0588431202d02c62b6839500e20e4435084cb1d2d02b61ca8071071e0e441c9900520264074014873b0ffa056481440919c260c0c1ca839100160e4c78b80b5030602b4809901d08ba22540bf872f0ffa059c3ab840d016210ac04840ad87260c0c78b901f0ada1552029c04100a60dcc0b5812701ba002c00880ac82d7010402980dd001a002c0088299015a0e041bd838f0722002c4088b0502d6155c5b090e709260ff20b5c0dd00222622093c81104c203740058127167d014e0068053053205ac17982f1102105ae1a5801112e206a4193823880a70374005832500a620a453281a880a70be417b88108083010402940cb865e08e2029c39500e2409a020c00d05360a7c14e839300be0e54038800b0022032c2b680411e2e05ac0c480531c260094575861f110a4372029c0dd029a014c59f414d801605320c4c39500e2010478b839300be0d0c065416b872a01c40208f170726017c065838f07223ee426d84fb0d7626e2020c39300be032c1ca807107220504020815d96fe3ee2020c39500e20e44020901480a70e540388391053e09443c890168083003414e82cb02820a6c177839500e20e3c029900d235e116422e8e1321ce010427c8b7d10b9014e006829d0596050414d839500e2002c00886d703ce183c81d8e130566143c06e8053015a1bf406084871021032e1c9805f001a0a6c14e839500e20e447dd80cb02820622065c39500e20e4c1c8901105de0af40058f1709f614c470980dd019605361a983550181032e1c88393072a01c48088f17005a0e3c801829f167e010406590e080e318045b780aa80570cec1368ad4804b00940158e12807b01fc01e8071025b470c168829903f20a5c002803f1032078201ec03d133e01fc01e8723022f0ad45da811703f503f68e1844503ed03be10791c3036e07e457b84b30592090204ac20f1eed01c6391803d80fe01c41b082c9025a00f48e1897904822bda01ec071007e04b414d836105920af403f91c30442057430486b11c96182c3bb82230426053427585eb0be61be44ba85d1006a03bc4b88327089a194c04a803d01f904b60388361059201fc304860b0eee470c14f82b103ae073c0d481f704fe28240e48dec80e301fc1108b6f025a01c414f816b03921f346f641c99c9638fc70f88ed193a190c6ee416b80fe0ac4229892b01d30b24433407180fe01c400d80e901e60b3c17040e980fe08840968e4b00e22dbc1118e3f10c203a428f81ff1c6d03a67248d45171a00d471b407180e208bc03f8221025a392c5b7815d0446470c07482c9059e090407e8e3f099205ac69c8411006a37aa0b5c16b1692352472988370bcd05ae264858b09fa12ac40280350fb22ddc1d8857681fb00d40f840e980e201fc0fc81c905c2387c0a9831d1c8101c603f91c30442057409681db0d62082c5b781e1002e03a44bb84eb000a392c111816b05320a6c59d82bd059203f44b8832b0ca6084c2f98e1f007a17ac22b403d8bae084c2758e4b007a08b403886e51a8d08b62eb807115c62b9c3428d48807b13ac72584f10a9237b423382ed0bae1b94038803d18f5084e4cc8b79042504b60ae91c3056a089c09682850cea493c2d484e6844f2cc442083d882bb14741d38271000a0572111ce4f0443058c03f421b859244920aec2b502ba07820ffc16d1bb907c60468e1d1c4e325c70d8de70ad60a920f7c0f70cad07b604681ed1c261b7439141ed811a15920f5c0f700fe182415a8bad05362974183867883c70b3c62b4055a386083c02a8c54837f0c3c186892a836f083c56741b5809601fa0d7c08d066a41ea0cbc08d043202aa0cacb2f015505560c381548313408c3079010830f0be417e81de80ab282412680550a6d058e0c686cc82bb0b4489281fb064e4552096c60b025905160108cf8826b497c1858aaa825b0c244bb411b8466071448487a1097e1d4c25a83ba81b3001c7ee80d9211502f64e08f10816b00a40128f10815b0dec141898880a717ac5d880dd0022052c2158989045e02d2023cb932001008602380ad00a602f408d825703fe008438e873722360a7c3d3830322d207c208dc5591c9102f605e80350c2203640f1812d0d22429408d878a825b02f401a80d9000e04dc02f812d1c6e3cf403690a6825b13143178cc91bd902f605e803501b2023484c821b1a3d02f62c880bc823715ac0b140bd9a8a02f46e2404780a600d408d8053015a011c09689590042036476d89391d8504b63088a3d07ba0084046812d13663b4a096ca3d07ba04d2023c0ad0236014c0968611028a07fc01080d902ba061c42180f3008d061e829893920dd) (q (ReplayFast.packedGroup 6 0x974819900f056a041a024c0210256407c0868127009215b401f800d026204b467b8139098a1e1c39e8589227a0512098c0210256049c0248ea3026204e622583ae82630084095901f021a15b401f800d098a1e1c39e8589172104b600f803f000a002409e872f0c3e1d3421583b707760f7425f8045125a0242024c10d004200fc002805f1efa39c466881c7003e04f41ee872f0e9a01240fe878d03be40cc14f8bd6824f008480f810d1ef215b43fb8cf0822f1bd439f8201229a2dca086c021021a03dc813410d81ee02ac084810d2165043e07b80ab000a1e34105803f056a078408491c3070606a40f28c37178a2962086c0f70156043408482a707550356055810f05220ac406a410f81ee02ac01f800519c1043608680f7015600fc5b7845303fa347c07980f71d9a0ddc7a1410d81ee02ac1ee821901ee183c83e4109825a0b4408b4107846e19ca082c071201103c6018901e808f0234023408f80e2401407b808d200208d40168a9080e3023c01a901f046a06ec5ef900f00e2039a042d13d201d00c650f8035200100ae818808d204e04dc11a867f00620ef46098c0f1e2e021400f87a10f72212c86e81c118620c541718615005501c61c887b7080a06ec038823503761ee4115830315321c3414d829d0cda1832073d00d0542403a06ec08720660c645e98fb9053e006c31040d9833e02347dc40d591c607ea068c36f06aa0e32029c3bd00a6032e0468e9b043e02340ab8e9a80a73a5c0468e9b02a610c41cb805320162fe2029c08d1d361f946a880530ada39c2060c4b107690296083802d1699021e59284e118e6293c2e1862b01ee029435c808d08c2064c2c38087234d02c6010901e814b13840468bc3014a02c406080f7162e12e436e852c818303dc078857d016202944b6860709c22c5c25c848b082e15e420e807f07662d944e240b1848a029605280ad978640da052c08d0c26036204bc60f2069024609e8bc717a1023e50f9000810b44140108a71010a33ac5868cd0810b06ec202807197fa017a035c08d2029016e0468ea11891015e1e3873a80a710cc4c28bf517cd014611a86b4808308ec63883a10fb61d4486b8c4f159a08a455e80d10e920cec3d54011849e053c0a0400b920a00440188601071e0e5403880410376001c005837105ba085c0c392110486483c4088059045e0214275900b05de0bec11f8897115a22d444788a5119606b41a0826d0e42151410287ad17722b1c3968147062e0094425400b8722180c1c9800b00a2015c02981a706b202942e9808e80a70e540388041000e002c78b80571c260e44029852b041222840c18f7880af014413380dd00a2053404d839100160e540388041000e014c104852b00d600c406088ae80a7002c02b805300ae099c028405780a2003402b816b06a60a7202bc041000e0e54038805100163c5c02d80570e2a0e443018393014a023e28a847e80af0e541c886030726178c38b81511116023c02b83551136043c45781b10ede22c202bc3950722015c1af408f869e0d2c44d810d1155016e1c883950c06002c028805b06960d4434c869f0a960c6c293405b8082001c005839500e200341c7806b1e2e01447098253011e016c3f2900a811f0cdc1ca838f0c060e4c8bd84eb011e025c35686ef09ce167c4e985a702f20d942b08091113222440bb88c0812f198434d408f872a0e3c1c8898c80b70e4c1c7839500e20104003800b1e2e0094028805b200a40748bf902880b70e4c1c8838f072a180c047805b2001023e01283910726023c80890170fea3a5a047c3950722180c1c9805b89f6231c59387150c820c6c23f40518c020104003839500e20e3c156824108460414058826909d6402c45688bb044a229a005c6010082001c1ca8071071e002c00880310212025c02d82ad022609042118105016207841898269065e1ac4275900b011e22b445d88a71196014419d826b0316223a02dc0970c0602b402d819d06b20d7406a864080b7025c1ca800d0722049c065805b012e02b430180e7026205ac3204131801a0a72073c36f0c06111432040cb812e02b40069257059604e202dc041000e0e540388097015a384c00683910c060e4c02d813906a60d5c1a580a50c76125423f85c50ede22c445180a311110296301864080b7025c00880a50296152402d40a5a4ae0104003839500e2384c1c88603072613d429285c3014a1dbc0b5831a814b231445180a5111102b600680dd0332053409c80ad0a9a04c204bc00b012e03741ea80b18082180400882410846032c0f04097827601041ca860100160e4c00880e702ce0ab4120842303c20cbc05884630b02025a0b3c3910c060e4c16b87150d3e190431d831b1221041602086010022090422a84228163039c09d8041000e0e540388393020a0ab405841058c060b5c38a869f020a1902073c13b0082001c1ca80711c261804301839304d2108c1b9835b06b20b5c34f8167020a158431c88c51146029444480e70c99059e1ca8393055504ee301870d02ce05ac09d86e082cf1c3402083910c02180c1c98167120619040b887d308fe0cac18d8919084505ae3008041072a01c4134834c827704ec0b3c3910c060e4c38689030c82171423f413b8ab60e5403886010c060104003800d0016004412882690e1a108c36d828105ae) (ReplayFast.packedGroup 6 0x1f140d88e131ee211740be87291ae906c6304809680e70004304800700e6058604b901e80e700043048073012f0cd40f540738002001c70983330ae201cc81b4001811a017c00080af00fe065c0d880211c26407c22e8021010e06dc57e84f304a240dc0b08096836f008478786c91e3106c6046800100fe02bc0438021016240040d3c6c9202d065e01383bf1c2505860b0833512061c344ed84a703661424507408f804240240478f0e82d300847db40a9804202a43648d9482b7023429681c2829f17c40d1400180be021c04681a700c6053c0d88a53049211440fe815b032e000446e8eb31b4e41d40b4843d134100067f38f3d005a00043cd823d0381065e04681b7038e065c7438fdf024236120e3ce5b1ac604847834197805a065a0dbc0a90d9237120adc08d036e411481f8fc902b6366a0dbc1b720a23f2c790802d0ecd06de0db802d1dfa3c9c0ad8d66836f000439b879b036e3f4474282591b0506de4e489af1b4106c604381a700c606c4058802f0042401c49b8d92834f06740d381b1804201aa0d3c087033a02c40d3802f805e136c052802d00163c3c0548d64834f06740438613200e06860f79030833b481c52982650a320b2413e8cb11499065e0f78ff682e317942f98170826304c43d44193803600ca0c6c7db073a062e1e3873081b715b406d8a7d079a46da06dc3cf01b5062628d8adf0bf211920c3c00b19e5060e046810a800b0014328417f800a078a0bec0050fc905e600284de81c700140714177800a23da05fc005017d010e0028042813b001404e4171800a13b20a1c005028504860028120816700140594119800a04620b5c0050825059e002851c82c3001430e4157800a07420a9c005074505460028b68829f0014349414d800a0ee20a5c00502f9051e0028bbe828b00145db4141800a253209ec0050b1904ee0028c56822b001408a4033800a00ca09cc00509c504d6002918e8263001489f412d800a1892095c0051bfd002e002800a824f00148c14123800a2a42007c005001d045e002829a821f3df430780351ee504366c7843d202d042e4299034820f001424c4103800a0ee4032808b027e11d40418579138903fe00286de80ab025402a40f786de0872079c37109c9034616a8e9c812f184c04b40b586e20342052c3bd0149009e01380b481db001c80f403d83da00f2075c005052901de3aa807681ab00144214099800a4582048c0050d0d021601a901a80a7014c74f40818f021e0c1494071899a1b1a01fc38106f2092c909400d800e3c5a004c5d30b9e2032002c0f7007e043400480ab000a01c400681b7010213f473d8cd7010a007c0768faa810300145704071800a002407b80ab02123eb2006c0f701aa0022002c0f7001202ac8e18081000a0a441588070800b0244128818d010a043400680f7001202ac00280f3007e078411782290f7244147338f4f17ee3d4a048c18d010a043400680f7001202ac00280f3007e07ec14881e1045e399c7a78f53099a21ca040c0e9001101c601f8005125606a40ee827b03e9003607b800901560034040845303fa065c1ee809906ee0434048803f000a06343a38071142200f204cc091010203dc004810d031a284476d807100790246004808101ee02ac084810d012206345088ee700da00f2048c0f7001202ac006808108a607f40cb83dd06ee0424042803f16de024408684cd031a284469b803d0ade0c2c5d940919dc60ddc6994081831a043404084fd010a003400480f7015604243078eb7012236ac845856f24be20243c090d70f6a162412e844701ad024627e8091099a42542b78134812305a427e803f15822e3c0488809100a1e0488490ff02060a7c08581b702c215bc6884081810a002407b80ab021204340c690c90ade0c2c040856f21263af426688e10dca423a006c00901ee02ac006810d063a03cc792800901ee02ac084810d063a00fc04c8eaf20d613345b7800901ee02ac084810d063a340c00f855f0ade0634837409981ee0024055810d063a00fc27e8b6f1d5633fc82f801f01d9021607b8009015600360878821043500260108f79007e0034302800900424054042802101e63c5a042c10d004218641a1901e809344f481b4009821a0c74010803f001a0024042810d063a00840048f711d2a01246c6816901ee00fc002856f06161f5c5a38fb720160ad443a86d8801300847bc802101e6002478b406f8ada081c21a874f0fe6103a004c049021a008407980f7007e0034004913d006a1fac1ed85610556407c037847b0f760b642e7832c80df384c01281a101d6060c575806d0c3e23d40378d9880c304cc08b40498012018429e8049021a0c74010900880e30c2c0914061821a0c74010806100924022030c049004204ac80f8f7b021a00840798cf10eb23c5a024c02101e63c5c00480490a7a0124086831d004200fc0068f7100e23edc03090d3201a18141fb809901fe0e1c18f8631201e1a343dc40ff8042043418e8f71007e003435b92490d361c0c27880ff0109026601f800501310126086831d004201247b88e9519d201c400f8a711f6e1ee4083900d09fa2b6407682bd063e40ca083c10d063a00840248f7119d2007c39d87fd14e21ee45e891030f0601c47db803f020e2b9480f41078042043418e8e951ee203dc01f800517b6)))) (q (q (ReplayFast.packedGroup 6 0x182c310400f801e00660278160801f0004007801b0c1600fc043839508e244f409c819b09ba136431082b1093e00640d9846901e606a40d180e48033021c0a1400f809e003c80f808b000204fc2b984570936156c23a8619016218e431e870304a2013c2f48f78801f0004027808d001e405c6798d952012008c49b400f8002003c02780011b1a08ec04b8ce9004643f474a87611ee1003e02790fd080a003c2508019014a07ba00cc4050942013c0069033011a33ac788801f12a63a5a007c04f011a015c80a40018042000406a800f01ea011a000c0010016013c046806300320174003860b0272188425f829f1d3a02f43058007009e01cc3078bd319ed01ce027808d01ba33aa02ec04f00420004046815d0042000402e808d009e018c0ad809080c700840078063008f0004027901f00d6013c044805d0d92011a031c3950259011e027804680bb013c0468073202d003e09f866f00ba018c045842b0af2269423a84050002013c0a68083018a2714128850b149e12fc01080b10062043c4c183a08003000405980e3020500061ca812d001601ec00780010a36066408c4001800201ec00780f7059a05e203dc087028601fc005807b04bd01fe28484d9149d01ee00c806308d2037c2248093017e0984062402f810e1c9c0608724801f003c128805f009e0e542508021203e00bc88d8303061640dc3d9913c801f0e540058063001e017c027807b0002053c06484590422008403f901f0ae240da03fc04f0042407c01790f880f7066c28d8adf1206309c2a8815080af00dc54e404f963a0b2459786dd029e015c0da807f14a6099403d813d018e0a24027864d0c7e2a9c38c85c7064101ee30b805700fe09940da800d163a0b0459786dd026a01ec0b5819d139a000c38781d50aea23ec21782bb06f61c141fc82bf032101ee1ca913d00ae06d4006860c80af2c7416082c9165e1b74088842f0752015c0f6804b14a600340df850c80af026c0d8808d022203bc5978b1d05920b0421783a906061b740b885050ab60d144ba814b0a1a2b9430c87bf020e2b14053845904a2015c2aa812100f63c92090c6d11ad1029e36e80a682232c7416482c1056218da053c08d089d01ee03c8a9c80af02346458d0900f22872027c5ed0bca161c0ea402d805a0242020c0210dba364a01dc03b1c2500de02b80790082133c268804f231a00dc55e404f847610f43dc87b10ea620cc627807b0daa18a43a486ed009d00de21e80a70676015c02084d1099e184c11d843d00f2313c03d826f062e05cc3c4878f0f261d0c483825b0e922d7c01b8414814716dc2df86c480af10f411d80570f8601ec3a8818a80af010421e80570daa20dc3ef875d0739015e11d843d00ae044443b88790e86028c1ce841508d61f6c01487510c92313a051c11110ee241c3a1843d10f208ec1ef8037146e313c3a98837040618a201bc23b006e1ee43d880bb1066192431440378476463401b8737106e1d243144057847610f40908c4f0146105431480571071048621e80a78ea20632051c43d02420e7405180a71579028e21e8121073a028c053c75d0f71028e35e86bf087a04841ce83e1231a128c247871f0b2e06b405380a30e92211c415887d078a1702090c2790fb61f8486b918d157a0cec0108749107a1e4c43e825a808308ec21e83a118e21f6c3f08751189e0084020887d039901e63078121165e048403c81410dba43220a0c1210dba3d4401690c1144e07bc25f8141214904860b78079004202340c18185005a065c05881211cb906160c18079004240dc51381ef097e050480f416f804205bc80f84a120720484751416f80f2008481b847d206901e635c816f01c6008403c818481c7251c169851b01c506163078b2f207101e618584a5047610f455e87b90f621d4c3ef883300f201ec86d839d07421b54314848d0b2e0f84372827909aa2abc409416f82de0c2c0108183047610f455e87b90ea6436c74e4183804240c20b7c6dd02de00b439b87b906162af430790c082df1b744b7415b81aa065a09ec15b027905ae06a807e82ab15340aa40c980060322017c08d032e00bc0354165811a06240854161811a042e291810a822724ac089400182d6000208fc01303a502c680f837d206d003600084a1001a05fc0038182801b00042508087032a003404b8b93010e00040ca800d0c26025e0468021200100360008195011a129404b80b10042003204bc001032a1284010901f00be058404b8023004205947418fc1023e04840058d8082cb008436481870151025e0108195012e07bc7e04161815e025e364802100e7183c81c400d834e0362000c001000e01cc0068097203d00360398001001a025e52986dd02ad003604b8087143e025c006802d0002001c0d0400d801a000204bc001000e023404b81611e2205943ee8cea82cb021c0469001003e07bc80b4161812e01cc04d80010c12001c043808d072a47d419a812d1f22058479a84bb1e710586845830b02c2007c6558cfb0df6321a0b0c57122361cd439884f310961e0c3da826b02ca39ac2de818509021f0204bc07300021824003808d072a407c7ce8f2f035e47d41859075025a341c3558da680e70004304800702c20004304809700e60004003808d1c263dcc788800702de451c81b40738002001c04380731f3a) (ReplayFast.packedGroup 6 0xec02280d50c0e000c1c7860501a2364c204803500710116000811c807f024400086070046000c1c78235003a00dc0c08cef006a44f480f818f206d00e6037805e804b181c0008f150046000c11a8037012229c40128cef01aa0182005c00b046a008c001803f099600e201fc1bb019616b201cc95b006d002e005901f005b00d4008400b800200b46c88235086200dc3ef90ef12fa000c0ac91f3001500de3d087b9038a00fc115402d8476008c016879d038a0a7c01c88390e7a00dc1b640398f3a07140e082e3087a1f6c1ce862904ee00e4398402d887a1d4486b8827189e01d4334822906da18a4898848f04de0c5c19d802d129e270c1719132805b10f4627826f091e1d2441e88470f261f2412d8b5f008e0fac3ef853b074100560009005020a3dc2005ccef001600ea008c02300070084000800301564052001c0151b5600b475b8011009a10cc2418045000501360268003800200440018007203e404c2198e9709ae3dca008c001000e013c80081932066404c74b84cd0002001c0c990330036404c001901f0022405a027c04d2086450c00080030e7200b48458f9101020c2c8838eb6809b000c026402781de282415880fd0bdd005601680150006009c026c16701ad009e8428015004e182c074804ba3860e0c1588112804f009c75b404582c6422a013d0430862135c7c84015800e4052008c60b071e001c002d13d206e220c14f81448007000c0038f7302ce3e5c3788003800200440038003002a404a001c011080a00140038193006605f4001801519d640046c78e97099611e4042861b0b6a043403b4015856a045c0198003027605f40c9860902ce055c8858bc5064e027c04e861b0b5d0046843802d000e4054202800502c600446558d110062342a008c01102c6422c264856f0d520c2c929855f07ce0f9447091791012007400f871f0dce435c434891b01460d1c0d5401182ea410a002c0210002001480f80ab0212035a002c001000a02ac07f811f002612cc02a4005800a400400881751f71004600890331ee63a5c000901317aa405a008cf73000a400400a86071d2e004478880ff1b1e046c14f824f0215004600080052002404c7b981151c2601b405640059d2e3dcc00090130996011481980051f7200440058d8f1bb6405a008ce130216405c0488011004d011680b800120260e4c0858e970c3205ec7b98031206e0a8c0cb895316d6019408640318ade0c2c038402f8026329a016c001004641f2014c4cb00a5008e01680290046184c0178e9d147e287c1c7903101223efc305819315ca44f4819901f02da40da017c167000200bc02580ab005a00a4011860f077a3b643918a3f143a02ec39d87310e5e1e7c0e5884f101e1d443a68a9d019a064c71990c52192133450c8b9921821b942ae8563078a2d7c32c80450872150a017c167005a0ef451780db01ad00b60008613005e0032014c001005200b4017c167139d00b6014860f005a059c695402d800200a405582c7005a03fc0178a3f024a3b0a017c029005e059c50e402d800200a44bc80aa8053184c6788e9d001a28fc50f8029022a407c06d8f788053184c6788e9d001a28fc50f838f1826303c70980290062364c05d8047015e182c89e903715ca00b2018c61301fe00c480f40478f721e844d780b906da2a841718315067609d2021c26313e10106216801f037900fe14f80378606045a018cf7901b60032017c001136202aa016c323203d006601a8068801f1bcc5ef9036801b409c000c021003200fc006808d009e00040088197012100360078001015e001c027800d203e1864709802f011a3de403c8041021623640328947206e252c3608f16801f00040578007009e0034018901e801b00bc0278001015e001c709802d080a003481990072062003c74e4031805a00c2017c04f000202bc003806a805b0004057802d009e001c30583950036407c3108139003244f481b80870286136415880011c2600bc0a982bd237e0c842788f790ee63c5a017c04f010e0592016c001015e182c238400f82b243ac88040018042013c818804f001e3efc027802d010e40cc0008051005e407c058813f00ce156c07d845b0616043a017c04f0002014401680872066003c202805f005e0a2c81b402f801e1014027802d010e185c07b82a1006e15ec81a84a1005e01fc38681a3000602dc0dc4037809e1c9c81a402d8002003c027802d02d22c6c01b840521fa103c02f804f02d2023c2b8801101cd00de02780f1005b0004016823b001e013c04684a5087a00dc06c81770ea6010c86d8e96805b0004027800f011a36346c78d810152014480f813f0116019c23a85730856115c24e815f123a00b425f8d65149e04bc0614043809e02346ba8f71006e3dca01fc04f2061003e023804f001e004c0e9800d0002010c305803f056201340d480e1042a0594504404d809e023402b4043809e003c00981d3001a011c000808d00860ac424f804d0352015e079810a809b004c0e9800d01c208540268059141204c45d58128808f013c007801303a60034819901f00020234023845100ba015c02180f7024e185c0d48215009a07642a7828708d20ff202ec04f011a405c6ca900900f23dea02bc04f206e1b9487e842f0d660d2c188832b064e29ec11d8041811a013c020810a808f)) (q (ReplayFast.packedGroup 5 0xe3c2668017000a33ca00bc011000e002400680152066004c00d8023000604ac709860b005a03b41c7801d02da012200ac00903260042009c0010022001c009800880230084004800d1f7d003e0078009001a0402007c023000600d400481930012008c001800f002a2c0400840158002001c009c00d204d00464328003067a0fbc1f8800d000e40dc00188010036182c000800701da15ac25f9033242e11640689031101a13a47c186e5110605541d6841f12e603e44f2400f800210ac0038009001a40cc011800301da182c0078459081a1fe488180d1023a2a642549036801f0024011800300022034278842b001a001c076860b023a2a640a49036801b0004007800d03f602ac30582630095003e0069207001d003600a80010156182c00882c900960004006400f80020044006c0ab0036006404c4009802200340078025004e00240008013005242ba009c0010052004c0158017047610f44b48d1e8057000471f4017802600a400b80011b7900a6014803c802f000400b91c302ce0b241678213009609042f185ff02c648942e88ac5056207cc0ec4029806a000400991c302ce0b3c1138213249e058c142882f11da233c2af82df21450026006800f004e07e40098029002607e41068011028e002405a81a4805308340fd8251007a010c15880eb060620bc88d4027802a003a009c09500250096006800f004a00ac0b38029004e3ab47578e5f019e13f4758856b107e0524404807d061639ca013c0250056004c00a8001005210140208023000624e40138a1902c63dd2013c00102ce470c1138213249e058c142906c8027470c009820f004d00ae000905702fe059c014905d20be418475580cf20c600c47c34029802200d482740258002415a00acdd30021003e0068007200e003400a800d001e001c012903300660ad40be8117060600ac26580291ce200bc6a880d3000500ae05086a1074215b43ed8f7b1aea435c55e40258046000c32787ed00b63dea00ac02d01d9003e0008007204d003600080ab00423d7c0008021033e02ac7db8fc1001a407c35d887a801b00d400080ab08dd002e818800b002a00dc006802d203e008c00181bb004a003c709805f154a00ac26283f3109232ea007c025001a00b480f8023000608d40dd800f00bd0096006802d203e008c00181bb004900de006802d203e008c00181bb026e0096012803b01aa1eec6c984f100be10d442e4025801a008c0018025206600dc3d080d104e62bc46784037804a40cc11a91ad01a100963038023000600e40998235006e441409b8025071e048c5338035227a1eec80f86d3206d00e601181bb007e) (q (ReplayFast.packedGroup 2 0x8c0018133002600b4076801b028a064c09b829f2066005481b8f171272007c6418ca703d2334200ac00922860042002c009001a0044003801b0046000c0958e13001e182c0998013005a03b41c78005194e44f400e8939206d0016004800d0022001c00a9033001e182c01180030266004c01680ed0036) (ReplayFast.packedGroup 1 0x210002002c0014001800a000405540058376000e0088007000a0024006800f0c16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34751 : (runProg 6 (evenMask 217) (s34751,get4 s34751 0) p34751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h52 h57 h67 h74 h77 h85 h89 h116 h118 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34751 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3680,Z7588,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z995,Z5220,Z995,Z995⟩,⟨(R Z1869 u116 116),Z6400,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2509 113),(R Z7079 u77 77),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3882,Z7780,Z283⟩,⟨(R u96 Z1236 96),Z5492,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2032 48),Z6717,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u51 Z3004 51),(R (R Z7201 u74 74) u77 77),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4812,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),(R (R Z5930 u52 52) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2210,(R Z6843 u118 118),Z2210,Z2210⟩,⟨(R Z3210 u118 118),Z7312,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z724,Z5063,Z724,Z724⟩,⟨(R u96 Z1652 96),(R Z6183 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2342,Z6946,Z2342,Z2342⟩,⟨Z3445,(R Z7444 u77 77),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3757,Z7609,(R u1 Z91 1)⟩,⟨(R Z1040 u116 116),Z5263,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1918,Z6534,Z1918,Z1918⟩,⟨Z2750,(R Z7132 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z307,Z4232,(R (R (R Z7803 u52 52) u116 116) u118 118),Z307⟩,⟨Z1322,Z5671,Z1322,Z1322⟩,⟨(R u112 Z2074 112),Z6745,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3056,(R Z7224 u74 74),Z3056,Z3056⟩⟩,⟨⟨(R Z536 u9 9),Z4887,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1534 32),(R Z6010 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2234,(R Z6864 u118 118),Z2234,Z2234⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7354,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z772 u77 77),Z5093,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6234 u77 77),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2376 112),(R Z6996 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3495,(R (R (R Z7468 u52 52) u77 77) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,Z3828,Z7734,Z161⟩,⟨Z1133,Z5290,Z1133,Z1133⟩,⟨Z1951,(R (R Z6580 u52 52) u116 116),Z1951,Z1951⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7153 u118 118),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R Z347 u67 67),Z4604,(R (R (R Z7835 u52 52) u116 116) u118 118),(R Z347 u67 67)⟩,⟨(R u89 Z1388 89),Z5746,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2138,Z6771,Z2138,Z2138⟩,⟨Z3121,(R Z7265 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z573,Z4939,Z573,Z573⟩,⟨(R u32 Z1577 32),(R Z6084 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2259 48),Z6892,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3333,Z7376,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5133,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u51 Z1771 51),(R Z6295 u77 77),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨Z2427,Z7019,Z2427,Z2427⟩,⟨Z3543,(R Z7496 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3863,(R (R Z7757 u52 52) u116 116),(R Z192 u67 67)⟩,⟨(R u119 Z1184 119),Z5368,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2004,Z6646,Z2004,Z2004⟩,⟨Z2984,(R Z7179 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z385,Z4758,Z385,Z385⟩,⟨(R u32 Z1420 32),Z5837,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,Z6799,Z2170,Z2170⟩,⟨(R Z3157 u121 121),(R (R Z7286 u74 74) u118 118),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5016,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1627 32),Z6138,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2306,(R Z6917 u77 77),Z2306,Z2306⟩,⟨Z3395,(R Z7401 u77 77),Z3395,Z3395⟩⟩,⟨⟨(R Z934 u81 81),Z5183,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1820,(R Z6340 u77 77),Z1820,Z1820⟩,⟨(R u112 Z2472 112),(R Z7050 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3641,Z7537,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3701,(R Z7592 u118 118),(R u65 Z28 65)⟩,⟨(R Z1015 u52 52),Z5236,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6415,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2557 113),(R (R Z7089 u52 52) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z4032,(R (R Z7785 u52 52) u116 116),Z289⟩,⟨(R u96 Z1244 96),Z5508,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z6724,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z3016 51),(R Z7207 u74 74),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z512,Z4849,Z512,Z512⟩,⟨Z1482,(R Z5962 u74 74),Z1482,Z1482⟩,⟨Z2218,(R (R Z6850 u52 52) u116 116),Z2218,Z2218⟩,⟨(R Z3235 u55 55),Z7317,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z738,Z5067,Z738,Z738⟩,⟨(R u96 Z1656 96),(R Z6198 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2346 u77 77),Z6952,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3451,(R (R Z7448 u77 77) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R Z7613 u118 118),(R u1 Z101 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5267,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1923,(R Z6550 u118 118),Z1923,Z1923⟩,⟨(R (R Z2757 u50 50) u53 53),Z7137,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z317,Z4348,(R Z7809 u118 118),Z317⟩,⟨(R Z1329 u25 25),Z5699,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6754 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3077 u52 52),(R Z7250 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z545,Z4906,Z545,Z545⟩,⟨(R u96 Z1548 96),(R Z6036 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2238,(R (R Z6871 u52 52) u116 116),Z2238,Z2238⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7359,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z777,Z5100,Z777,Z777⟩,⟨Z1754,Z6254,Z1754,Z1754⟩,⟨(R u112 Z2386 112),Z7002,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3510,(R (R (R (R Z7474 u52 52) u77 77) u116 116) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3832,Z7739,(R Z165 u2 2)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5303,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1963,(R (R Z6606 u52 52) u116 116),Z1963,Z1963⟩,⟨(R Z2866 u52 52),(R (R (R Z7158 u52 52) u116 116) u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z352 u67 67),Z4656,(R (R Z7842 u52 52) u116 116),(R Z352 u67 67)⟩,⟨(R u89 Z1397 89),Z5772,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2144,Z6776,Z2144,Z2144⟩,⟨Z3134,(R Z7270 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z591,Z4947,Z591,Z591⟩,⟨(R u32 Z1582 32),Z6100,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2273 112),Z6899,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3341,Z7381,Z3341,Z3341⟩⟩,⟨⟨Z921,Z5142,Z921,Z921⟩,⟨(R u51 Z1782 51),(R Z6310 u77 77),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2431 112),(R (R Z7025 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3613,Z7522,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3869,(R Z7762 u118 118),(R (R Z244 u77 77) u85 85)⟩,⟨(R Z1195 u85 85),Z5422,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2013 119),(R (R Z6664 u52 52) u116 116),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2988,(R (R Z7183 u74 74) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z400,Z4767,Z400,Z400⟩,⟨(R u32 Z1430 32),Z5852,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2185 u74 74),Z6808,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3165,(R Z7293 u77 77),Z3165,Z3165⟩⟩,⟨⟨Z676,Z5028,Z676,Z676⟩,⟨(R u32 Z1632 32),(R Z6150 u118 118),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2311,Z6923,Z2311,Z2311⟩,⟨Z3417,(R (R (R Z7405 u52 52) u77 77) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u51 Z943 51),Z5189,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1839 u52 52),Z6350,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2476 112),Z7059,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3652,Z7543,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3708,Z7597,(R u65 Z62 65)⟩,⟨Z1021,Z5248,Z1021,Z1021⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6426 u52 52) u116 116),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7100,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z295,Z4104,(R Z7790 u118 118),Z295⟩,⟨(R u89 Z1283 89),Z5583,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2058 112),Z6732,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3032,(R Z7212 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z520,Z4862,Z520,Z520⟩,⟨(R (R Z1516 u77 77) u85 85),Z5974,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2226,Z6855,Z2226,Z2226⟩,⟨(R u119 Z3252 119),Z7323,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z743,Z5071,Z743,Z743⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6210 u52 52) u74 74) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2352 48),Z6964,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3456,(R (R (R Z7455 u52 52) u77 77) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3787,(R (R (R Z7618 u52 52) u116 116) u118 118),Z141⟩,⟨(R u21 Z1098 21),Z5275,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1930,Z6568,Z1930,Z1930⟩,⟨(R u119 Z2827 119),Z7142,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R Z322 u5 5),Z4404,(R (R Z7820 u52 52) u116 116),(R Z322 u5 5)⟩,⟨(R u89 Z1338 89),Z5720,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2110,(R (R Z6759 u74 74) u118 118),Z2110,Z2110⟩,⟨(R Z3100 u116 116),(R Z7256 u74 74),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z559 u67 67),Z4914,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1558 96),Z6048,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2242,(R Z6876 u118 118),Z2242,Z2242⟩,⟨Z3321,Z7363,Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5106,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1758,(R (R Z6272 u52 52) u116 116),Z1758,Z1758⟩,⟨(R u48 Z2402 48),Z7007,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3517,(R (R Z7480 u77 77) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z184,Z3849,(R Z7743 u118 118),Z184⟩,⟨Z1148,Z5308,Z1148,Z1148⟩,⟨(R Z1973 u118 118),Z6618,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2958,(R Z7164 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z365,Z4732,Z365,Z365⟩,⟨(R u89 Z1401 89),Z5809,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2156,(R Z6780 u77 77),Z2156,Z2156⟩,⟨Z3145,(R Z7275 u74 74),Z3145,Z3145⟩⟩,⟨⟨(R Z614 u74 74),Z4973,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1602 96),(R Z6110 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2280 112),(R Z6904 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3375,(R (R Z7386 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z925,Z5146,Z925,Z925⟩,⟨(R Z1787 u33 33),(R Z6320 u77 77),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2435 112),(R (R Z7038 u74 74) u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3617,(R Z7526 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z263,Z3873,Z7769,Z263⟩,⟨(R u32 Z1210 32),Z5453,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2017 119),(R (R Z6672 u52 52) u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2992,(R (R Z7189 u74 74) u77 77),Z2992,Z2992⟩⟩,⟨⟨Z405,Z4775,Z405,Z405⟩,⟨(R u96 Z1444 96),Z5865,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,(R (R Z6812 u52 52) u116 116),Z2189,Z2189⟩,⟨Z3181,(R Z7299 u77 77),Z3181,Z3181⟩⟩,⟨⟨Z680,Z5048,Z680,Z680⟩,⟨(R u96 Z1644 96),Z6166,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2315,Z6931,Z2315,Z2315⟩,⟨Z3427,(R Z7413 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R Z957 u17 17),Z5202,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1846,Z6374,Z1846,Z1846⟩,⟨(R u112 Z2480 112),(R Z7068 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3660,(R Z7547 u118 118),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3719,Z7603,(R u65 Z68 65)⟩,⟨Z1036,Z5259,Z1036,Z1036⟩,⟨Z1906,(R Z6432 u118 118),Z1906,Z1906⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7128,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z299,Z4172,(R (R Z7797 u52 52) u116 116),Z299⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5639,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),Z6739,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7219 u74 74),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z530,Z4867,Z530,Z530⟩,⟨(R u32 Z1523 32),Z5998,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2230,Z6860,Z2230,Z2230⟩,⟨Z3260,(R Z7327 u118 118),Z3260,Z3260⟩⟩,⟨⟨Z767,Z5078,Z767,Z767⟩,⟨Z1723,(R Z6224 u74 74),Z1723,Z1723⟩,⟨(R u48 Z2362 48),Z6970,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,(R Z7460 u77 77),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z151,Z3817,(R Z7625 u118 118),Z151⟩,⟨(R u21 Z1104 21),Z5282,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1940,Z6574,Z1940,Z1940⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7147 u118 118),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z330,Z4512,(R Z7825 u118 118),Z330⟩,⟨Z1351,Z5738,Z1351,Z1351⟩,⟨(R Z2133 u121 121),Z6765,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z3105,(R (R Z7260 u74 74) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R Z564 u67 67),Z4926,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1573 32),Z6070,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2249 48),Z6885,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3326,Z7369,Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5122,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1762,Z6288,Z1762,Z1762⟩,⟨(R u48 Z2407 48),Z7014,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3524,Z7492,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3859,(R Z7749 u118 118),(R Z188 u67 67)⟩,⟨(R u21 Z1162 21),Z5345,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1977,(R (R Z6630 u52 52) u116 116),Z1977,Z1977⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7173 u74 74) u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z378,Z4745,Z378,Z378⟩,⟨Z1406,Z5815,Z1406,Z1406⟩,⟨Z2164,(R (R Z6788 u77 77) u118 118),Z2164,Z2164⟩,⟨(R Z3152 u121 121),(R (R (R Z7281 u52 52) u74 74) u116 116),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z622,Z5002,Z622,Z622⟩,⟨(R u96 Z1606 96),Z6120,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z6911 u52 52) u74 74) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3385,(R Z7391 u118 118),Z3385,Z3385⟩⟩,⟨⟨(R Z930 u81 81),Z5160,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z6328 u52 52) u77 77) u116 116),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),(R Z7045 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3632,Z7531,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3878,Z7774,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z5464,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,Z6708,Z2021,Z2021⟩,⟨(R Z2996 u121 121),(R (R Z7195 u74 74) u77 77),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z471,Z4799,Z471,Z471⟩,⟨(R u96 Z1451 96),Z5872,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2203,Z6817,Z2203,Z2203⟩,⟨(R Z3205 u118 118),(R Z7305 u77 77),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5058,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1648 96),(R (R Z6176 u74 74) u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2332,(R Z6937 u77 77),Z2332,Z2332⟩,⟨Z3437,(R (R (R Z7417 u52 52) u77 77) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5214,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1857,(R Z6384 u118 118),Z1857,Z1857⟩,⟨(R u112 Z2484 112),(R Z7074 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3666,(R (R Z7554 u52 52) u116 116),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3688,Z7589,(R u65 Z20 65)⟩,⟨Z1001,Z5229,Z1001,Z1001⟩,⟨(R Z1870 u116 116),Z6410,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2516 113),Z7085,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z3885,Z7781,Z286⟩,⟨(R u96 Z1238 96),Z5502,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2035 48),Z6718,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3006,(R Z7202 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4817,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1466,Z5954,Z1466,Z1466⟩,⟨Z2212,Z6846,Z2212,Z2212⟩,⟨Z3211,Z7313,Z3211,Z3211⟩⟩,⟨⟨Z735,Z5064,Z735,Z735⟩,⟨(R u96 Z1653 96),(R Z6184 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2343 u77 77),Z6949,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3446,(R Z7445 u77 77),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7610,(R u1 Z92 1)⟩,⟨(R Z1041 u116 116),Z5264,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1919,Z6538,Z1919,Z1919⟩,⟨Z2754,Z7134,Z2754,Z2754⟩⟩,⟨⟨Z308,Z4236,(R (R Z7805 u52 52) u116 116),Z308⟩,⟨Z1323,Z5679,Z1323,Z1323⟩,⟨(R u112 Z2076 112),Z6746,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3073 u52 52),(R Z7225 u74 74),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R Z538 u9 9),Z4900,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1535 32),Z6020,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2235,Z6866,Z2235,Z2235⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7355,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z773 u77 77),Z5094,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1749,(R Z6236 u77 77),Z1749,Z1749⟩,⟨(R u112 Z2377 112),Z6999,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3496,(R (R Z7469 u77 77) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3829,(R (R Z7735 u52 52) u116 116),(R Z162 u2 2)⟩,⟨Z1138,Z5292,Z1138,Z1138⟩,⟨Z1954,(R Z6582 u118 118),Z1954,Z1954⟩,⟨Z2840,Z7155,Z2840,Z2840⟩⟩,⟨⟨(R Z348 u67 67),Z4620,(R (R (R Z7836 u52 52) u116 116) u118 118),(R Z348 u67 67)⟩,⟨(R u89 Z1390 89),Z5749,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2140,Z6772,Z2140,Z2140⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7266 u52 52) u74 74) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z579,Z4940,Z579,Z579⟩,⟨(R u32 Z1578 32),Z6092,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2260 48),Z6893,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3335,(R (R Z7377 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5137,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1772,(R Z6296 u77 77),Z1772,Z1772⟩,⟨(R u112 Z2428 112),Z7021,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3564,Z7498,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3864,(R (R Z7758 u52 52) u116 116),(R u65 Z221 65)⟩,⟨(R u119 Z1192 119),Z5375,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2006 119),(R (R (R Z6654 u52 52) u116 116) u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2985,(R Z7180 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z386,Z4760,Z386,Z386⟩,⟨(R u32 Z1424 32),Z5841,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,(R (R Z6800 u52 52) u116 116),Z2176,Z2176⟩,⟨Z3158,(R Z7290 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5019,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),Z6142,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2307,Z6918,Z2307,Z2307⟩,⟨Z3397,(R Z7402 u77 77),Z3397,Z3397⟩⟩,⟨⟨Z936,Z5184,Z936,Z936⟩,⟨Z1822,(R Z6342 u77 77),Z1822,Z1822⟩,⟨(R u112 Z2473 112),(R Z7053 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3642,Z7538,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3703,Z7594,(R u65 Z30 65)⟩,⟨Z1016,Z5237,Z1016,Z1016⟩,⟨(R (R Z1893 u5 5) u33 33),Z6418,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2558 113),(R Z7090 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z4068,(R (R Z7786 u52 52) u116 116),Z292⟩,⟨(R u96 Z1245 96),Z5511,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R (R Z6725 u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z3017 51),(R Z7208 u74 74),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z517,Z4854,Z517,Z517⟩,⟨(R u21 Z1486 21),(R Z5964 u74 74),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2219,(R Z6851 u118 118),Z2219,Z2219⟩,⟨(R Z3236 u55 55),Z7318,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z739,Z5068,Z739,Z739⟩,⟨(R u96 Z1657 96),(R Z6202 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2347 u77 77),(R (R Z6953 u52 52) u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3452,(R Z7452 u77 77),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,Z7615,(R u1 Z102 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5270,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1924,(R Z6552 u118 118),Z1924,Z1924⟩,⟨(R (R Z2759 u50 50) u53 53),Z7138,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z318,Z4376,(R Z7810 u118 118),Z318⟩,⟨Z1333,Z5704,Z1333,Z1333⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6755 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3078 u52 52),(R (R (R Z7251 u52 52) u74 74) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z548,Z4910,Z548,Z548⟩,⟨(R u96 Z1549 96),(R Z6042 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2239,(R (R Z6872 u52 52) u116 116),Z2239,Z2239⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7360,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5101,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1755,Z6258,Z1755,Z1755⟩,⟨(R u112 Z2387 112),(R (R Z7003 u52 52) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3512,(R (R (R Z7476 u52 52) u77 77) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z179,Z3842,Z7740,Z179⟩,⟨(R (R Z1145 u85 85) u118 118),Z5304,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1968,(R (R Z6608 u52 52) u116 116),Z1968,Z1968⟩,⟨(R u119 Z2876 119),(R (R Z7160 u52 52) u116 116),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z353,Z4664,(R Z7847 u118 118),Z353⟩,⟨(R u89 Z1398 89),Z5785,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2145,Z6777,Z2145,Z2145⟩,⟨Z3135,(R Z7271 u74 74),Z3135,Z3135⟩⟩,⟨⟨Z600,Z4953,Z600,Z600⟩,⟨(R u96 Z1599 96),(R Z6102 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2274 112),Z6900,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3351,Z7382,Z3351,Z3351⟩⟩,⟨⟨Z922,Z5143,Z922,Z922⟩,⟨Z1783,(R Z6314 u77 77),Z1783,Z1783⟩,⟨(R u112 Z2432 112),(R (R Z7026 u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3614,Z7523,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z247,Z3870,Z7766,Z247⟩,⟨(R u32 Z1203 32),Z5436,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2014,(R (R Z6666 u52 52) u116 116),Z2014,Z2014⟩,⟨Z2989,(R Z7185 u74 74),Z2989,Z2989⟩⟩,⟨⟨Z401,Z4769,Z401,Z401⟩,⟨(R u32 Z1431 32),Z5859,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2186 u74 74),Z6809,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3167,(R Z7294 u77 77),Z3167,Z3167⟩⟩,⟨⟨Z677,Z5030,Z677,Z677⟩,⟨(R u32 Z1636 32),Z6158,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2312,Z6925,Z2312,Z2312⟩,⟨Z3418,(R (R Z7406 u77 77) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u51 Z946 51),Z5192,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z1843 u52 52),Z6362,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2477 112),Z7060,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3654,Z7544,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3712,Z7598,(R u65 Z64 65)⟩,⟨Z1023,Z5253,Z1023,Z1023⟩,⟨Z1899,(R (R Z6427 u52 52) u116 116),Z1899,Z1899⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7101 u52 52) u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z296,Z4124,Z7794,Z296⟩,⟨(R u89 Z1292 89),Z5597,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u112 Z2061 112),(R Z6733 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3035,(R Z7213 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z521,Z4863,Z521,Z521⟩,⟨Z1519,Z5978,Z1519,Z1519⟩,⟨Z2227,Z6856,Z2227,Z2227⟩,⟨(R u119 Z3254 119),Z7324,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z747,Z5072,Z747,Z747⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6212 u52 52) u74 74) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2359 48),(R (R Z6965 u52 52) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3460,(R (R Z7456 u77 77) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3810,(R (R Z7620 u52 52) u116 116),Z146⟩,⟨(R u21 Z1101 21),Z5277,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1931,Z6570,Z1931,Z1931⟩,⟨(R u119 Z2828 119),Z7144,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R Z323 u5 5),Z4448,(R (R Z7821 u52 52) u116 116),(R Z323 u5 5)⟩,⟨(R u89 Z1340 89),Z5723,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2113,(R Z6762 u74 74),Z2113,Z2113⟩,⟨Z3101,(R Z7257 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R Z560 u67 67),Z4916,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),Z6050,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2243 48),Z6881,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3322,(R (R Z7364 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5107,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1759,(R Z6274 u118 118),Z1759,Z1759⟩,⟨(R u48 Z2403 48),Z7008,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3519,(R (R Z7482 u77 77) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z185,Z3852,Z7746,Z185⟩,⟨(R u21 Z1151 21),Z5309,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1974 u118 118),Z6622,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2959,(R Z7165 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z372,Z4736,Z372,Z372⟩,⟨(R u89 Z1402 89),Z5811,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2158,(R Z6784 u77 77),Z2158,Z2158⟩,⟨Z3146,(R Z7276 u74 74),Z3146,Z3146⟩⟩,⟨⟨Z616,Z4981,Z616,Z616⟩,⟨(R u96 Z1603 96),(R Z6112 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2281 112),(R Z6908 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3378,(R (R Z7387 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z926,Z5147,Z926,Z926⟩,⟨Z1796,(R Z6322 u77 77),Z1796,Z1796⟩,⟨(R u112 Z2436 112),(R Z7039 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3618,Z7528,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z267,Z3874,(R (R Z7770 u52 52) u116 116),Z267⟩,⟨(R u32 Z1216 32),Z5455,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2018,(R Z6680 u118 118),Z2018,Z2018⟩,⟨(R Z2993 u121 121),(R (R Z7192 u74 74) u77 77),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4778,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1445 96),Z5868,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,(R Z6813 u118 118),Z2193,Z2193⟩,⟨Z3182,(R Z7300 u77 77),Z3182,Z3182⟩⟩,⟨⟨Z694,Z5049,Z694,Z694⟩,⟨(R u96 Z1645 96),Z6168,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2326,(R Z6932 u77 77),Z2326,Z2326⟩,⟨Z3433,(R Z7414 u77 77),Z3433,Z3433⟩⟩,⟨⟨Z967,Z5203,Z967,Z967⟩,⟨Z1848,(R (R Z6378 u52 52) u116 116),Z1848,Z1848⟩,⟨(R u112 Z2481 112),(R Z7069 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3661,Z7550,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3722,Z7604,(R u65 Z71 65)⟩,⟨(R Z1037 u116 116),Z5260,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1907,Z6440,Z1907,Z1907⟩,⟨(R u113 Z2724 113),Z7129,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z300,Z4200,(R Z7798 u118 118),Z300⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5649,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z6741,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7220 u74 74),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z531,Z4868,Z531,Z531⟩,⟨(R u32 Z1531 32),Z6002,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2231,Z6861,Z2231,Z2231⟩,⟨Z3264,Z7330,Z3264,Z3264⟩⟩,⟨⟨Z768,Z5083,Z768,Z768⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6226 u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6992,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3488,(R Z7461 u77 77),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z158,Z3823,Z7630,Z158⟩,⟨(R u21 Z1105 21),Z5283,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1942,(R (R Z6577 u52 52) u116 116),Z1942,Z1942⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7149,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z336,Z4528,(R Z7826 u118 118),Z336⟩,⟨(R Z1359 u74 74),Z5743,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2134 u121 121),Z6766,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z3108,(R Z7262 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z565,Z4927,Z565,Z565⟩,⟨(R u32 Z1574 32),(R (R Z6078 u52 52) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2253 48),(R Z6886 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3327,Z7370,Z3327,Z3327⟩⟩,⟨⟨Z883,Z5127,Z883,Z883⟩,⟨Z1763,Z6290,Z1763,Z1763⟩,⟨(R u48 Z2408 48),Z7015,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3525,Z7493,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3860,Z7753,(R Z189 u67 67)⟩,⟨(R Z1173 u55 55),Z5357,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1988,(R (R Z6632 u52 52) u116 116),Z1988,Z1988⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7174 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z379,Z4751,Z379,Z379⟩,⟨Z1411,Z5816,Z1411,Z1411⟩,⟨Z2165,(R Z6790 u77 77),Z2165,Z2165⟩,⟨(R Z3153 u121 121),(R (R (R Z7282 u52 52) u74 74) u116 116),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z628,Z5007,Z628,Z628⟩,⟨(R u96 Z1607 96),Z6130,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2295,(R (R Z6912 u74 74) u118 118),Z2295,Z2295⟩,⟨Z3392,Z7396,Z3392,Z3392⟩⟩,⟨⟨(R Z931 u81 81),Z5164,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6330 u77 77) u118 118),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),(R Z7046 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3635,Z7532,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3879,Z7775,(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),Z5479,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2022 119),Z6713,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2997 u121 121),(R (R (R (R Z7196 u52 52) u74 74) u77 77) u116 116),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z472,Z4803,Z472,Z472⟩,⟨(R u96 Z1452 96),Z5883,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2204,Z6839,Z2204,Z2204⟩,⟨(R Z3206 u118 118),Z7307,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5059,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1649 96),(R Z6178 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2333,(R Z6939 u77 77),Z2333,Z2333⟩,⟨Z3439,(R (R Z7418 u77 77) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5215,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1859,Z6392,Z1859,Z1859⟩,⟨(R u112 Z2485 112),(R Z7075 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3668,(R (R Z7555 u52 52) u116 116),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3697,Z7590,(R u65 Z21 65)⟩,⟨Z1010,Z5230,Z1010,Z1010⟩,⟨Z1871,Z6413,Z1871,Z1871⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z7087,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩⟩,⟨⟨Z287,Z3886,(R (R (R Z7782 u52 52) u116 116) u118 118),Z287⟩,⟨(R u96 Z1241 96),Z5505,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),Z6721,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u51 Z3007 51),(R Z7205 u74 74),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4828,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u21 Z1474 21),Z5956,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2214,Z6847,Z2214,Z2214⟩,⟨(R Z3233 u55 55),(R (R Z7314 u52 52) u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z736,Z5065,Z736,Z736⟩,⟨(R u96 Z1654 96),(R Z6194 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2344 u77 77),Z6950,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3447,(R Z7446 u77 77),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,Z7611,(R u1 Z99 1)⟩,⟨(R u21 Z1044 21),Z5265,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1920,(R (R Z6546 u52 52) u116 116),Z1920,Z1920⟩,⟨(R (R Z2755 u50 50) u53 53),Z7135,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z4288,(R (R Z7806 u52 52) u116 116),Z309⟩,⟨Z1326,Z5692,Z1326,Z1326⟩,⟨Z2083,(R Z6748 u74 74),Z2083,Z2083⟩,⟨(R Z3074 u52 52),(R Z7226 u74 74),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z542,Z4903,Z542,Z542⟩,⟨(R u96 Z1546 96),Z6022,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2236,Z6868,Z2236,Z2236⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7356 u52 52) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z774 u77 77),Z5095,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1750,Z6238,Z1750,Z1750⟩,⟨(R u112 Z2378 112),Z7000,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3500,(R Z7471 u77 77),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3830,(R Z7736 u118 118),(R Z163 u2 2)⟩,⟨(R Z1142 u85 85),Z5293,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1955,Z6594,Z1955,Z1955⟩,⟨(R Z2864 u55 55),Z7156,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z349 u67 67),Z4632,(R (R Z7840 u52 52) u116 116),(R Z349 u67 67)⟩,⟨Z1394,Z5752,Z1394,Z1394⟩,⟨Z2141,(R (R Z6773 u52 52) u116 116),Z2141,Z2141⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7267 u74 74) u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z588,Z4942,Z588,Z588⟩,⟨(R u32 Z1579 32),Z6094,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2261 48),(R (R Z6895 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3337,(R Z7378 u118 118),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5140,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u51 Z1773 51),(R Z6298 u77 77),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2429 112),(R (R (R Z7022 u52 52) u116 116) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3566,Z7499,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3866,(R Z7760 u118 118),(R u65 Z227 65)⟩,⟨(R u119 Z1193 119),Z5414,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2009 119),(R (R (R Z6656 u52 52) u116 116) u118 118),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2986,(R Z7181 u74 74),Z2986,Z2986⟩⟩,⟨⟨Z389,Z4761,Z389,Z389⟩,⟨(R u32 Z1425 32),Z5849,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2179,(R Z6801 u118 118),Z2179,Z2179⟩,⟨Z3163,(R Z7291 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5020,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),(R (R Z6146 u52 52) u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2308,Z6919,Z2308,Z2308⟩,⟨Z3399,(R Z7403 u77 77),Z3399,Z3399⟩⟩,⟨⟨Z941,Z5185,Z941,Z941⟩,⟨Z1831,(R Z6346 u77 77),Z1831,Z1831⟩,⟨(R u112 Z2474 112),Z7055,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3644,Z7539,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3704,Z7595,(R u65 Z32 65)⟩,⟨Z1017,Z5242,Z1017,Z1017⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6421,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2574 u116 116) u118 118),Z7097,(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨Z293,Z4072,(R Z7788 u118 118),Z293⟩,⟨(R u96 Z1247 96),Z5537,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6730,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3022 u57 57),(R (R (R Z7209 u52 52) u74 74) u116 116),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z518,Z4859,Z518,Z518⟩,⟨(R u89 Z1499 89),Z5966,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2223,Z6853,Z2223,Z2223⟩,⟨(R u119 Z3248 119),Z7319,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z740,Z5069,Z740,Z740⟩,⟨(R u96 Z1658 96),(R Z6206 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2349 48),Z6961,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3454,(R Z7453 u77 77),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,Z7616,(R u1 Z103 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5271,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1925,Z6562,Z1925,Z1925⟩,⟨(R u119 Z2821 119),(R (R Z7139 u52 52) u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z320,Z4396,Z7816,Z320⟩,⟨(R u89 Z1335 89),Z5706,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6756 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3081,(R (R Z7252 u74 74) u118 118),Z3081,Z3081⟩⟩,⟨⟨Z550,Z4911,Z550,Z550⟩,⟨(R u96 Z1556 96),(R Z6044 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2240,(R (R Z6873 u52 52) u116 116),Z2240,Z2240⟩,⟨Z3317,Z7361,Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5104,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1756,Z6262,Z1756,Z1756⟩,⟨(R u112 Z2388 112),(R Z7004 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3514,(R (R (R Z7477 u52 52) u77 77) u116 116),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z180,Z3847,Z7741,Z180⟩,⟨(R (R Z1146 u85 85) u118 118),Z5305,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1971 u118 118),(R Z6610 u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z7161 u52 52) u116 116),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z354,Z4680,(R Z7848 u118 118),Z354⟩,⟨(R u89 Z1399 89),Z5788,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2146,Z6778,Z2146,Z2146⟩,⟨Z3139,(R (R (R Z7272 u52 52) u74 74) u116 116),Z3139,Z3139⟩⟩,⟨⟨(R Z612 u74 74),Z4957,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1600 96),(R Z6104 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2275 112),(R Z6901 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3352,(R (R (R Z7383 u52 52) u116 116) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z923,Z5144,Z923,Z923⟩,⟨(R u51 Z1784 51),(R Z6316 u77 77),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2433 112),(R Z7030 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3615,Z7524,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z261,Z3871,Z7767,Z261⟩,⟨(R u32 Z1206 32),Z5440,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2015 119),(R (R Z6668 u52 52) u116 116),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2990,(R Z7186 u74 74),Z2990,Z2990⟩⟩,⟨⟨Z403,Z4773,Z403,Z403⟩,⟨(R u32 Z1432 32),Z5860,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2187 u74 74),Z6810,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3176,(R Z7297 u77 77),Z3176,Z3176⟩⟩,⟨⟨Z678,Z5040,Z678,Z678⟩,⟨(R u32 Z1642 32),Z6160,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2313,(R (R Z6926 u52 52) u116 116),Z2313,Z2313⟩,⟨Z3420,(R Z7408 u77 77),Z3420,Z3420⟩⟩,⟨⟨(R u51 Z954 51),Z5196,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1844 u52 52),Z6366,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2478 112),(R (R Z7062 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3656,Z7545,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3715,(R (R Z7599 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z1027,Z5257,Z1027,Z1027⟩,⟨Z1901,(R (R Z6428 u52 52) u116 116),Z1901,Z1901⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),Z7104,(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩⟩,⟨⟨Z297,Z4148,Z7795,Z297⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5603,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u112 Z2064 112),Z6735,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3044,(R Z7217 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z522,Z4865,Z522,Z522⟩,⟨(R u32 Z1520 32),Z5990,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2228,(R (R Z6857 u52 52) u116 116),Z2228,Z2228⟩,⟨(R u119 Z3255 119),Z7325,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z748,Z5075,Z748,Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6215 u74 74) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2360 48),(R Z6966 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3462,(R Z7458 u77 77),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z147,Z3813,(R (R Z7621 u52 52) u116 116),Z147⟩,⟨(R u21 Z1102 21),Z5278,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1934,Z6571,Z1934,Z1934⟩,⟨(R u119 Z2829 119),Z7145,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R Z326 u5 5),Z4488,(R (R Z7822 u52 52) u116 116),(R Z326 u5 5)⟩,⟨(R u89 Z1342 89),Z5732,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2116,(R Z6763 u74 74),Z2116,Z2116⟩,⟨(R Z3103 u116 116),(R Z7258 u74 74),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z562 u67 67),Z4921,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),Z6062,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2247 48),Z6882,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3323,(R Z7365 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5108,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1760,Z6284,Z1760,Z1760⟩,⟨(R u48 Z2404 48),(R (R Z7010 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3521,(R Z7487 u77 77),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z186,Z3854,Z7747,Z186⟩,⟨(R u21 Z1159 21),Z5312,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z1975 u118 118),Z6628,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2962,(R Z7166 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z374,Z4741,Z374,Z374⟩,⟨Z1403,Z5813,Z1403,Z1403⟩,⟨Z2159,(R Z6786 u77 77),Z2159,Z2159⟩,⟨Z3147,(R (R (R (R Z7278 u52 52) u74 74) u116 116) u118 118),Z3147,Z3147⟩⟩,⟨⟨(R Z617 u74 74),Z4992,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1604 96),Z6114,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2285 112),(R Z6909 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3380,(R Z7389 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z927,Z5148,Z927,Z927⟩,⟨(R Z1812 u115 115),(R Z6324 u77 77),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2437 112),(R Z7043 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3619,Z7529,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3875,(R Z7771 u118 118),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z5459,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2019 119),(R Z6688 u118 118),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2994 u121 121),(R (R Z7193 u74 74) u77 77),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4779,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1446 96),Z5870,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2201,Z6815,Z2201,Z2201⟩,⟨Z3184,(R (R (R Z7301 u52 52) u77 77) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z695,Z5053,Z695,Z695⟩,⟨(R u96 Z1646 96),(R Z6170 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2327,(R Z6933 u77 77),Z2327,Z2327⟩,⟨Z3434,(R Z7415 u77 77),Z3434,Z3434⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5211,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1851,(R (R Z6380 u52 52) u116 116),Z1851,Z1851⟩,⟨(R u112 Z2482 112),(R Z7072 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3663,Z7551,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3724,Z7605,(R u1 Z89 1)⟩,⟨(R Z1038 u116 116),Z5261,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1911,Z6446,Z1911,Z1911⟩,⟨Z2748,Z7130,Z2748,Z2748⟩⟩,⟨⟨Z305,Z4204,Z7801,Z305⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5652,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),(R (R Z6742 u52 52) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3050 u115 115),(R (R (R Z7221 u52 52) u74 74) u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z533 u9 9),Z4869,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1532 32),(R (R Z6006 u52 52) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2232,Z6862,Z2232,Z2232⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7331,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z769,Z5089,Z769,Z769⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6230 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6994,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3491,(R (R (R Z7462 u52 52) u77 77) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3826,Z7632,Z159⟩,⟨Z1114,Z5284,Z1114,Z1114⟩,⟨Z1943,(R (R Z6578 u52 52) u116 116),Z1943,Z1943⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7151,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z341,Z4532,Z7832,Z341⟩,⟨Z1360,Z5744,Z1360,Z1360⟩,⟨(R Z2135 u121 121),Z6769,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z3109,(R Z7263 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z567,Z4931,Z567,Z567⟩,⟨(R u32 Z1575 32),(R (R Z6080 u52 52) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2254 48),Z6887,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3328,(R (R Z7371 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z894,Z5128,Z894,Z894⟩,⟨Z1765,(R Z6293 u77 77),Z1765,Z1765⟩,⟨(R u48 Z2410 48),(R (R Z7016 u52 52) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3528,Z7494,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3861,(R (R (R Z7754 u52 52) u116 116) u118 118),(R Z190 u67 67)⟩,⟨Z1180,Z5362,Z1180,Z1180⟩,⟨Z1990,(R Z6634 u118 118),Z1990,Z1990⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7175 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z380,Z4754,Z380,Z380⟩,⟨Z1413,Z5834,Z1413,Z1413⟩,⟨Z2167,Z6793,Z2167,Z2167⟩,⟨(R Z3154 u121 121),(R (R Z7284 u74 74) u118 118),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z634,Z5014,Z634,Z634⟩,⟨(R u96 Z1608 96),Z6132,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2301,(R Z6914 u74 74),Z2301,Z2301⟩,⟨Z3393,Z7397,Z3393,Z3393⟩⟩,⟨⟨(R Z932 u81 81),Z5172,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1818,(R (R Z6332 u77 77) u118 118),Z1818,Z1818⟩,⟨(R u48 Z2466 48),(R (R (R Z7047 u52 52) u74 74) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3637,(R (R Z7533 u52 52) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z276,Z3880,(R (R Z7776 u52 52) u116 116),Z276⟩,⟨(R u96 Z1232 96),Z5480,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2023 119),(R Z6714 u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2998,(R (R (R Z7197 u74 74) u77 77) u118 118),Z2998,Z2998⟩⟩,⟨⟨Z475,Z4805,Z475,Z475⟩,⟨(R u96 Z1456 96),(R Z5887 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2205,Z6841,Z2205,Z2205⟩,⟨Z3207,Z7310,Z3207,Z3207⟩⟩,⟨⟨(R Z721 u77 77),Z5060,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1650 96),(R Z6180 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2335,(R (R (R Z6940 u52 52) u77 77) u116 116),Z2335,Z2335⟩,⟨Z3441,(R Z7421 u77 77),Z3441,Z3441⟩⟩,⟨⟨Z989,Z5217,Z989,Z989⟩,⟨(R Z1865 u116 116),Z6394,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2487 112),(R (R (R Z7076 u52 52) u77 77) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3670,(R (R Z7556 u52 52) u116 116),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3699,(R (R Z7591 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R Z1014 u52 52),Z5233,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1873,Z6414,Z1873,Z1873⟩,⟨(R u113 Z2556 113),Z7088,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,Z4028,(R (R Z7784 u52 52) u116 116),Z288⟩,⟨(R u96 Z1242 96),Z5506,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),Z6722,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3009,(R Z7206 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4848,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1476,Z5958,Z1476,Z1476⟩,⟨Z2217,Z6848,Z2217,Z2217⟩,⟨Z3234,(R Z7315 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z737,Z5066,Z737,Z737⟩,⟨(R u96 Z1655 96),(R Z6196 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2345 u77 77),Z6951,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3449,(R (R (R Z7447 u52 52) u77 77) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R (R Z7612 u52 52) u116 116),(R u1 Z100 1)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5266,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1922,(R (R Z6548 u52 52) u116 116),Z1922,Z1922⟩,⟨(R (R Z2756 u50 50) u53 53),Z7136,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z4344,(R (R Z7807 u52 52) u116 116),Z310⟩,⟨Z1327,Z5697,Z1327,Z1327⟩,⟨Z2084,(R Z6751 u74 74),Z2084,Z2084⟩,⟨Z3075,(R Z7248 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z544,Z4904,Z544,Z544⟩,⟨(R u96 Z1547 96),Z6030,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2237,(R (R (R Z6869 u52 52) u116 116) u118 118),Z2237,Z2237⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7357 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z775,Z5098,Z775,Z775⟩,⟨Z1752,Z6242,Z1752,Z1752⟩,⟨(R u112 Z2385 112),Z7001,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3505,(R Z7473 u77 77),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3831,Z7738,(R Z164 u2 2)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5298,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1957,Z6598,Z1957,Z1957⟩,⟨(R (R Z2865 u52 52) u55 55),Z7157,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R Z351 u67 67),Z4652,(R (R Z7841 u52 52) u116 116),(R Z351 u67 67)⟩,⟨Z1396,Z5760,Z1396,Z1396⟩,⟨Z2143,(R Z6774 u118 118),Z2143,Z2143⟩,⟨Z3133,(R Z7269 u74 74),Z3133,Z3133⟩⟩,⟨⟨Z590,Z4946,Z590,Z590⟩,⟨(R u32 Z1580 32),Z6098,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2269 112),(R Z6896 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3339,Z7380,Z3339,Z3339⟩⟩,⟨⟨Z920,Z5141,Z920,Z920⟩,⟨(R u51 Z1775 51),(R Z6300 u77 77),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2430 112),(R (R Z7024 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3572,Z7500,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3868,(R Z7761 u118 118),(R u65 Z233 65)⟩,⟨(R u119 Z1194 119),Z5417,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2010,(R (R Z6662 u52 52) u116 116),Z2010,Z2010⟩,⟨Z2987,(R (R (R Z7182 u52 52) u74 74) u116 116),Z2987,Z2987⟩⟩,⟨⟨Z392,Z4763,Z392,Z392⟩,⟨(R u32 Z1426 32),Z5850,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2184 u74 74),Z6804,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3164,(R Z7292 u74 74),Z3164,Z3164⟩⟩,⟨⟨Z671,Z5022,Z671,Z671⟩,⟨(R u32 Z1631 32),(R (R Z6148 u52 52) u116 116),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2310,Z6922,Z2310,Z2310⟩,⟨Z3412,(R Z7404 u77 77),Z3412,Z3412⟩⟩,⟨⟨Z942,Z5186,Z942,Z942⟩,⟨Z1833,(R Z6348 u77 77),Z1833,Z1833⟩,⟨(R u112 Z2475 112),Z7058,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3651,(R (R Z7540 u52 52) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3706,Z7596,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1018,Z5247,Z1018,Z1018⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6425 u52 52) u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7099,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z294,Z4096,(R Z7789 u118 118),Z294⟩,⟨(R u89 Z1281 89),Z5572,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2050 48),(R Z6731 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3031,(R (R Z7210 u74 74) u118 118),Z3031,Z3031⟩⟩,⟨⟨Z519,Z4861,Z519,Z519⟩,⟨(R u89 Z1505 89),(R Z5970 u77 77),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2224,Z6854,Z2224,Z2224⟩,⟨(R u119 Z3251 119),Z7322,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z741,Z5070,Z741,Z741⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6208 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2351 48),Z6962,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3455,(R Z7454 u77 77),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,Z7617,(R u1 Z104 1)⟩,⟨Z1095,Z5272,Z1095,Z1095⟩,⟨Z1927,Z6566,Z1927,Z1927⟩,⟨(R u119 Z2822 119),(R Z7140 u118 118),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z321 u5 5),Z4400,(R (R (R Z7818 u52 52) u116 116) u118 118),(R Z321 u5 5)⟩,⟨(R u89 Z1337 89),Z5707,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6758 u52 52) u74 74) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3082,(R Z7255 u74 74),Z3082,Z3082⟩⟩,⟨⟨Z557,Z4912,Z557,Z557⟩,⟨(R u96 Z1557 96),Z6046,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2241,(R Z6875 u118 118),Z2241,Z2241⟩,⟨Z3319,Z7362,Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5105,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1757,(R (R Z6270 u52 52) u116 116),Z1757,Z1757⟩,⟨(R u112 Z2389 112),Z7006,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3515,(R (R (R Z7478 u52 52) u77 77) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z181,Z3848,(R (R Z7742 u52 52) u116 116),Z181⟩,⟨(R Z1147 u118 118),Z5306,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1972,(R Z6612 u118 118),Z1972,Z1972⟩,⟨Z2946,(R (R Z7162 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z357,Z4720,Z7852,Z357⟩,⟨(R u89 Z1400 89),Z5799,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2153,(R Z6779 u77 77),Z2153,Z2153⟩,⟨Z3141,(R (R Z7273 u74 74) u118 118),Z3141,Z3141⟩⟩,⟨⟨(R Z613 u74 74),Z4959,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1601 96),Z6106,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2279 112),(R Z6903 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3372,(R (R Z7385 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z924,Z5145,Z924,Z924⟩,⟨(R u51 Z1785 51),(R Z6318 u77 77),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2434 112),Z7035,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3616,(R (R Z7525 u52 52) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z262,Z3872,Z7768,Z262⟩,⟨(R u32 Z1209 32),Z5441,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,(R (R Z6670 u52 52) u116 116),Z2016,Z2016⟩,⟨Z2991,(R (R Z7188 u74 74) u77 77),Z2991,Z2991⟩⟩,⟨⟨Z404,Z4774,Z404,Z404⟩,⟨(R u96 Z1440 96),Z5862,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2188 u74 74),Z6811,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3179,(R Z7298 u77 77),Z3179,Z3179⟩⟩,⟨⟨Z679,Z5042,Z679,Z679⟩,⟨(R u96 Z1643 96),Z6162,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2314,Z6930,Z2314,Z2314⟩,⟨Z3424,(R Z7410 u77 77),Z3424,Z3424⟩⟩,⟨⟨(R u51 Z955 51),Z5198,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1845,Z6370,Z1845,Z1845⟩,⟨(R u112 Z2479 112),Z7066,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3658,(R (R Z7546 u52 52) u116 116),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3716,(R Z7600 u118 118),(R u65 Z67 65)⟩,⟨Z1029,Z5258,Z1029,Z1029⟩,⟨Z1905,(R Z6430 u118 118),Z1905,Z1905⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7106,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z298,Z4164,Z7796,Z298⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5624,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),Z6738,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7218 u74 74),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z529,Z4866,Z529,Z529⟩,⟨(R u32 Z1522 32),Z5994,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2229,(R Z6858 u118 118),Z2229,Z2229⟩,⟨Z3256,(R (R Z7326 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨Z749,Z5077,Z749,Z749⟩,⟨Z1712,(R (R Z6216 u74 74) u118 118),Z1712,Z1712⟩,⟨(R u48 Z2361 48),Z6969,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3463,(R Z7459 u77 77),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z148,Z3816,(R (R Z7622 u52 52) u116 116),Z148⟩,⟨(R u21 Z1103 21),Z5280,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1937,Z6572,Z1937,Z1937⟩,⟨(R u119 Z2833 119),(R (R Z7146 u52 52) u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z329,Z4492,(R Z7824 u118 118),Z329⟩,⟨Z1348,Z5733,Z1348,Z1348⟩,⟨(R Z2130 u121 121),(R Z6764 u77 77),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z3104 u116 116),(R (R (R Z7259 u52 52) u74 74) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z563 u67 67),Z4923,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1572,Z6066,Z1572,Z1572⟩,⟨(R u48 Z2248 48),Z6883,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3325,Z7368,Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5116,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1761,Z6286,Z1761,Z1761⟩,⟨(R u48 Z2405 48),(R Z7011 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3522,Z7491,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z187,Z3855,(R (R Z7748 u52 52) u116 116),Z187⟩,⟨(R u21 Z1160 21),Z5342,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1976 u118 118),(R (R Z6629 u52 52) u116 116),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2965,Z7171,Z2965,Z2965⟩⟩,⟨⟨Z377,Z4742,Z377,Z377⟩,⟨Z1405,Z5814,Z1405,Z1405⟩,⟨Z2162,(R (R (R Z6787 u52 52) u77 77) u116 116),Z2162,Z2162⟩,⟨Z3151,(R (R (R Z7280 u52 52) u74 74) u116 116),Z3151,Z3151⟩⟩,⟨⟨Z621,Z5001,Z621,Z621⟩,⟨(R u96 Z1605 96),Z6118,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2286 112),(R Z6910 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3384,(R Z7390 u118 118),Z3384,Z3384⟩⟩,⟨⟨Z929,Z5158,Z929,Z929⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z6326 u52 52) u77 77) u116 116),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),(R Z7044 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3620,Z7530,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3877,Z7773,(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z5463,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2020 119),Z6702,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2995 u121 121),(R (R Z7194 u74 74) u77 77),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4782,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1450 96),Z5871,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2202,Z6816,Z2202,Z2202⟩,⟨Z3190,(R Z7304 u77 77),Z3190,Z3190⟩⟩,⟨⟨Z697,Z5056,Z697,Z697⟩,⟨(R u96 Z1647 96),(R (R Z6174 u74 74) u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2329,(R Z6936 u77 77),Z2329,Z2329⟩,⟨Z3436,(R Z7416 u77 77),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5213,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1853,(R Z6382 u118 118),Z1853,Z1853⟩,⟨(R u112 Z2483 112),(R Z7073 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3665,(R (R (R Z7552 u52 52) u116 116) u118 118),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3756,(R (R Z7606 u52 52) u116 116),(R u1 Z90 1)⟩,⟨(R Z1039 u116 116),Z5262,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1912,Z6533,Z1912,Z1912⟩,⟨Z2749,(R (R Z7131 u52 52) u116 116),Z2749,Z2749⟩⟩,⟨⟨Z306,Z4212,Z7802,Z306⟩,⟨Z1307,Z5658,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R Z6743 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7222 u74 74) u118 118),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z534 u9 9),Z4875,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1533 32),(R (R Z6008 u52 52) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2233,(R (R Z6863 u52 52) u116 116),Z2233,Z2233⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7353,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z771 u77 77),Z5092,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6232 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),(R (R Z6995 u52 52) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3493,(R Z7465 u77 77),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z160,Z3827,Z7733,Z160⟩,⟨Z1121,Z5287,Z1121,Z1121⟩,⟨Z1946,(R (R Z6579 u52 52) u116 116),Z1946,Z1946⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7152 u52 52) u116 116),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z346,Z4536,(R (R (R Z7834 u52 52) u116 116) u118 118),Z346⟩,⟨(R Z1381 u25 25),Z5745,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2136,Z6770,Z2136,Z2136⟩,⟨Z3115,(R Z7264 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z569,Z4932,Z569,Z569⟩,⟨(R u32 Z1576 32),(R Z6082 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2255 48),Z6891,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3331,Z7375,Z3331,Z3331⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5131,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1770,(R Z6294 u77 77),Z1770,Z1770⟩,⟨(R u48 Z2411 48),(R Z7017 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3536,(R (R Z7495 u52 52) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3862,(R (R Z7756 u52 52) u116 116),(R Z191 u67 67)⟩,⟨(R u119 Z1181 119),Z5363,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2002 u55 55),Z6642,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2983,(R Z7178 u74 74),Z2983,Z2983⟩⟩,⟨⟨Z383,Z4757,Z383,Z383⟩,⟨(R u32 Z1419 32),Z5835,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2168,Z6797,Z2168,Z2168⟩,⟨(R Z3156 u121 121),(R (R Z7285 u74 74) u118 118),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5015,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1624,Z6134,Z1624,Z1624⟩,⟨Z2305,(R Z6916 u74 74),Z2305,Z2305⟩,⟨Z3394,(R Z7398 u77 77),Z3394,Z3394⟩⟩,⟨⟨(R Z933 u81 81),Z5173,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1819,(R Z6338 u77 77),Z1819,Z1819⟩,⟨(R u48 Z2471 48),(R (R Z7048 u74 74) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3639,(R Z7534 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z277,Z3881,(R Z7777 u118 118),Z277⟩,⟨(R u96 Z1235 96),Z5491,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2025,Z6715,Z2025,Z2025⟩,⟨Z2999,(R (R Z7199 u74 74) u77 77),Z2999,Z2999⟩⟩,⟨⟨Z478,Z4811,Z478,Z478⟩,⟨(R u96 Z1457 96),Z5902,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2209,(R (R Z6842 u52 52) u116 116),Z2209,Z2209⟩,⟨(R Z3208 u118 118),Z7311,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z723 u74 74),Z5062,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1651 96),(R Z6182 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2338,(R (R Z6941 u77 77) u118 118),Z2338,Z2338⟩,⟨Z3443,(R Z7422 u77 77),Z3443,Z3443⟩⟩,⟨⟨Z992,Z5219,Z992,Z992⟩,⟨Z1866,Z6398,Z1866,Z1866⟩,⟨(R u113 Z2507 113),(R (R Z7077 u77 77) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3672,(R Z7558 u118 118),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34751 ok34751)
