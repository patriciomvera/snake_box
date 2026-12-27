import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s28676 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 7822194189957278826520) (lf 286731) (lf 286731)) (node (lf 16174686377) (lf 891790798927478798) (lf 16174686377) (lf 16174686377)) (node (lf 8523604059) (lf 1044926379994791974) (lf 8523604059) (lf 8523604059)) (lf 3244363)) (node (node (lf 9961593105863934074890) (lf 7453124191697502322696) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 138001394393243) (lf 108856349179924) (lf 138001394393243) (lf 138001394393243)) (node (lf 111225898279995991730552880) (lf 137454523727976) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3391869)) (node (node (lf 1269787) (lf 945830695921139720) (lf 1269787) (lf 1269787)) (node (lf 1908873) (lf 1044917583901769750) (lf 1908873) (lf 1908873)) (node (lf 9372081034555501134042) (lf 9224416987425234813010) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 1134996726765027356)) (node (node (lf 100067236438178) (lf 693632409685622798) (lf 100067236438178) (lf 100067236438178)) (node (lf 1089988771796639890) (lf 9002956948562189631514) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3326229) (lf 1080963973643681827))) (node (node (node (lf 11342585993) (lf 9150539918246993887276) (lf 11342585993) (lf 11342585993)) (node (lf 103366442524836) (lf 9224416950041839468558) (lf 103366442524836) (lf 103366442524836)) (node (lf 66528037642281) (lf 9076743931454231822374) (lf 66528037642281) (lf 66528037642281)) (lf 3359067)) (node (node (lf 79724123619464) (lf 82472499068936) (lf 79724123619464) (lf 79724123619464)) (node (lf 12685058221) (lf 1044950569250865172) (lf 12685058221) (lf 12685058221)) (node (lf 66528305913909) (lf 1044946171204288562) (lf 66528305913909) (lf 66528305913909)) (lf 783705504496336912)) (node (node (lf 15944730714125) (lf 693631310173995020) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410416455883) (lf 1125982378402889750) (lf 120410416455883) (lf 120410416455883)) (lf 16980549869) (lf 783718698635870248)) (node (node (lf 128105521160359) (lf 7453160223793056235534) (lf 128105521160359) (lf 128105521160359)) (node (lf 65426781003847) (lf 11006263332) (lf 65426781003847) (lf 65426781003847)) (lf 3359007) (lf 1080976068271767619))) (node (node (node (lf 909811796654784651) (lf 270356) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 105015642742935) (lf 747682203089190932) (lf 105015642742935) (lf 105015642742935)) (node (lf 16846266603) (lf 14093533234) (lf 16846266603) (lf 16846266603)) (lf 3178857)) (node (node (lf 1243039680132513813) (lf 90169080578056) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325111) (lf 9002704744784033169430) (lf 12819325111) (lf 12819325111)) (node (lf 1684415537923154006) (lf 9076707920249398837318) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 774702703288090648)) (node (node (lf 87421510402190) (lf 7748371178268217606156) (lf 87421510402190) (lf 87421510402190)) (node (lf 13758980237) (lf 9224119719063502241818) (lf 13758980237) (lf 13758980237)) (lf 3162371) (lf 918828887084392492)) (node (node (lf 130303739076749) (lf 7748371179367729233934) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385241) (lf 7453376408669798318116) (lf 5973385241) (lf 5973385241)) (lf 3506477) (lf 1117009263874179139))) (node (node (node (lf 112711552868493) (lf 15838576673) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 1125990074983677972) (lf 12416639145) (lf 12416639145)) (node (lf 1135039063399415980) (lf 127556905664586) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3277173)) (node (node (lf 118208171532435) (lf 137448081276936) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515697) (lf 747680008897871894) (lf 1515697) (lf 1515697)) (node (lf 136905708437736) (lf 9076843030437243453514) (lf 136905708437736) (lf 136905708437736)) (lf 774708756574732316)) (node (node (lf 1315079681179164706) (lf 7748542315054057996300) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 13893157006) (lf 1098962979258777626) (lf 13893157006) (lf 13893157006)) (lf 3227913) (lf 1116988373153112110)) (node (node (lf 104465417232526) (lf 9530359822) (lf 104465417232526) (lf 104465417232526)) (node (lf 120410684874907) (lf 1062939679395774500) (lf 120410684874907) (lf 120410684874907)) (lf 3350935) (lf 1144050653250650179)))) (node (node (node (node (lf 1335435) (lf 9371927861033094037534) (lf 1335435) (lf 1335435)) (node (lf 1378133375436873762) (lf 909805197436993550) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 6376054815) (lf 7748524314949199642662) (lf 6376054815) (lf 6376054815)) (lf 3391821)) (node (node (lf 113811198828687) (lf 675614712372822024) (lf 113811198828687) (lf 113811198828687)) (node (lf 137451571470490) (lf 945864778902454292) (lf 137451571470490) (lf 137451571470490)) (node (lf 16175136944) (lf 137454792163436) (lf 16175136944) (lf 16175136944)) (lf 3506557)) (node (node (lf 50031738724379) (lf 9224416946743304585224) (lf 50031738724379) (lf 50031738724379)) (node (lf 43435877294091) (lf 9224263832052555104278) (lf 43435877294091) (lf 43435877294091)) (node (lf 9298289549712696230074) (lf 9224435001823744327762) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 774706001822973982)) (node (node (lf 22542605918217) (lf 891790796242714638) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610195) (lf 9224416956638909235226) (lf 64327403610195) (lf 64327403610195)) (lf 3293463) (lf 927843783054745658))) (node (node (node (lf 1006739467) (lf 7822347327737772490804) (lf 1006739467) (lf 1006739467)) (node (lf 134153036538020) (lf 1107963581578461198) (lf 134153036538020) (lf 134153036538020)) (node (lf 197920146923560) (lf 9076843010646034153510) (lf 197920146923560) (lf 197920146923560)) (lf 3408225)) (node (node (lf 10403111059) (lf 9224047651573859532808) (lf 10403111059) (lf 10403111059)) (node (lf 16980091053) (lf 1108013059601661972) (lf 16980091053) (lf 16980091053)) (node (lf 1675407238955171892) (lf 1107996566926999602) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 927820693310300176)) (node (node (lf 10537361549) (lf 82472767504396) (lf 10537361549) (lf 10537361549)) (node (lf 981897982156300426) (lf 7453223280784909303834) (lf 981897982156300426) (lf 981897982156300426)) (lf 69826975227999) (lf 927833887449874467)) (node (node (lf 8560118005452542083208) (lf 9002686725987477143566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 103367511432038939215151126) (lf 127554355527716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227941) (lf 954876376337989699))) (node (node (node (lf 24740957888523) (lf 1044919782924886042) (lf 24740957888523) (lf 24740957888523)) (node (lf 1107989974287311014) (lf 909811792090447892) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1941613) (lf 16375513138) (lf 1941613) (lf 1941613)) (lf 3309929)) (node (node (lf 47832447000599) (lf 91268592222216) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 738672805616582678) (lf 12819292335) (lf 12819292335)) (node (lf 140204444672215) (lf 9076861042636729712710) (lf 140204444672215) (lf 140204444672215)) (lf 927825091357073432)) (node (node (lf 270367) (lf 9395650572) (lf 270367) (lf 270367)) (node (lf 15906480269) (lf 115459056353306) (lf 15906480269) (lf 15906480269)) (lf 3252619) (lf 981879287706239020)) (node (node (lf 1062952877965025420) (lf 747675606824828942) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 52232909905947) (lf 9002902910864219226148) (lf 52232909905947) (lf 52232909905947)) (lf 3506479) (lf 1135024764781297750))) (node (node (node (lf 918828892453707914) (lf 16778215457) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622745) (lf 1062940778772611092) (lf 12416622745) (lf 12416622745)) (node (lf 69826572574827) (lf 135253487173706) (lf 69826572574827) (lf 69826572574827)) (lf 3252619)) (node (node (lf 963870386017198226) (lf 7453376393276635529224) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 680003) (lf 108861718052886) (lf 680003) (lf 680003)) (node (lf 2056315) (lf 9076861044835752968266) (lf 2056315) (lf 2056315)) (lf 819740898585133084)) (node (node (lf 94569275629730) (lf 9002920912068589207564) (lf 94569275629730) (lf 94569275629730)) (node (lf 7583965201) (lf 8560181047596826542106) (lf 7583965201) (lf 7583965201)) (lf 3178765) (lf 819754092724666420)) (node (node (lf 3288703017) (lf 891790796242960398) (lf 3288703017) (lf 3288703017)) (node (lf 1794261) (lf 11140481062) (lf 1794261) (lf 1794261)) (lf 3473729) (lf 5829855753602429288464)))) (node (node (node (node (lf 22541666230281) (lf 7527082324569524437036) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834773) (lf 8560235084195285319694) (lf 33538661834773) (lf 33538661834773)) (node (lf 12987084340326780502048) (lf 9076689888258703278118) (lf 12987084340326780502048) (lf 12987084340326780502048)) (lf 3195219)) (node (node (lf 927837191354310794) (lf 9126969352) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124077) (lf 1098987168514752532) (lf 4094124077) (lf 4094124077)) (node (lf 16443662547) (lf 135256305746036) (lf 16443662547) (lf 16443662547)) (lf 3473791)) (node (node (lf 10404369013426366930954) (lf 639588114242846732) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 50033081278475) (lf 909809595483504662) (lf 50033081278475) (lf 50033081278475)) (node (lf 14020102025499227553852) (lf 1126027458379628648) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 927828389891956766)) (node (node (lf 26940786647049) (lf 1062927584632930318) (lf 26940786647049) (lf 26940786647049)) (node (lf 1745107) (lf 9224470999834437779482) (lf 1745107) (lf 1745107)) (lf 3244315) (lf 981886984287633466))) (node (node (node (lf 5033287691) (lf 9150539936938691559502) (lf 5033287691) (lf 5033287691)) (node (lf 65425170161715) (lf 693636807732150292) (lf 65425170161715) (lf 65425170161715)) (node (lf 136355549880488) (lf 9076861025044543668262) (lf 136355549880488) (lf 136355549880488)) (lf 3514795)) (node (node (lf 29139004497941) (lf 7305604282303086018568) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341807) (lf 1126035154961088532) (lf 4228341807) (lf 4228341807)) (node (lf 1117027414004367540) (lf 1126027458379579442) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 981874338628845584)) (node (node (lf 34636696870927) (lf 6051225687487578062860) (lf 34636696870927) (lf 34636696870927)) (node (lf 1679437) (lf 9224110711864247484442) (lf 1679437) (lf 1679437)) (lf 17114808566) (lf 1116985074618228776)) (node (node (lf 26941055082509) (lf 84671925010446) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804116066455) (lf 135250937036836) (lf 135804116066455) (lf 135804116066455)) (lf 3162407) (lf 1117005965339246627))) (node (node (node (lf 42334217805837) (lf 409633) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655849) (lf 84669777526804) (lf 3825655849) (lf 3825655849)) (node (lf 62129722466349) (lf 115462009143366) (lf 62129722466349) (lf 62129722466349)) (lf 3309933)) (node (node (lf 1252047979033067543) (lf 108860778528776) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325167) (lf 738672809643114518) (lf 17114325167) (lf 17114325167)) (node (lf 1144050661371822262) (lf 8707809069770579001418) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 981868287690825752)) (node (node (lf 1335331) (lf 127552744914956) (lf 1335331) (lf 1335331)) (node (lf 61028197556295) (lf 134150754304026) (lf 61028197556295) (lf 61028197556295)) (lf 3318163) (lf 1135001675037114412)) (node (node (lf 34637770711055) (lf 9076545759876487626766) (lf 34637770711055) (lf 34637770711055)) (node (lf 67626072629275) (lf 909817292064899108) (lf 67626072629275) (lf 67626072629275)) (lf 3309875) (lf 1144034163059310682))) (node (node (node (lf 43432789811215) (lf 8707493781512778776584) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622809) (lf 13556596756) (lf 16711622809) (lf 16711622809)) (node (lf 69826438094895) (lf 14093762642) (lf 69826438094895) (lf 69826438094895)) (lf 3449251)) (node (node (lf 13745439023113) (lf 8560199052099731406856) (lf 13745439023113) (lf 13745439023113)) (node (lf 179225630400578) (lf 129752439291926) (lf 179225630400578) (lf 179225630400578)) (node (lf 69827243499579) (lf 1126010965705211978) (lf 69827243499579) (lf 69827243499579)) (lf 927827290380328988)) (node (node (lf 30239724216359) (lf 945832894944395276) (lf 30239724216359) (lf 30239724216359)) (node (lf 1522266157712302146) (lf 8560199061995336056858) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3211535) (lf 981883685752750132)) (node (node (lf 11879702701) (lf 1062927584633176078) (lf 11879702701) (lf 11879702701)) (node (lf 1745101) (lf 127554489745446) (lf 1745101) (lf 1745101)) (lf 3162439) (lf 9297933711458680799248)))) (node (node (node (node (lf 145138219417609) (lf 9297969755648862617644) (lf 145138219417609) (lf 145138219417609)) (node (lf 33538661720085) (lf 9224317870850037137422) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925283) (lf 9224281855247157641254) (lf 1925283) (lf 1925283)) (lf 3342675)) (node (node (lf 44531361882121) (lf 1062924286098046984) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107741) (lf 111058056986644) (lf 8389107741) (lf 8389107741)) (node (lf 1126035163149394130) (lf 1062958370958917682) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 139648916504643)) (node (node (lf 8043618172539944263818) (lf 639588116256112652) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 99739700883462732043010058) (lf 8560235088593331830806) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139105067245757) (lf 9224480052113669275756) (lf 139105067245757) (lf 139105067245757)) (lf 1116979577060089886)) (node (node (lf 101716168335525) (lf 6124994650483552600078) (lf 101716168335525) (lf 101716168335525)) (node (lf 1761367) (lf 8560036937906308562980) (lf 1761367) (lf 1761367)) (lf 3391773) (lf 1135009369000796218))) (node (node (node (lf 13624254603) (lf 9127075848) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 82470754238484) (lf 65424633159703) (lf 65424633159703)) (node (lf 7315742795) (lf 9224471006431507546150) (lf 7315742795) (lf 7315742795)) (lf 3228003)) (node (node (lf 1243022086335823893) (lf 693629116787933192) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4228309023) (lf 693636809342795798) (lf 4228309023) (lf 4228309023)) (node (lf 69827109511255) (lf 8560199086184591867974) (lf 69827109511255) (lf 69827109511255)) (lf 1143993478645571600)) (node (node (lf 87421577519247) (lf 8559982881516640485388) (lf 87421577519247) (lf 87421577519247)) (node (lf 1679563) (lf 7453232287984164061210) (lf 1679563) (lf 1679563)) (lf 1056895) (lf 810742501865848876)) (node (node (lf 97318390243469) (lf 693632415322816526) (lf 97318390243469) (lf 97318390243469)) (node (lf 135254360244374) (lf 1062939679261081636) (lf 135254360244374) (lf 135254360244374)) (lf 3309863) (lf 1144027563506122819))) (node (node (node (lf 9887797121271134789642) (lf 13557047370) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3825541145) (lf 11006148628) (lf 3825541145) (lf 3825541145)) (node (lf 13429734148749316948012) (lf 134153707094086) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3309935)) (node (node (lf 100615985504407) (lf 129751499767816) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564857) (lf 7453232285785140805654) (lf 1564857) (lf 1564857)) (node (lf 66528440393833) (lf 9224317903835385970762) (lf 66528440393833) (lf 66528440393833)) (lf 1134990677303123992)) (node (node (lf 1351843) (lf 135249326424076) (lf 1351843) (lf 1351843)) (node (lf 100948774286038799349235726) (lf 909811792090644506) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3514795) (lf 963865983540813870)) (node (node (lf 97318524477583) (lf 111060204470286) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569883) (lf 8560235096289913225252) (lf 14698569883) (lf 14698569883)) (lf 3391803) (lf 1144046255204073507))) (node (node (node (lf 43433863536651) (lf 6124958618387998687240) (lf 43433863536651) (lf 43433863536651)) (node (lf 67624193450035) (lf 901140) (lf 67624193450035) (lf 67624193450035)) (node (lf 1974385) (lf 129757942218856) (lf 1974385) (lf 1974385)) (lf 3277179)) (node (node (lf 10268885128) (lf 9076707886164538376200) (lf 10268885128) (lf 10268885128)) (node (lf 14362984647) (lf 137449020801046) (lf 14362984647) (lf 14362984647)) (node (lf 13946306040904549089338) (lf 8707908153360427843666) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 981870486714081308)) (node (node (lf 100617059377319) (lf 9224416948942327840780) (lf 100617059377319) (lf 100617059377319)) (node (lf 133604958691475) (lf 9224281848650087874586) (lf 133604958691475) (lf 133604958691475)) (lf 3195157) (lf 1135006073083625524)) (node (node (lf 11879686313) (lf 1125977980355887118) (lf 11879686313) (lf 11879686313)) (node (lf 1679517) (lf 135251071254566) (lf 1679517) (lf 1679517)) (lf 3293511) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 548875) (lf 8855274908481676066840) (lf 548875) (lf 548875)) (node (lf 32439284441139) (lf 9076689875064563744782) (lf 32439284441139) (lf 32439284441139)) (node (lf 6376087583) (lf 1062940778772709414) (lf 6376087583) (lf 6376087583)) (lf 3260747)) (node (node (lf 9961593105864873598986) (lf 7748272096877392019464) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 138001528610971) (lf 111055640870932) (lf 138001528610971) (lf 138001528610971)) (node (lf 111225898279994892218925104) (lf 15838593132) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3416479)) (node (node (lf 32437673631771) (lf 9076743914961557405704) (lf 32437673631771) (lf 32437673631771)) (node (lf 15570878600) (lf 1125982378402398230) (lf 15570878600) (lf 15570878600)) (node (lf 9372081034555501134010) (lf 1062964968163213394) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 1134992876326379548)) (node (node (lf 1384489) (lf 747675606019375118) (lf 1384489) (lf 1384489)) (node (lf 1089990970819895442) (lf 9224317877447106904090) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 3162391) (lf 1116992771199623222))) (node (node (node (lf 11342651529) (lf 9298113870836938735660) (lf 11342651529) (lf 11342651529)) (node (lf 1098981675520925860) (lf 1062927584767868942) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 197920146980969) (lf 9224317884044176670758) (lf 197920146980969) (lf 197920146980969)) (lf 3490139)) (node (node (lf 96766755192972) (lf 675614714251886600) (lf 96766755192972) (lf 96766755192972)) (node (lf 12685058205) (lf 1062964968028782612) (lf 12685058205) (lf 12685058205)) (node (lf 68727329169461) (lf 1062960569982206002) (lf 68727329169461) (lf 68727329169461)) (lf 810727102260609040)) (node (node (lf 10478020867438799962132) (lf 9395404812) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 129207314800843) (lf 9224480004834669281302) (lf 129207314800843) (lf 129207314800843)) (lf 1139548161054703804) (lf 810740302842593320)) (node (node (lf 6789194545579406164104) (lf 7748308128972945932302) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 47834326425623) (lf 108862657576996) (lf 47834326425623) (lf 47834326425623)) (lf 3490079) (lf 1117004865827602499))) (node (node (node (lf 1155085) (lf 10066599958) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 10334978068) (lf 135802505322663) (lf 135802505322663)) (node (lf 15906726091) (lf 15570108466) (lf 15906726091) (lf 15906726091)) (lf 3211625)) (node (node (lf 1237015) (lf 7453223270889304653832) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 9076491721079005593622) (lf 12819325103) (lf 12819325103)) (node (lf 1684415537923153974) (lf 9224281872839343685702) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 783709902542848024)) (node (node (lf 104464276209814) (lf 8707601870102859120652) (lf 104464276209814) (lf 104464276209814)) (node (lf 130305886871693) (lf 10335174682) (lf 130305886871693) (lf 130305886871693)) (lf 3195139) (lf 927836086473162787)) (node (node (lf 846773498580074636) (lf 738668411596603406) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120901657) (lf 7748524313849688014884) (lf 8120901657) (lf 8120901657)) (lf 3359023) (lf 1135023665269669972))) (node (node (node (lf 112711552966797) (lf 901153) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639129) (lf 11140382740) (lf 12416639129) (lf 12416639129)) (node (lf 1080994218401956012) (lf 129755928952906) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3309941)) (node (node (lf 118209782210711) (lf 891787497708077064) (lf 118209782210711) (lf 118209782210711)) (node (lf 104466222612656) (lf 9076545764274534137878) (lf 104466222612656) (lf 104466222612656)) (node (lf 136905708437688) (lf 9224416983027188301898) (lf 136905708437688) (lf 136905708437688)) (lf 774704902311346204)) (node (node (lf 1315079681447600162) (lf 8560199054298754662412) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 5436465169) (lf 1107970178647736346) (lf 5436465169) (lf 5436465169)) (lf 3260681) (lf 1135002771931029550)) (node (node (lf 104465350049934) (lf 134149948997646) (lf 104465350049934) (lf 104465350049934)) (node (lf 138003407855771) (lf 1098968476817408036) (lf 138003407855771) (lf 138003407855771)) (lf 3375425) (lf 1144052854756982908)))) (node (node (node (node (lf 1335443) (lf 6641602578033813061672) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 9002920913168100835342) (lf 1482805) (lf 1482805)) (node (lf 8523604047) (lf 8707755006783841157158) (lf 8523604047) (lf 8523604047)) (lf 3490125)) (node (node (lf 783713206245908618) (lf 693629111150739464) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 137451705688218) (lf 1044943972181000212) (lf 137451705688218) (lf 137451705688218)) (node (lf 132506990739632) (lf 16375513198) (lf 132506990739632) (lf 132506990739632)) (lf 3539325)) (node (node (lf 50031738707979) (lf 9003074032256896827400) (lf 50031738707979) (lf 50031738707979)) (node (lf 58829979623499) (lf 7748542320551616135190) (lf 58829979623499) (lf 58829979623499)) (node (lf 2072701) (lf 1098993765584846930) (lf 2072701) (lf 2072701)) (lf 783713201077731358)) (node (node (lf 57727112241189) (lf 909805195020632078) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972369429) (lf 9003074042152501477402) (lf 48933972369429) (lf 48933972369429)) (lf 3326231) (lf 954865386523361338))) (node (node (node (lf 1812045835) (lf 9150512901047276126260) (lf 1812045835) (lf 1812045835)) (node (lf 1499191) (lf 1125977980356378638) (lf 1499191) (lf 1499191)) (node (lf 136905372803241) (lf 9224416963235979001894) (lf 136905372803241) (lf 136905372803241)) (lf 3440993)) (node (node (lf 14161207443) (lf 6125012661583527231496) (lf 14161207443) (lf 14161207443)) (node (lf 16980091037) (lf 1126027458379579412) (lf 16980091037) (lf 16980091037)) (node (lf 136905641074869) (lf 1126010965704917042) (lf 136905641074869) (lf 136905641074869)) (lf 927820693310562320)) (node (node (lf 103364630364300) (lf 7453160222693544607756) (lf 103364630364300) (lf 103364630364300)) (node (lf 1053955576194228362) (lf 7748371185964799000602) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 115457138711704186634616894) (lf 954855485616971816)) (node (node (lf 8560118009301034123400) (lf 9076473702282449567758) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 135804116164807) (lf 129753378816036) (lf 135804116164807) (lf 135804116164807)) (lf 3260709) (lf 981897974504865859))) (node (node (node (lf 24740957921293) (lf 1044919784603189274) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974287310998) (lf 945840589646282772) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 68726792478765) (lf 16509747250) (lf 68726792478765) (lf 68726792478765)) (lf 3342697)) (node (node (lf 47832447049751) (lf 7748380183268449107976) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 7453223278585886048278) (lf 12819292319) (lf 12819292319)) (node (lf 140204444672183) (lf 1098987168515080262) (lf 140204444672183) (lf 140204444672183)) (lf 954852741401444376)) (node (node (lf 270365) (lf 108861046964236) (lf 270365) (lf 270365)) (node (lf 1695823) (lf 127553684439066) (lf 1695823) (lf 1695823)) (lf 3260675) (lf 1080958476085461027)) (node (node (lf 1062952877763625100) (lf 7748380186566983991310) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 67626072694859) (lf 7748542328248197529636) (lf 67626072694859) (lf 67626072694859)) (lf 3162419) (lf 1144031961552699459))) (node (node (node (lf 918828892453732493) (lf 16778272890) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 1125991174495322132) (lf 16711622837) (lf 16711622837)) (node (lf 69826572574799) (lf 137452510462026) (lf 69826572574799) (lf 69826572574799)) (lf 3277175)) (node (node (lf 963870386419859607) (lf 8707754990291166740488) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1745101) (lf 111060741341206) (lf 1745101) (lf 1745101)) (node (lf 69827377979483) (lf 9224434997425697816650) (lf 69827377979483) (lf 69827377979483)) (lf 837759151358033948)) (node (node (lf 98967322140834) (lf 9076707888363561631756) (lf 98967322140834) (lf 98967322140834)) (node (lf 1728595) (lf 9002902905366661087258) (lf 1728595) (lf 1728595)) (lf 3244301) (lf 837768497676632116)) (node (node (lf 3288670225) (lf 909805195020877838) (lf 3288670225) (lf 3288670225)) (node (lf 1794253) (lf 108862791794726) (lf 1794253) (lf 1794253)) (lf 3506497) (lf 6715299469142098378768)))) (node (node (node (node (lf 1188972293469110281) (lf 7822230229749414133804) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 29140480991253) (lf 8707809036785230168078) (lf 29140480991253) (lf 29140480991253)) (node (lf 876579) (lf 7748542329347709157414) (lf 876579) (lf 876579)) (lf 3227987)) (node (node (lf 1187857) (lf 891787497707831304) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 945866977925742612) (lf 8389107771) (lf 8389107771)) (node (lf 16846348531) (lf 137455329034356) (lf 16846348531) (lf 16846348531)) (lf 3506559)) (node (node (lf 120407194820747) (lf 5682236762817187397644) (lf 120407194820747) (lf 120407194820747)) (node (lf 58829174300683) (lf 9002920917566147346454) (lf 58829174300683) (lf 58829174300683)) (node (lf 14020102025498824900668) (lf 9224480049914646020200) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 954849988058832926)) (node (node (lf 57727112224777) (lf 78072707710990) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443416787) (lf 9224480007033692536858) (lf 16443416787) (lf 16443416787)) (lf 3277083) (lf 1080966172667043898))) (node (node (node (lf 5033385995) (lf 9298113889528636407886) (lf 5033385995) (lf 5033385995)) (node (lf 30239992635415) (lf 10066509844) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925227) (lf 1098969576329035814) (lf 1925227) (lf 1925227)) (lf 3539297)) (node (node (lf 46731190542357) (lf 7748326140072920563720) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341791) (lf 6051225692985136201750) (lf 4228341791) (lf 4228341791)) (node (lf 1135041812513849524) (lf 129749754937394) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1080943082922860560)) (node (node (lf 86441664369572614550798358) (lf 84671790792716) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 59928551710733) (lf 91269800181786) (lf 59928551710733) (lf 59928551710733)) (lf 140204511772862) (lf 1134999473396146216)) (node (node (lf 59926403915789) (lf 693632411296284686) (lf 59926403915789) (lf 59926403915789)) (node (lf 135254360342726) (lf 137449960325156) (lf 135254360342726) (lf 135254360342726)) (lf 3211559) (lf 1117005965339246659))) (node (node (node (lf 9887652997286160605194) (lf 1056818) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3825655833) (lf 1098962979258581012) (lf 3825655833) (lf 3825655833)) (node (lf 68726792233005) (lf 127556637229126) (lf 68726792233005) (lf 68726792233005)) (lf 3211631)) (node (node (lf 1252047979033116695) (lf 111059801817096) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325151) (lf 9224110709665224228886) (lf 17114325151) (lf 17114325151)) (node (lf 1117028513516011702) (lf 945866979804856394) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 1080947480969371672)) (node (node (lf 303139) (lf 129751768203276) (lf 303139) (lf 303139)) (node (lf 43435743043599) (lf 135250265948186) (lf 43435743043599) (lf 43435743043599)) (lf 3326211) (lf 1135001672419401772)) (node (node (lf 61026049777679) (lf 9224119712466432475150) (lf 61026049777679) (lf 61026049777679)) (node (lf 12765696389844703002698) (lf 9002920925262728740900) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326259) (lf 1117024657037197347))) (node (node (node (lf 43433863553039) (lf 630578722004631560) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 14093533204) (lf 1531963) (lf 1531963)) (node (lf 13503584177088541573166) (lf 134154512400466) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3187075)) (node (node (lf 84628054144109948558278664) (lf 8707773004689676255240) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 179226167271490) (lf 10067230742) (lf 179226167271490) (lf 179226167271490)) (node (lf 13946306041455445885018) (lf 9076897073632771997770) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 954852741669879836)) (node (node (lf 1324083581899038754) (lf 9076743917160580661260) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1522266157846519874) (lf 8707773014585280905242) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3244303) (lf 1080962877555081268)) (node (node (lf 11879702697) (lf 78072707956750) (lf 11879702697) (lf 11879702697)) (node (lf 2072789) (lf 129753513033766) (lf 2072789) (lf 2072789)) (lf 3211591) (lf 5829873772398985314328)))) (node (node (node (node (lf 1188972293469110281) (lf 9371756731943835041836) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 64324987297813) (lf 1044913186258354190) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990819) (lf 8560235097389424853030) (lf 1990819) (lf 1990819)) (lf 3424597)) (node (node (lf 82209907429036952849055752) (lf 74774172827656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107381) (lf 1098989367538040852) (lf 12685107381) (lf 12685107381)) (node (lf 2007157) (lf 108859033698354) (lf 2007157) (lf 2007157)) (lf 684626312694005776)) (node (node (lf 8043618171440365453450) (lf 7305550241306580729868) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291179273090748661770) (lf 8707809041183276679190) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980599021) (lf 1126034055449444462) (lf 16980599021) (lf 16980599021)) (lf 1134996726899245086)) (node (node (lf 92919941079177) (lf 82472901722126) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232641470535) (lf 8707610890496253411364) (lf 52232641470535) (lf 52232641470535)) (lf 3440925) (lf 1144016570873266234))) (node (node (node (lf 10403045515) (lf 9395511308) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407855654) (lf 1107967979624251412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8255299691) (lf 9224480013630762303526) (lf 8255299691) (lf 8255299691)) (lf 3260771)) (node (node (lf 1243039678521868309) (lf 9002704737087451774984) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8523341879) (lf 7453178242589612261398) (lf 8523341879) (lf 8523341879)) (node (lf 69827109511223) (lf 8707773038774536716358) (lf 69827109511223) (lf 69827109511223)) (lf 702645109250031640)) (node (node (lf 105014032031895) (lf 693631315811188748) (lf 105014032031895) (lf 105014032031895)) (node (lf 15906480331) (lf 7748380193164053757978) (lf 15906480331) (lf 15906480331)) (lf 1056893) (lf 819749694678155308)) (node (node (lf 130304007577765) (lf 6125057700878335901710) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108003719927611542) (lf 90167335862308) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326247) (lf 981901277938794580))) (node (node (node (lf 95117487743115) (lf 14093533217) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639529) (lf 891802890870751252) (lf 8120639529) (lf 8120639529)) (node (lf 13429788191944845393964) (lf 135253218738246) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3457393)) (node (node (lf 118208171548823) (lf 9127706632) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564849) (lf 7748380190965030502422) (lf 1564849) (lf 1564849)) (node (lf 136905775554793) (lf 8707908148962381332554) (lf 136905775554793) (lf 136905775554793)) (lf 1143997876692082712)) (node (node (lf 1368227) (lf 137448349712396) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 945840589646479386) (lf 113813078204559) (lf 113813078204559)) (lf 3547567) (lf 981880382318731310)) (node (node (lf 105015105872015) (lf 115458251046926) (lf 105015105872015) (lf 105015105872015)) (node (lf 16846119115) (lf 945846089083928612) (lf 16846119115) (lf 16846119115)) (lf 3473723) (lf 1144046255204073539))) (node (node (node (lf 43433863667727) (lf 78074452492296) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924949019) (lf 16375513108) (lf 67623924949019) (lf 67623924949019)) (node (lf 62129856946281) (lf 15570157672) (lf 62129856946281) (lf 62129856946281)) (lf 3309947)) (node (node (lf 12349284502) (lf 9224281838754483224584) (lf 12349284502) (lf 12349284502)) (node (lf 1908935) (lf 891795194289471510) (lf 1908935) (lf 1908935)) (node (lf 140204713140467) (lf 1044950569653698642) (lf 140204713140467) (lf 140204713140467)) (lf 1080949679992365084)) (node (node (lf 819750800968704162) (lf 1125976880844750860) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 120410953375891) (lf 8560235090792355086362) (lf 120410953375891) (lf 120410953375891)) (lf 3227925) (lf 837769597188259894)) (node (node (lf 11879686289) (lf 7453376396575170412558) (lf 11879686289) (lf 11879686289)) (node (lf 2072733) (lf 137450094542886) (lf 2072733) (lf 2072733)) (lf 3342663) (lf 7822131139562495524888))))) (node (node (node (node (node (lf 141841429446666) (lf 8855419023669752184856) (lf 141841429446666) (lf 141841429446666)) (node (lf 1378131176279400482) (lf 7748542316153569624078) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 6376054863) (lf 1125991174495420454) (lf 6376054863) (lf 6376054863)) (lf 3293515)) (node (node (lf 113810124972175) (lf 8559928836122088685576) (lf 113810124972175) (lf 113810124972175)) (node (lf 104466222637210) (lf 137447141163028) (lf 104466222637210) (lf 104466222637210)) (node (lf 16175169768) (lf 134156257230956) (lf 16175169768) (lf 16175169768)) (lf 3441021)) (node (node (lf 50029859676187) (lf 9224317867551502254088) (lf 50029859676187) (lf 50029859676187)) (node (lf 1663051) (lf 7453376400973216923670) (lf 1663051) (lf 1663051)) (node (lf 9372081034555501002938) (lf 9003074072938827055186) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 1144003926019784732)) (node (node (lf 26940786663461) (lf 9529622542) (lf 26940786663461) (lf 26940786663461)) (node (lf 1089990970954113170) (lf 9003056027753991962650) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3211543) (lf 1135007169977540662))) (node (node (node (lf 92369178460297) (lf 9298276000423524368428) (lf 92369178460297) (lf 92369178460297)) (node (lf 134153036562613) (lf 9224434964440348983310) (lf 134153036562613) (lf 134153036562613)) (node (lf 1621361844068098088) (lf 8707908129171172032550) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3318163)) (node (node (lf 96766755192968) (lf 7453160220494521352200) (lf 96766755192968) (lf 96766755192968)) (node (lf 16980091061) (lf 115456103563284) (lf 16980091061) (lf 16980091061)) (node (lf 1675407239156768820) (lf 111058056986674) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 837759150552727568)) (node (node (lf 10478020867438799962124) (lf 909804095509004300) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 120410416439435) (lf 90170288537626) (lf 120410416439435) (lf 120410416439435)) (lf 2089087) (lf 837761900606865448)) (node (node (lf 8560118009301034123428) (lf 8559964868217642598414) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 65426781003799) (lf 111061680865316) (lf 65426781003799) (lf 65426781003799)) (lf 3178789) (lf 1135019264605519939))) (node (node (node (lf 15944059559947) (lf 10067386390) (lf 15944059559947) (lf 15944059559947)) (node (lf 135801968320663) (lf 84665750994964) (lf 135801968320663) (lf 135801968320663)) (node (lf 16846250187) (lf 15838576690) (lf 16846250187) (lf 16846250187)) (lf 3228009)) (node (node (lf 30238650343447) (lf 7748371176069194350600) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325087) (lf 6125057705276382412822) (lf 12819325087) (lf 12819325087)) (node (lf 1684412239320891446) (lf 1044943972583931974) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 837759151089598488)) (node (node (lf 104464276209806) (lf 91268860657676) (lf 104464276209806) (lf 104464276209806)) (node (lf 1941709) (lf 108861986488346) (lf 1941709) (lf 1941709)) (lf 3219847) (lf 954857689941966892)) (node (node (lf 1062952877965025444) (lf 9224110705267177717774) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794139) (lf 8560181053094384680996) (lf 1794139) (lf 1794139)) (lf 3408175) (lf 981902377450422358))) (node (node (node (lf 774704907479523466) (lf 16375513121) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16711622839) (lf 945847186716147732) (lf 16711622839) (lf 16711622839)) (node (lf 1135037413930401964) (lf 13556891722) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3342709)) (node (node (lf 819742003801809042) (lf 909801896485994504) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 581699) (lf 9224119716864478986262) (lf 581699) (lf 581699)) (node (lf 136905708339384) (lf 1062960570116702282) (lf 136905708339384) (lf 136905708339384)) (lf 783712101566103580)) (node (node (lf 99517413531813) (lf 8707773006888699510796) (lf 99517413531813) (lf 99517413531813)) (node (lf 7583965261) (lf 1125984577425653786) (lf 7583965261) (lf 7583965261)) (lf 3293449) (lf 1144009971319816227)) (node (node (lf 1450033) (lf 135249460641806) (lf 1450033) (lf 1450033)) (node (lf 138003407790235) (lf 1125990074984284196) (lf 138003407790235) (lf 138003407790235)) (lf 3408193) (lf 1144052852273938499)))) (node (node (node (node (lf 10872832138) (lf 8043618178033072422952) (lf 10872832138) (lf 10872832138)) (node (lf 31339638579237) (lf 9076707889463073259534) (lf 31339638579237) (lf 31339638579237)) (node (lf 6375989279) (lf 891803993067012134) (lf 6375989279) (lf 6375989279)) (lf 3539279)) (node (node (lf 927828394321764490) (lf 738665108095533064) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1548349) (lf 1062958370958917652) (lf 1548349) (lf 1548349)) (node (lf 16577896691) (lf 16509747310) (lf 16577896691) (lf 16577896691)) (lf 3359103)) (node (node (lf 10404368998033204142090) (lf 9224434961141814099976) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 50032947060747) (lf 8560199059796312801302) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727732084845) (lf 1108000964973805650) (lf 68727732084845) (lf 68727732084845)) (lf 837759151492251678)) (node (node (lf 26940786663433) (lf 945833992576466958) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135158293) (lf 9076861018447473901594) (lf 64327135158293) (lf 64327135158293)) (lf 3408153) (lf 954865381221621818))) (node (node (node (lf 5033271307) (lf 9298086853637220974644) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 9224470993237368012814) (lf 31339772796967) (lf 31339772796967)) (node (lf 16175145129) (lf 1062940778907402278) (lf 16175145129) (lf 16175145129)) (lf 3473761)) (node (node (lf 14161240211) (lf 84671522357256) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1126029657402867732) (lf 1564735) (lf 1564735)) (node (lf 1135043461982863572) (lf 1044950569250865202) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 954842291477438480)) (node (node (lf 1302559) (lf 7748308127873434304524) (lf 1302559) (lf 1302559)) (node (lf 1053962173263995018) (lf 9002749782979330211866) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 115457138711704186097745982) (lf 981877088682983464)) (node (node (lf 8560118009301034107016) (lf 9224047654872394416142) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 118211661586583) (lf 11006754852) (lf 118211661586583) (lf 118211661586583)) (lf 3309861) (lf 1080977167783411747))) (node (node (node (lf 42333143965709) (lf 11006148641) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107986675685179542) (lf 1044919782924828692) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68727060930637) (lf 16778215474) (lf 68727060930637) (lf 68727060930637)) (lf 3178861)) (node (node (lf 1252030385236410391) (lf 9224119709167897591816) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 17114325175) (lf 7748371183765775745046) (lf 17114325175) (lf 17114325175)) (node (lf 140204310192311) (lf 9076897071433748742214) (lf 140204310192311) (lf 140204310192311)) (lf 954846689523949592)) (node (node (lf 270361) (lf 111060070252556) (lf 270361) (lf 270361)) (node (lf 44535523139655) (lf 129752707727386) (lf 44535523139655) (lf 44535523139655)) (lf 3285391) (lf 1080958476085649452)) (node (node (lf 1433647) (lf 8560036925811680657422) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 8560199067492894195748) (lf 50033349713947) (lf 50033349713947)) (lf 3195187) (lf 1080983764853276739))) (node (node (node (lf 1171471) (lf 76974940848136) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 409620) (lf 12416524441) (lf 12416524441)) (node (lf 69826572574767) (lf 127557442535506) (lf 69826572574767) (lf 69826572574767)) (lf 3309943)) (node (node (lf 963870386419851410) (lf 9002902895471056437256) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1736908) (lf 115458787917846) (lf 1736908) (lf 1736908)) (node (lf 69827377979451) (lf 1098989367538335818) (lf 69827377979451) (lf 69827377979451)) (lf 918820090991370268)) (node (node (lf 98967590576290) (lf 8560235083095773691916) (lf 98967590576290) (lf 98967590576290)) (node (lf 50033618231379) (lf 9076689881661633511450) (lf 50033618231379) (lf 50033618231379)) (lf 3293453) (lf 918833290969448500)) (node (node (lf 7583703081) (lf 945833992576712718) (lf 7583703081) (lf 7583703081)) (node (lf 2072795) (lf 111061815083046) (lf 2072795) (lf 2072795)) (lf 3522881) (lf 5829873768000938803216)))) (node (node (node (node (lf 145137145610249) (lf 8043591158634331406380) (lf 145137145610249) (lf 145137145610249)) (node (lf 64324987412517) (lf 945833994456023054) (lf 64324987412517) (lf 64324987412517)) (node (lf 194620672196642) (lf 9002920926362240368678) (lf 194620672196642) (lf 194620672196642)) (lf 3277139)) (node (node (lf 9346855575561) (lf 909801896485748744) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094009373) (lf 1044946171204288532) (lf 4094009373) (lf 4094009373)) (node (lf 16577880275) (lf 137455463252086) (lf 16577880275) (lf 16577880275)) (lf 95668450910254)) (node (node (lf 8043492070650799079562) (lf 6051171644292049518604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 58829979607051) (lf 9076707893861119770646) (lf 58829979607051) (lf 58829979607051)) (node (lf 139105067245805) (lf 1126029657402884204) (lf 139105067245805) (lf 139105067245805)) (lf 981874339568369694)) (node (node (lf 89462576903014139050622984) (lf 1098956382188765198) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 16443416787) (lf 91270471270436) (lf 16443416787) (lf 16443416787)) (lf 3293467) (lf 1116994970222878778))) (node (node (node (lf 9597722763) (lf 9298276019115222040654) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 891795194289242132) (lf 65424633258023) (lf 65424633258023)) (node (lf 7449976939) (lf 1107976775717994534) (lf 7449976939) (lf 7449976939)) (lf 3162467)) (node (node (lf 46732801155093) (lf 8559982879317617229832) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341883) (lf 6125012669280108625942) (lf 8523341883) (lf 8523341883)) (node (lf 1135043461982617780) (lf 137447141654578) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 1116971880478695440)) (node (node (lf 86441664369572614550798350) (lf 693631311784656908) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1495254455284244554) (lf 747682203894595610) (lf 1495254455284244554) (lf 1495254455284244554)) (lf 17114808510) (lf 1144006672785104936)) (node (node (lf 11068532865974057410572) (lf 8559982882616152113166) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 118211594469526) (lf 891802890870865956) (lf 118211594469526) (lf 118211594469526)) (lf 3227943) (lf 1135020364117164099))) (node (node (node (lf 9887797112474236461066) (lf 13288128545) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8120639543) (lf 1107970178647539732) (lf 8120639543) (lf 8120639543)) (node (lf 13429788193594314408012) (lf 129755660517446) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3244399)) (node (node (lf 87421443301523) (lf 115457848393736) (lf 87421443301523) (lf 87421443301523)) (node (lf 96718788214909369626001440) (lf 91269531746326) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1144050111280234678) (lf 9002956974950468698186) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1116976278525206552)) (node (node (lf 319523) (lf 9396142092) (lf 319523) (lf 319523)) (node (lf 61028197556239) (lf 137449289236506) (lf 61028197556239) (lf 61028197556239)) (lf 3350935) (lf 918829986596020270)) (node (node (lf 61027123585039) (lf 9529868302) (lf 61027123585039) (lf 61027123585039)) (node (lf 14698569931) (lf 9076707901557701165092) (lf 14698569931) (lf 14698569931)) (lf 3506487) (lf 1117024657037197379))) (node (node (node (lf 25840603750411) (lf 639585915219591176) (lf 25840603750411) (lf 25840603750411)) (node (lf 67624059232307) (lf 15570108436) (lf 67624059232307) (lf 67624059232307)) (node (lf 13503521126143666798638) (lf 135254024044626) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3219847)) (node (node (lf 84628054252200188107210772) (lf 909801898902110216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1468220762757849154) (lf 134150485868566) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13946306041455445884986) (lf 9224471026222716846154) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 963856087936163868)) (node (node (lf 1324087979945549858) (lf 9224317869750525509644) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 118211795902611) (lf 9002920919765170602010) (lf 118211795902611) (lf 118211795902611)) (lf 3457297) (lf 1116991674574110772)) (node (node (lf 11879702673) (lf 1098956382189010958) (lf 11879702673) (lf 11879702673)) (node (lf 1745053) (lf 11140972582) (lf 1745053) (lf 1745053)) (lf 3227975) (lf 6715317487938654404632)))) (node (node (node (node (lf 92919001391241) (lf 7896026213243641315372) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702591025317) (lf 9003056021156922195982) (lf 134702591025317) (lf 134702591025317)) (node (lf 16242262178) (lf 8707809049979369701414) (lf 16242262178) (lf 16242262178)) (lf 3359063)) (node (node (lf 79724190736521) (lf 1107960283042840584) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107373) (lf 1107996566926999572) (lf 12685107373) (lf 12685107373)) (node (lf 68727597867093) (lf 1098987168514752562) (lf 68727597867093) (lf 68727597867093)) (lf 702640711203520528)) (node (node (lf 8043618172539877081226) (lf 7748272099076415275020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 99740291233316286277107722) (lf 9076843001849941131286) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 139105067180221) (lf 1134993975838007326)) (node (node (lf 128104447402149) (lf 675618012786769934) (lf 128104447402149) (lf 128104447402149)) (node (lf 65427317907539) (lf 747687705479266340) (lf 65427317907539) (lf 65427317907539)) (lf 3473693) (lf 1144016568389754938))) (node (node (node (lf 13624270987) (lf 9529729038) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 1125982378402168852) (lf 101717107859607) (lf 101717107859607)) (node (lf 7449960523) (lf 13288128562) (lf 7449960523) (lf 7449960523)) (lf 3309923)) (node (node (lf 10182981059645553180693) (lf 9076491713382424199176) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 4228243487) (lf 8559982887014198624278) (lf 4228243487) (lf 4228243487)) (node (lf 66528440148023) (lf 909835983762571334) (lf 66528440148023) (lf 66528440148023)) (lf 711652308504789016)) (node (node (lf 105014032031887) (lf 9002704739286475030540) (lf 105014032031887) (lf 105014032031887)) (node (lf 13758980237) (lf 8560036932408750424090) (lf 13758980237) (lf 13758980237)) (lf 1056889) (lf 837764099630121004)) (node (node (lf 103915460010125) (lf 90169483231246) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973401685) (lf 1107975676205875236) (lf 5973401685) (lf 5973401685)) (lf 3424553) (lf 981901273039798339))) (node (node (node (lf 95118293049483) (lf 15570108449) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639513) (lf 909817289648668692) (lf 8120639513) (lf 8120639513)) (node (lf 139104396091597) (lf 137452242026566) (lf 139104396091597) (lf 139104396091597)) (lf 3482023)) (node (node (lf 118209782161559) (lf 134149546344456) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548473) (lf 8560036930209727168534) (lf 1548473) (lf 1548473)) (node (lf 136905775456441) (lf 1044946171607187530) (lf 136905775456441) (lf 136905775456441)) (lf 711654507528044572)) (node (node (lf 1351717) (lf 909804095509250060) (lf 1351717) (lf 1351717)) (node (lf 13893189830) (lf 1044919782925025306) (lf 13893189830) (lf 13893189830)) (lf 3178761) (lf 1080959575597105187)) (node (node (lf 104465417232550) (lf 127552879132686) (lf 104465417232550) (lf 104465417232550)) (node (lf 14698504347) (lf 9224317882944665042980) (lf 14698504347) (lf 14698504347)) (lf 3506491) (lf 1135043453861691459))) (node (node (node (lf 9961448981879765196810) (lf 639585917232857096) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11585104751533025091634) (lf 16509747220) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 62129722695761) (lf 134155988795496) (lf 62129722695761) (lf 62129722695761)) (lf 3342715)) (node (node (lf 101165338640520) (lf 8560235080896750436360) (lf 101165338640520) (lf 101165338640520)) (node (lf 1630345) (lf 909809593067388950) (lf 1630345) (lf 1630345)) (node (lf 140204713140459) (lf 9003056058540317540434) (lf 140204713140459) (lf 140204713140459)) (lf 1080949679992627228)) (node (node (lf 95668787273890) (lf 9224479999337111142412) (lf 95668787273890) (lf 95668787273890)) (node (lf 1089990970954121427) (lf 8707809043382299934746) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 3277077) (lf 954863182198366262)) (node (node (lf 16174686381) (lf 7748524301755060109326) (lf 16174686381) (lf 16174686381)) (node (lf 6376087639) (lf 909818389160411174) (lf 6376087639) (lf 6376087639)) (lf 3162443) (lf 8855193843688383250456))))) (node (node (node (node (node (lf 1204363) (lf 6641602571436743295004) (lf 1204363) (lf 1204363)) (node (lf 1378133375302656034) (lf 8560199055398266290190) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 8523604055) (lf 7453376409769309945894) (lf 8523604055) (lf 8523604055)) (lf 3342667)) (node (node (lf 96217938911371) (lf 9076437670186895654920) (lf 96217938911371) (lf 96217938911371)) (node (lf 137451705696443) (lf 909835981346619412) (lf 137451705696443) (lf 137451705696443)) (node (lf 16175169712) (lf 135255768875116) (lf 16175169712) (lf 16175169712)) (lf 3473789)) (node (node (lf 32437539397643) (lf 9076842994153359736840) (lf 32437539397643) (lf 32437539397643)) (node (lf 58829174317131) (lf 8560181045397803286550) (lf 58829174317131) (lf 58829174317131)) (node (lf 9372081034554964132026) (lf 9076861049233799479378) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1144000075715338268)) (node (node (lf 31338833174565) (lf 78068681179150) (lf 31338833174565) (lf 31338833174565)) (node (lf 1744981) (lf 9076843004048964386842) (lf 1744981) (lf 1744981)) (lf 3277079) (lf 1144014369366499382))) (node (node (node (lf 1138699) (lf 8043618184630142189620) (lf 1138699) (lf 1138699)) (node (lf 134152768102564) (lf 1098956382189502478) (lf 134152768102564) (lf 134152768102564)) (node (lf 197919610052648) (lf 9003056034351061729318) (lf 197919610052648) (lf 197919610052648)) (lf 3375457)) (node (node (lf 96766755176584) (lf 8559964864919107715080) (lf 96766755176584) (lf 96766755176584)) (node (lf 12684992669) (lf 127550731649044) (lf 12684992669) (lf 12684992669)) (node (lf 1675405039931916340) (lf 1098989367538040882) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 918813493921603600)) (node (node (lf 10478020867438799912972) (lf 1125976880844013580) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1053962173398221003) (lf 738675004639838234) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 69827243729007) (lf 918826688061136936)) (node (node (lf 8560081976655523119240) (lf 675618016813301774) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 65426780905495) (lf 115459727441956) (lf 65426780905495) (lf 65426780905495)) (lf 3195173) (lf 1144026463994478659))) (node (node (node (lf 42332338626571) (lf 10335035418) (lf 42332338626571) (lf 42332338626571)) (node (lf 855785096552431766) (lf 891797393312530452) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 137454793089226) (lf 901170) (lf 137454793089226) (lf 137454793089226)) (lf 3260777)) (node (node (lf 47830836387863) (lf 9224110701968642834440) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325179) (lf 90170020102166) (lf 17114325179) (lf 17114325179)) (node (lf 1684415537855774774) (lf 1062958371093446726) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 837753098071392280)) (node (node (lf 104464276177038) (lf 7748380185467472363532) (lf 104464276177038) (lf 104464276177038)) (node (lf 1679501) (lf 111061009776666) (lf 1679501) (lf 1679501)) (lf 3227907) (lf 963864889196724268)) (node (node (lf 1062946280693858444) (lf 91268994875406) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 67626341195859) (lf 891802893555384356) (lf 67626341195859) (lf 67626341195859)) (lf 3457327) (lf 1117010363385823299))) (node (node (node (lf 918820095555379338) (lf 16509747233) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416622761) (lf 1044926379994693652) (lf 12416622761) (lf 12416622761)) (node (lf 1135039063399170220) (lf 134153975529546) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3211639)) (node (node (lf 963857191877664914) (lf 1125974681821003784) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 614467) (lf 10066739222) (lf 614467) (lf 614467)) (node (lf 136905574121656) (lf 9003074068540780544074) (lf 136905574121656) (lf 136905574121656)) (lf 810737553593761820)) (node (node (lf 810742502202319010) (lf 909804097925365772) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5436448785) (lf 7453376403172240179226) (lf 5436448785) (lf 5436448785)) (lf 3326217) (lf 1144009971319988270)) (node (node (lf 3288719405) (lf 137448483930126) (lf 3288719405) (lf 3288719405)) (node (lf 1126020317460381850) (lf 9224480012531250675748) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3440961) (lf 5756068777307456864272)))) (node (node (node (node (lf 1122313) (lf 6862999537914772619308) (lf 1122313) (lf 1122313)) (node (lf 33538661834789) (lf 9224281842053018107918) (lf 33538661834789) (lf 33538661834789)) (node (lf 8523603999) (lf 9002902911963730853926) (lf 8523603999) (lf 8523603999)) (lf 3162451)) (node (node (lf 927837190414786698) (lf 747672307484491784) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094124085) (lf 108859033698324) (lf 4094124085) (lf 4094124085)) (node (lf 16846332147) (lf 16778215534) (lf 16846332147) (lf 16846332147)) (lf 3383707)) (node (node (lf 10404369013426501156891) (lf 9224479997138087886856) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 58829979639883) (lf 8707773012386257649686) (lf 58829979639883) (lf 58829979639883)) (node (lf 14020102025499227619388) (lf 1126015363751723090) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 918821190502998046)) (node (node (lf 57727112241161) (lf 1044913185855012878) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531287650886656082) (lf 1125984577426145306) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3424537) (lf 963872585778118714))) (node (node (node (lf 1812062219) (lf 9371927876426256826426) (lf 1812062219) (lf 1812062219)) (node (lf 34638307680295) (lf 9224480000436622770190) (lf 34638307680295) (lf 34638307680295)) (node (lf 16712016041) (lf 9003074048749571244070) (lf 16712016041) (lf 16712016041)) (lf 3490145)) (node (node (lf 115459056910483) (lf 693629112761401352) (lf 115459056910483) (lf 115459056910483)) (node (lf 4228341815) (lf 135247849963540) (lf 4228341815) (lf 4228341815)) (node (lf 1135043461982863540) (lf 127550731649074) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 963849490866397200)) (node (node (lf 17044242358287) (lf 8559964867118130970636) (lf 17044242358287) (lf 17044242358287)) (node (lf 1053962173398212746) (lf 9076536759274302636058) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 140204578889919) (lf 1080956277062393896)) (node (node (lf 1417261) (lf 6051225688587089690638) (lf 1417261) (lf 1417261)) (node (lf 135804116164759) (lf 134151425392676) (lf 135804116164759) (lf 135804116164759)) (lf 3326245) (lf 1080977167783411779))) (node (node (node (lf 42334217707533) (lf 11140382753) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974220062870) (lf 1062934181702746132) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68727060930605) (lf 111063962566726) (lf 68727060930605) (lf 68727060930605)) (lf 3244397)) (node (node (lf 1252047977422454807) (lf 9127215112) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819226783) (lf 8707601875600417259542) (lf 12819226783) (lf 12819226783)) (node (lf 1144050661371822294) (lf 8560235117180634153034) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 981874339165716504)) (node (node (lf 270353) (lf 115458116829196) (lf 270353) (lf 270353)) (node (lf 52232104534087) (lf 10335666202) (lf 52232104534087) (lf 52232104534087)) (lf 3293443) (lf 1116987273641484332)) (node (node (lf 61026184060943) (lf 9002758783581515202574) (lf 61026184060943) (lf 61026184060943)) (node (lf 67626072694811) (lf 8707773020082839044132) (lf 67626072694811) (lf 67626072694811)) (lf 3277107) (lf 1135026963804553306))) (node (node (node (lf 43431850270731) (lf 7748263089678137262088) (lf 43431850270731) (lf 43431850270731)) (node (lf 16711622825) (lf 13288128532) (lf 16711622825) (lf 16711622825)) (node (lf 62129856700463) (lf 129756465823826) (lf 62129856700463) (lf 62129856700463)) (lf 3342711)) (node (node (lf 1253401) (lf 7748542312855034740744) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 127553416003606) (lf 1630279) (lf 1630279)) (node (lf 68727731871803) (lf 1107996566927294538) (lf 68727731871803) (lf 68727731871803)) (lf 927827290380066844)) (node (node (lf 1368103) (lf 8707809035685718540300) (lf 1368103) (lf 1368103)) (node (lf 1522263958689046594) (lf 9224263834251578359834) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3162383) (lf 954862087988478004)) (node (node (lf 7583703057) (lf 1044913185855258638) (lf 7583703057) (lf 7583703057)) (node (lf 1794205) (lf 115459861659686) (lf 1794205) (lf 1794205)) (lf 3547567) (lf 6641602564839673528336)))) (node (node (node (node (lf 145138219352073) (lf 9150395803058917769260) (lf 145138219352073) (lf 145138219352073)) (node (lf 64324987412501) (lf 9076743918260092289038) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990891) (lf 9076707902657212792870) (lf 1990891) (lf 1990891)) (lf 3293523)) (node (node (lf 26939175837705) (lf 1044909887320129544) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389107757) (lf 1062960569982205972) (lf 8389107757) (lf 8389107757)) (node (lf 16846315731) (lf 909835981346619442) (lf 16846315731) (lf 16846315731)) (lf 131952334995523)) (node (node (lf 8043618172539944263826) (lf 78074720927756) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 99740291233317385855918146) (lf 9224281846451064619030) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980599029) (lf 9224471044914414518380) (lf 16980599029) (lf 16980599029)) (lf 1080950779504255006)) (node (node (lf 97318121824421) (lf 6051207674188580175886) (lf 97318121824421) (lf 97318121824421)) (node (lf 2007253) (lf 7748380198661611896868) (lf 2007253) (lf 2007253)) (lf 3375389) (lf 1135009371618508858))) (node (node (node (lf 10403029131) (lf 9298276037806919712880) (lf 10403029131) (lf 10403029131)) (node (lf 65424633258007) (lf 909809593067159572) (lf 65424633258007) (lf 65424633258007)) (node (lf 8255283307) (lf 1125991174495911974) (lf 8255283307) (lf 8255283307)) (lf 3195235)) (node (node (lf 46732801187861) (lf 8707556831907562078216) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309039) (lf 84672461881366) (lf 4228309039) (lf 4228309039)) (node (lf 2023543) (lf 7748542346939895201862) (lf 2023543) (lf 2023543)) (lf 1134986279256612880)) (node (node (lf 86441664369572614550765582) (lf 7748326142271943819276) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1495254455284244492) (lf 7305658335394219212826) (lf 1495254455284244492) (lf 1495254455284244492)) (lf 17114775742) (lf 783720897659125804)) (node (node (lf 90673421238059478307602444) (lf 8707556835206096961550) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 135254360342678) (lf 945846087204618276) (lf 135254360342678) (lf 135254360342678)) (lf 3260711) (lf 1144027563506122787))) (node (node (node (lf 9887797121270329483274) (lf 13556596769) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825639465) (lf 1125984577425457172) (lf 3825639465) (lf 3825639465)) (node (lf 13429788193594314407980) (lf 13288456262) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3285391)) (node (node (lf 100615582834835) (lf 127552476479496) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 7305658333195195957270) (lf 1564861) (lf 1564861)) (node (lf 2039929) (lf 9076743951245441122378) (lf 2039929) (lf 2039929)) (lf 1134996726496591896)) (node (node (lf 417827) (lf 134149814779916) (lf 417827) (lf 417827)) (node (lf 61028197523471) (lf 891797393312727066) (lf 61028197523471) (lf 61028197523471)) (lf 3482023) (lf 927837185984806947)) (node (node (lf 11142328850567662002190) (lf 108861181181966) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16846119123) (lf 9224281854147646013476) (lf 16846119123) (lf 16846119123)) (lf 3359035) (lf 1135039055815114819))) (node (node (node (lf 43432789794827) (lf 5534662808028219293704) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638576115739) (lf 15838576660) (lf 34638576115739) (lf 34638576115739)) (node (lf 13503584176538449985582) (lf 137453047332946) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3244411)) (node (node (lf 84628054252200188107194376) (lf 9002920909869565952008) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14430101703) (lf 135249997512726) (lf 14430101703) (lf 14430101703)) (node (lf 13946297033705294348346) (lf 9224480033421971603530) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 981874339434151964)) (node (node (lf 1324087980348203042) (lf 9076842996352382992396) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 120410819158163) (lf 9076707896060143026202) (lf 120410819158163) (lf 120410819158163)) (lf 3178773) (lf 1116991671687995444)) (node (node (lf 16174686383) (lf 1107963581577969678) (lf 16174686383) (lf 16174686383)) (node (lf 2072781) (lf 134151559610406) (lf 2072781) (lf 2072781)) (lf 3260743) (lf 7895909108658213191704)))) (node (node (node (node (lf 10268844169) (lf 8043618180232095678508) (lf 10268844169) (lf 10268844169)) (node (lf 134702859460773) (lf 9076842997451894620174) (lf 134702859460773) (lf 134702859460773)) (node (lf 1908841) (lf 945847188595556390) (lf 1908841) (lf 1908841)) (lf 3424599)) (node (node (lf 792713258540826760) (lf 1125974681820758024) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16980091067) (lf 1126010965704917012) (lf 16980091067) (lf 16980091067)) (node (lf 68727597867061) (lf 945866977925742642) (lf 68727597867061) (lf 68727597867061)) (lf 756683906732064784)) (node (node (lf 1286173) (lf 675616911396077580) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 9224416954439885979670) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16980598973) (lf 774711499381112872)) (node (node (lf 128104984289447) (lf 7305586271203111387150) (lf 128104984289447) (lf 128104984289447)) (node (lf 52232641470487) (lf 9224119724561060380708) (lf 52232641470487) (lf 52232641470487)) (lf 3490077) (lf 1080976068271767587))) (node (node (node (lf 13624369291) (lf 78072707817486) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669479) (lf 738675003700232212) (lf 135802102669479) (lf 135802102669479)) (node (lf 8255266891) (lf 13556596786) (lf 8255266891) (lf 8255266891)) (lf 3342691)) (node (node (lf 1243039680132481045) (lf 9224065665972369047560) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8523341855) (lf 8707556839604143472662) (lf 8523341855) (lf 8523341855)) (node (lf 69826975031351) (lf 9002920943954426413126) (lf 69826975031351) (lf 69826975031351)) (lf 756688304778575896)) (node (node (lf 105014031999119) (lf 90169349013516) (lf 105014031999119) (lf 105014031999119)) (node (lf 15906480331) (lf 9076545766473557393434) (lf 15906480331) (lf 15906480331)) (lf 1056881) (lf 918828892922937388)) (node (node (lf 130304812884133) (lf 738668407570071566) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973401625) (lf 1125990074983792676) (lf 5973401625) (lf 5973401625)) (lf 3457325) (lf 1080980466318344259))) (node (node (node (lf 95118293082253) (lf 15570313320) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 945846087204503572) (lf 12416639157) (lf 12416639157)) (node (lf 1135039063399416012) (lf 115462277578826) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3178869)) (node (node (lf 100615985488019) (lf 135249057988616) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548465) (lf 8707610882799672016918) (lf 1548465) (lf 1548465)) (node (lf 136905641238713) (lf 9003056054142271029322) (lf 136905641238713) (lf 136905641238713)) (lf 756694358065217564)) (node (node (lf 1315075283132653602) (lf 7453376395475658784780) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 13893189774) (lf 1062934181702942746) (lf 13893189774) (lf 13893189774)) (lf 3211529) (lf 1080959575597277230)) (node (node (lf 96768768655502) (lf 129751902421006) (lf 96768768655502) (lf 96768768655502)) (node (lf 138003407855819) (lf 9224416962136467374116) (lf 138003407855819) (lf 138003407855819)) (lf 3522875) (lf 1144050653250650147))) (node (node (node (lf 9961593097067841052682) (lf 7305550239107557474312) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11585104751533025091610) (lf 16778215444) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 111225898279995991998988336) (lf 135255500439656) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3375485)) (node (node (lf 12349284488) (lf 8707809033486695284744) (lf 12349284488) (lf 12349284488)) (node (lf 15637995657) (lf 945838390623223830) (lf 15637995657) (lf 15637995657)) (node (lf 140204578791643) (lf 9076843034835289964626) (lf 140204578791643) (lf 140204578791643)) (lf 1116978477548462108)) (node (node (lf 100066833784994) (lf 675618010907705358) (lf 100066833784994) (lf 100066833784994)) (node (lf 981902380739747986) (lf 945840591525789722) (lf 981902380739747986) (lf 981902380739747986)) (lf 3293461) (lf 981884785264377910)) (node (node (lf 11879653521) (lf 8560181040999756775438) (lf 11879653521) (lf 11879653521)) (node (lf 6376087631) (lf 945847186716246054) (lf 6376087631) (lf 6376087631)) (lf 3195211) (lf 6641602569237720039448))))))
set_option maxRecDepth 524288 in
private def p28676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x358a2f7c03f1bc903de1e080f68bc314ec6e8412582960492091c14b0245049e0a581268a5714e4295452d8a7214b20afc15302bd0bce17282f282c3054c0b0409b829e026a241c53f090503ce0a680f281eb053407a450f8a76143a289c53b0a25144629d851086370b9c18d431d85ce0c7218cc2e706310c5e1738316863f0b9c18f447f8a7e11fa2efc5ef0bbd168e31885a2800b178400245d38bc2174a2c5c5e10b1516062f085808acf17842b345958c4a16522c4c6250b1115fe312857e8adb18942b645658c4a15922e3c65d0b8d16fe32e85be8c3f19c430f461b8ce2186a304c6830c11176634185d88c431a3c31046418cae19822c9c6570b2515f632b857c8c7b19a4327456b8cd215aa316c6750c85157e33a855e8c5719cc32f46298ce6190220ac63d0829104631684108bd718ac20845538c52104216ac5eb05a900162a980048c4714ec20084eb0c450dbe174836e86e70ba41b94133829204ca09ac1490269352e0ab8d4a840f055c103417582aa05d20b9c15502e50bd617282f4826f052409b4d39887634e26cac29d0231357e0a98d5e8c67099c3194d2584ce36520bec15b02f905fe0ad817e8303056c0c0417b82b605ea0b4c15902d117b60558d2482cf05640b3416d82b205b22dec6710b79156e16a84110ab617b22f1c5e305a937be16a85ef0bd904e609c808c823b02a409c811c9abb05546ae4ded887e10dc6314d39886a322233dc03b1a71078e17283a10cf5077e0ef82db03c5361e21d8d868b770b942dd45c38d1e170a6b9cd2b0b4d16ee0aa85ba8cf70f2c6b9460589f219ec3024deb9a561732178cd2f05e1360611583991b0116960a985a49bd30e9c17a4547805e151a6f3c4d9098937961f0832e9bc70b9417a8de1898a17dc335c6570cd5058e0a981628cf3195c33c420982ae08222f9c6750be636ae17282f08b4b058c20a8dab0b49377e21a8d529bbb11d46edc6550be9188e1e9852b0c4618c43494d8185ca360468f46558cd219526a2c1571a893766334865508ed17260eb85a30c62172233bc4f90cee0dca6ebc0a9027203b2698c2e51a6118ee31d83729bab16cc0ba4d878a4e11da69cc1390121194e33a86528c7f18fc20a46398c7234e22b9c1551b0d151e0978083000a151c2b940f7829602cc12c80f6814707ec0514dd383f607226e8c2990a212a062498d928c4f1044313813680c7018c15381188aeb085410d8a8084bb09741e184110aea03d26e7c039065116ee2dd81749b9b0cf401c80669b6300dc6d84dcb8d12167e318859e9b93123420e4dc785d612b26e2c0ab0922348a6d7c03b1b5d370e24884ac9b8302a46dfc0370019163e338858e9b7b037c00645e78bce0b526ddc03d0019037606e80fc8c4f168431345758b1e19c431545578aae15d22d0c68f0b4136e62638db78b9a199e33a86669b6b066c0b5420582aa08126d9c417095905ae0ac816a8c6b18d420a465b8aae196a6d8c0ad001936be054800c9b5b00fc00646818d061a026d5c6730c69185617380310635047601d811c8a970dcc00286150cae152a6d4c0171aff16c42aec6730ab916ee2dd8d7f05e5369e1d682f89b4b02b401d800c9abf086c0b1463383f205940d1462f891e107208cc1f10391045e08c8007022d182e1f485e587d60bb22e0c5e505a9161623d84748ab7156c31945599abe161219bc5590c5e10420dbc29708a606dc19b85c10c62182a343c5bf0cba1a1a346c68f0d19368e33a85849b432f741e68bd69b3f184c2c8c6690b21367613d89489b370b6c16b84410391366621784e69b2f124c20e4d9582ca0a841114d93888210726c8c2c1050935be6b785849b1f10e453b4d8d8c02184a33dc6250cf5362e2da85e98cd215ca2ebc68f0bad16663418598890314fc24082d50cb619742f44d898a7614fc22b46778c26187633486768c2f1a3c30e45518c2e12a42a886628c9b19cc3264d878b6605ca31bc637082936162db85878cae161a2fcc6250bf1360e6a785b08aab15542dd4d818b760bd46bfc5550bf515162a282e50be60bd26bec2e91ae515c633a85709af70eb40764d7985ca055469745cf8bf218942dc454d8b9e15346bbc54b000935d617483a11ae70bd41b98d718be635be33a86108c0319a430045418a8200126aac1551aa916be2aa85ae9adb0cf4176437185d20dc269ac0051a6a058a2bbc6730aed35ae0158121022105de0aa81769ac708d41d08d6288fb11f42114d698c4a185a31dc63b0829359e20a83710c7718ec6b2c6570c2916ce20a85b30cea18da6b1c2e906e608246b0c6170c4a17420bbc1d302ed357e33a85cc9abb062c0ba4d5b82aa08d46a2c4151a8a08226acc1210181355e69085cc840b08142e685450b6605d26aac2350411354e31d84149aa3172c6a7c6730b4935366a58d450829352e10a82068ad319cc2b44d4985ce10e42a44d47842e10541038d458c76350e32b85ce8a8f19a42a34d41813a00d40474d3f9a520c7a69ec6250c09152618e86010a9234ee2a380049a5334a43004d3985ce1052696cd2d0b6534de20a863d0a9f15442a780049a6b1694339854080b3048402c4d33806a0032698c2f51a5f17cc696c5450a87150c0024d2b8cea17ca694c5491a4f18e420a4d25882e348e1d683849a4319d42d94d1f82aa05da68ec1570409) (q (ReplayFast.packedGroup 6 0x122c718847b0c9219143c085650c7a195400b801906c606040e684730a4a102c15d823b043e05b40d782a7037a116437d804d129108ee3c0825302ae214c428815509ce1f4c79a83c304760cdc2ea45fd82ae05545f4817f02ae17f462281571e6e05545f48181039a36646234f3981e229b22ffc169054205aa2fec15702aa2fa40bf81831e863ce479b81bf0bfe17f47a286ee8e870ec407446ef8002055c2098f468bff055c79b81bf02aa2fa476b88cf05ba157400b8f4508ce311c1a4816d12920a8c2ff874300961bba7a4cf37037e00040ab84130bea18047a28f4788c2119c2218331063630fa7a2cf37037e0a940b64f4382ae05540c08be89e8313646244f3f83063cf67998a6c9e73055c79b815517d23ce479dc19d02fd3ce616f84888b7f16fc2ed4f3782a6055c5d0456f8102005c2ae856e9e6b1e043ec84bb0fa53cce07880189e630aa41714e3b87be38ea797c2f50b16034218fc355063d3c0e0fc829d05c536660ab84130306067462185851e0638c22ffc1cd043e0a946cc8f2f069600040ab841308c2119c20b844308820cc461f8c4d063617fc69586531b56361c23b8c3d1896149417b84ce9e5f3ca40ce81689b3336640b4474b8df6012c3a54f2d874635f222ec45d1e570fcc1764f2983ee1222793c5f90c913c9606982f50b17162c2fd4f2387be0cb2790c43f07a20c7a78fc2e71a7d3ab60aa82331d593c7601e844506593c6e05583af092a0e0278cc26f1b31372e0288453024a372c28844cd859a13342994ea786763a9a78bc27101fd3b460c784291da205d278ac3b105f13c4e1ef8497065a001c1c14f1187d60fc41c1428b80d2019c0fd80a48513068411f817e84530a2416b828a844f08a416e82269e1f00a42a74f0d9ad2198a785c5d3040d3c261a58daa9c2f109c70b84589e0f066c0bf4f05830605aa781c6550c893c0620782bf0ab53bfe31b862d1c6114b6346852c9dfb0ddc1764efb815a0f8c08a4ef9830610a277bc62d0cce10a470a84c49bab05546ea482787a2209a77ac18f02e53bce18f834b1dba0be2778c2331a3904e601d81389d9700bc7654eef8ae2020275bc3cd06e134a6019831e862f34a418b44c19d6e1302776cd531dd7350c68e4ee988f61d32773c1550b6605da321c5270c8518ee1d2863a9dcb353c0b14ee3807e0f841964ee180720cf41954edf887218e233ac2370ce93b761cc83728983149c2604e3f9c7e116a76dc17902d13b660c581729daf066c0b44ed584360582769c15b083935866b082069b07360c0b94ed18aaa192a2a4c2e70a91399e0c18e669d9f383417a4ecd89b21302765c12f01053b262fc8daa9d8f092c0bf4ec58b5a057a761c67909f13b060e981729d7f00bc2a74ebd82b21072340c6810aa53aee0ab84149d730f2c1b94eb78cd6354a744c2e91d113ad61198d4480af00a402b4d619ac20dc2759c15f1d63169c69081749d5f18b42144ead9a5a05d2755c5670bf53aa60cd817c9d4f110c1954ea584ca1392751c2a703913a860d0817e9d3f07dc2434e9d83be07840f9817e9d370b3c0a24e99804609b407f4e9788f638fc22c4e95892e0f8c05683829d2702440468e9183ea029a747cd6906e53a361d082f49bd737ac68e4e8b833a397c0bf816b04be0b241254e89874a382a743c3a506dd3a16115817e9d0715ac69d4e81846a05d273fc23902e939f60f881689cf70f8c0568e3a9c2f06bc70b4e7985be0b841124e7783f2072273ac237041139ce0a180909ce30a840f882e29cdf13642144e6d846a3472735c4d9094939a60fe84869ccf082c0b54e65846a38ce0ba81831c6605aa731c12d01a539861d082f29cbf06740be4e5d9ba2193a72dc48b040207f40b4421d843a05aa72cc33105d9395e18d845108e939561d68e509ca70e1c1c14e5187ae38ea727c26509c539361a98daa9c97125c005824e9c930df41cc82f2849f0bb41f58382849b093c16c824c9c8f12f42144e45892e0f5c1c983829c87063c0ba4e41878a0e6471d4d5d8472357271fc64d0c6938f61ca82ec9c77125c1c24e3984e6045a71bc5f905e938d611e817e9c67082c68e46398636180431c4e3188f6109a717c19f02f938b61c6836e9c57350c1034e29846e386a713c2ed0a0f0e1c1b845058a0e105c2824e258312057a711c35105e9168e2d182d4823b0f1408e45dd8b461772710c3311c3f0e1c1764e1d878a0dca2e0c5d90b81386e10a8d1c9c3313142608539057619c6338852c9c2f060c0b44e158456060c0bf41678336059a709c4d9094d197e32f84149c230bb41c38e0f85e638366b8836e9c1703c406885871aed38262a78e078ba23472702c26104950a0e14082829c0708740cc816a9c03347405a836e9bff085c68e428385060b8a6fec1c902d937ee1e281169bf3065c0be4df7868e0bb26fac3531a6137ce1c38df1841612c26f2c19302bd37461cc834b05f1358e6b485ac8d07084c3414d47871a085c349c36f1ac23472347c48f0a2e142202bc0951a7615ac02b46839a3a35440b14677830607340be46758c6e199c2624673853a0722338c3370d2519a617480048cc305646e0465f9ad20dba32ecd2b05e5156668e855901a1195e199831a8c9f0f341b9447f86a60bd2208c47f0cb61042321c2e90ced18c60ab8d4684bb053412e462582aa) (ReplayFast.packedGroup 6 0x10722d1c5eb0c3e0ea209bc0c504a6168c09b4f47867a3cd27a2c3a11c59181621e803304f60f4479085270c093d066ee85fb1b553cfe1f5868e9e6f052c0a78149003e1fb274bc591021939f613480fe895709ac25584e69c7f07ec0534e31805e00126fcc33b065937760aa80049a7f10f40188d3e8897054c6af821b082a112c2544d99855207c40e145158882123c28a850888bb07041a4846308ba11926b3c109040d34fe17383551a7d1cfe0e3873e90a7105c3efc4ad04d612ca3d8c33d06510c861918321064a3cd23d6c4971e211e7e1d582f88ecb10d431a475d8afa16aa3abc3f30e970fdc176472985d2359a2eec2b304fe177409a45458a8a184237dc1b302bd1bbe21a8e968c8710ec32146a9874608cc6a3431789b612ba000c001000610fc18b46458a1a38fa2a6c2990a1d11e62a68208839f099c0e74471838205b20e5c3cf06e5071e0e382df039506ee12f816a83730f3c1b84195837e06ec1714167837206f417141518eae05440be8f371cfa059a0a8c151068a0bb41f98f3708e205440ab8c470eae06746218199032e065422f8467082e11040df8165189a0b8c0ed818104860b3462584e50a4e12bc7a087de88e3055c79b87570336233c0cb89d508f2252404f809508e111e679b819502a207041a48f2b08cd11c60ab89d5188e06540a88413187e0d541af86a888270cec22182ed04770fcc22f41519e6e1d5c0ab8c470336233c0ce8c430306311471886490aca005c0498413187e05444ea8095129237341fa8d6c82a3055c2098c3f03061d5c0a88f370336233c623819d1886311471886490aca005c049803d06b6023c0ed823a8827060c3ab81571e6e066c4678c47033a310c6228e310c92159400b80930c8a18f40ca847b082611e4238894906661e7c22c81af07f21d2a238cf370eae00d423886ef037a05b4151806488f30c143ab81571e6e311c0ce89d506aa0d7c3b24471806a076c04582cb03010cae01e835b065506563ab8f37032a065c0ce8488832b1d5c0be81f702cf1d5c0be817f05923cdc2ff86fb02d5054679b875702a206540b381db1d51059e0b38f3702a21d5c0cd82bb10a605fa0b3cf370eae05440ca847102ce076475441679e6e1d5c0a8819b032a059c0ed817c82cf3cdc3ab8151033606541718167039202743ec802488e33cdc3ab82bb02a31d5c0ca8f3702a2067472f81db03b211c4218875d0f5911c63ab81951e6e054472f81cd02ae37e46238c3d082611e474f8f3f187e0d446ee8daa82a3054423887571e6e122416d82df032e07dc429817a82a311c40ab88cf1bf2311c3ab8195187a1ca40a88c3f06a21ec46cc81808f633d246d54729832a1d5c79b81db03b208ec39487ad8bfe0b8a394c757032a076c11d847102ae310c6fc8c47187a3cdc79f8c3f06a21eb439484210f6209ac0b54f3f807a3a9a238c1571bf2311c3ab8195187a3cdc242876506a230fc0a881db03b208ec2ff816b039e0b8a11dc7570dde05e411d4151807a0544238809105a63ce629a85371e5f11146cb4edb807a023a6fcc34b02ae311c3ab8c3d1e6e104c76d84791b5617d432a8475039a397c6fc84889db73cdc3ab81950606067472f843102d6076c3ae8e7102d136663ab81570456214c121824118962b9c79c8f2e90a73cdc377816902d606ec37dc25f05c51bbe3ab8f370bcf065c0cc82e28b7b02b4620425b8aba005a0eac3a306dd073e12f817e832b055c61e87571e6e1bbc0ca80a31dae02820cacf370eae096c049815713aa311c1ab80011b5617c42fa855d0c5219342f48081039e07540ca81c11dae05a446784578306005a12dc19d1e8a05a40dc80a4832b055c6228f37188e214c428815302aa104c621847b1c62385c21181830662096c0b481af0372017c02d845709161bec14c85e7051616f400781948ddf055c3ab8f370dde233c76b815713aa30f462383570eae1bbc4678f371e963d140e083610ec91bbe7a58157187a3cfc0e6815713aa311c1ab87571e6e00042098dab0be217d42ae85e90c021954041847508f21bbc0e081b9188a07846cc8f468ddf073479b87571db61d5c0bf812d1e6e1d5c0ab81831b32006462280ef0dde3d3479c8ae69e9b039400383fb00c93cfe0ab89d5187a311c1ab87571e6e3d346218dab0be218a479f8ae71e9e060c0cb81991c62109c62284791e920b8c7a8c24103013d3e0be87569e7f36ac2f8855d0eae055c79f817c8ecb055c6218c47188a12143b24f4d9e6e397c3ab4f4b82ae275461e8c4706ae25247a588cf012a0d843544f4b9e6e1d5c0cd802502d63b5c1348f4b02f93cbe1d38f2e9e973cdc3ab819b1ce23d1e164817e9e8b066c72f816b1dae3c1e0bf82c904be39c23ecc26302fd1ede16981448ecb11ec3d6416782ce097c783475d833a09940bf475782ae05545f444718eca1d5c3ae84710f591d5e236846b0ead1d963db87d908de1d927a1c2cd0a653cee0fb848a9e6b0bb41f4832c9e1b11ec22c47d38a1a12a2340c6810a1d1e061e583708bab05b4133816886c70dc47868e128477055c79b815517d20aec11d8c451e760d8c2ea45fd891211822eacf37037e0b7c244834508cd0d8e0ab815517d23cdc15d823b1e8a311215dc19b0bfd08ee224815702aa2fa462385fd05ba0b7c79b8413119e17fc0c1819d1886))) (q (q (ReplayFast.packedGroup 6 0x3b5c0bf816b03e20b240e7c1cf05c5397e72f819d1e0f05ac78381688fa7085c3e94f059e0a05d2738c1cf1ce141ce2699073099d16ce0ab85b3217142ee01889da884b060c26b8424a17308cc7768e6702e942de25984ad215b09ac272501382aa404a850d0a11ec642b474d50b5887231aa59fcac304662cfa858c50b216142ce13d8bb29eb711147ad50b1841612ca857c217179142b678a90a101123d8a846c15303164232855c0ad15d942a60c5901ca14f31b40558aeea14b2fbc0558ad4a1472bcc0558c70a14309141d8817f1d3203aa704c2331c11427e14d822488f308cc23c509d9e32134a84dc2171dd9422621a858496e742245b95099887a18fa05fc0f1017d425e0198c3ea12b421c63150938066318a82ac43920a942460c9901ca11f054c2a7900aa11b34b4760508b9daa290a844c0331699421e21e8c82a10b10f420a508387ca0cb2840c5b902e941fe21c8a70a0fb13641d28674a0f70e9432f5079846605da83bc43517e941d613d8c5ca0e70b3429a5071828e045a837c1b300ad3de6195835b1ef141b6078818f00313e860198fa095932edc0558ac8a0d70e341b84b01960202ac6564b5995fa02a45ac500582024012834c26509cd419e162814295ff2bfc05680ab1571419658080a916b9418e0a9831187460c42566cacd015a02ac5594acd965602a4566431185ca10542fc8d691fae0dcc1888d36a0c302a45a6505f946602ac539505d95d602a45a35003a00628ca82dcaf5015631ca82cc53f0a7a109282bc30f06e502461a58090a0ab10d463250538a7614f42525051999e02b45b8504f949a02b4550504da09a02b40558abca09b2dec0548b18a097052c0a680b894bf02b452f504998de02b45a64107820e081a823cd691f39177e2ef827ea07f40fc5214d2f85ca34bc7e74a49949202a451b50458bf23f3a821c21314e137866f08f6495ff2bfc0548b5a8b633ffc0c585b11a9e4072820c0ad166540fe0568a72935f00a44d7503d94da40ee10d8c489eaf00ac0a9821b1ead40e657380a9168535c60d98d5e83ab3f3c6b881d4a06f15dc2e54d519aa2081a48fc91f0152248281ac38d03a940ce10a8f9ca06308541098a7aa05f0e346ac502d97e606cc4a2502b9de2355c7ff407f8ae201fa814c5d1040d409e0c48eb19d624072812c5b91a3d408e21a8d36a0430f94197501f86ae2d3a80ec21302c1406e10990198466405e0c490159d620582809c02f1a6d40461098a76a01f2d5421b8b4ca01b135c2144ebf85ca3afa7c6c3a11f19402e1098f9c9fff062c7ff5009830209840be4f8d9cda17347c685d0a00f31e421a8c7a80cb02740325005818602ba801c0a9148540060c18e809fff08cc0ba4ffd8bf618647c54ff59fea2c9a7f7c3a31fde3f3a7fdc0ef017d3fe66228ff7886a311a7fac0a915913fce0be818104c206b27ddc18b1da911667dd84589b7308dc6dc4ff1848a05fa7f7cd7106e53fb61098eec9fd71d7405f4fe9842e02fa6a6c27b086e35327f3c5d30cf93f960c98f979ede3e5a7f1c0f104360e340c980bf0eba3b527f0c0fb00493f7e21a8c6e9fbb062c0c988ca9fb731547ecc43518ad3f4e0038fd29faf0e8c17a4fd595e610d45784545874615140ea4fd3813a35040468fd1859e050a7e7c3a305e53e366958f8c9f9b07ec0e24fcb806626c27e4c18b031222127e3c2a103893f1613584e69f873e044ec4fc193b23efe21c89de9e0305247804fbd8a1a13da22dc16308b63eee31e85a887df0fbc0344fb99b6e379a763c5fb05e5067e16d82e1033e3b1a702c1811c0a05f27d8c2c11f613ede0c081f303593ed64ec8fb3887a27827d8c2c303013ebe1a889e0944b10d421d8a249f4b0b3c0a349959f4a265410989f49ed305847b48fa513e93eb60b08eeb9dd616aa7d5c2d10a693ea632084a69f4f16bc2e98f9a9f4b085410d89869f4708547cd4fa1879a0c727cfc2731a953e762d685d11f3705840c18e851a393e6613784e69f2f16b40b04f9587d20fc41964f93806600127bfcf7f1c253e4610a8e6c9f1f02ac4bf4f8d9ad23e2e17a8e1d869638741974f898f5a3c8a7c3c60706393bc610a8ef09f0b08540b04f839bf218fa7c0c43f13cd3dfe32085aa9efb0f2c21f87289ef708ac29284d49ac309ec1e78d609ef30fac1974f7793ce10dc4ef4e578872395a780c5391e0104de0a681369ddb055c776467582ae19d232fc2e90cbd130621d84c083df053c0f7454b82ae152a6fac0311be935360a98d4c9dff10d477f4f7580723d1a7b9c1571c613dc60a98dde9edf054c2a7425d8a7a09726fcc2e51bb906ee13081ba8e7f056439f4dcb852e372a6f4c2e51bd106a62218df8834f06a417081a69a4702ac69147b180721ec2791c4451e453c860198f209e27111478942d385a614ca7b6c27101f538361d08e0c9ed70f141cc83849ed3058410a821313293d9e1c687289ecb0e9c1794f63848a06027b0c1c102d13d7e17082df044107760bc81dc9ebb1a242894f5b892e10727accd5702e93d5e6ac85770a81154610a855106dd3d5631584a89ea700e41964ef789b23bda7a7c3a11c21177e2ef868a9e9b0d2c78f4411892a0eac1c241ef83de0da42084f4b8a4e131a7a4c44300720d0c196464589b610c2239c65308e5000600085488c3f10dc32245eb89fa) (ReplayFast.packedGroup 6 0x360c42881510296053c0558841042621340ac800d02da009c0d7801d1b6200fc41d885700a60b9c741401d9ace21444208213109a02ac0ac800d1b06085c432816d02d605340a5814f0292368409587ed003a1fca095c2a700ba04aa6d0c0ab01c617926b3c22b1ace21426c1c8510456082c6b3c841029a052c88080b881bb098c06e4135857a04d26afc2e90a9d1a1e1c68ed51abe356406084a903d20a5c0da86870bc130666958e6096830e348784b3b8312360c0b04b399ace0dc2594cb3916622cac1e58b28967336841e883cf179517662ec8c2316760f4460945d98bb20f3c1e58b388bb330645a0413780e204da1c5c20102f909f62ec827c84af0a3c12b85e2866f0e2c19b4f9f89220e0a3a2cd1d0b9a34ac7b241f7859207dc171468f891e42da2f2c491072a0e022a8c5510bca1a3c2a8c3970aa11a3e34782ec84cb097c13284ae8d1f1a3c1f887449c5708a414382c502291a3e198855102b62fa40ac8b950836002c1fc83f11e220fdc259820b0d1e2fb419f834117e625140e381b302c61d243a885ab1f3e38aa347c41b0aa212b4259826b02b62fbc1cc81590d1e463e14d82208d1f056c2a8800b00121064347811b17f62ccc21f8d8ca317084c5314d8d8c9e36347d0455182b62fdc8c78bef0aa20e345314f9f84e6106c0ad84190a1646422a8c15b23163e7c17683eb17d2463c5f7839917ee05645ca841b08320dbc2a887bb0c32142c2e98d4b04e64646277850917f5463e20d800b231b0e44127518b82b62fa40ac8b9517ee085420d800b1f3e0e045f7822714c60e343b7474784f62fea3a2c15b0016106c1c08bef05da05645ca860b1bee0d144a281c717e606cc3a4874506da1d1a7cfc15b17d205645ca8bf7042a002c004841905d6182c1fa83911f2a089c5f78bed0ee20f348c58b330b963e7c08d518b870e056c0ac8b9517ee2fa410a84191a9e18ac0b184a9035e142c2328bf308a6089c3b6518982b2089a8c3c43d17e946160ad800c9a5b06cc0b1415582aa00a4696518383a6311a8c0c12f00f945d68ba8922a17300fc592506f9a3a084c4c242b9806e42e20a9c15320dd04de15c8136a1330b9c84c517f807e43d2842c2e7210945f6172854e9f270b9c7c941ef8a7e07ba7a0c2e51e8145ee0ad8d96a127056c6e44b79860a2de25b9d09316e519a60aa8668a2f3111463250878872421a7e5c0311f95408601f9020981b00fc606444b8cc6112a8bbc02913c545d60148984a2e7084c5375171842629d2102c16d040a05a28b7c1591b9145b624784411da545ae0fc82a9039145a62d88a70a2cf062c7595165886a277a7b0c2331ec1458e1a58326a2c3056c704c4450c5d055e0ab8e08a2bf056c6dd515d86b60be27bcc03d1ef10c5e2468316a2b707340bd45858b0a376c6d5515981de03aa8abc5f70bf6350c841c5551cc93cb653c843514ed152e1d1854b06260c54796454b82ae34c4187854aa04311148414c0d888a4082603cc0d087a301a89fd13f174536de25984ad0416135c68e84c59b6e13128aac5d704fd454e1198e32a2a33c14104514f8296453a782c20b04063c128a7c14d017545365a280a915d1452e2218c44a29305ac0b6819902cd451e12181db0301451662a8443189d450e016894aa28305240a680cca27f3aa4468513d83023eac268513b8402121a4bdc43512f544e601983cd0a95190e1d08642a26f110c6e45135870e42c2899c48d09b612b27dec4371f7942c66a18679040e42c427b5131886e3152897c27b1ad544b61e68c6aa257317421f8c4ea253317421d8c56971f149c2794b7996f210fc5c74d1b887e346a65ac43d087e32d2893c5170a0944961e68d2887df00b449943439e920d0c0e083eea1eb110c87a4e5d879a18643038e5d1a51448e21e8af2a24310f4623511f887e2be27f3cfe709f144761c38d589ec311c47b082058416060c102511b887a31c288ccaf701522d4a88bc22104d612b2124c2610491097612e8018834b07fc0d25115846e0e943495113801611043174d9f9b3e35aa888c23502ed34b66968176a21f00a4494510d95de02a45a5510b887a29e2830d06115e1442607880d0a20f2c740548b868c0b18146e886429e9b10546b4864f079a00cc7a6510597f610ec5fa510388762382880d0371a3943fe63b843b18e143f6019802f140943ee62f843f18ed3456635843b18c93396672843f087a3452672cceb0876339287ccd69037111e60ab8478a1ef09ec6444b79887a10ec5bc50f5867e0f7419650e582ae43927a6c3991e9a0be2540c00b150143ce05490a098330f3460c50f1842e3582877c43b15f143b6876843f08762c42876cb17087a2c82875caf3087a41727e3c1fb1f8d43a61ad8f1488b311640af4feb9fd60582873c435169d2cfe11b8b3e90df00444374eeb9dd64072872cfa70c7d438e55280ad14a14386017812f21b235da86fcc8f091e322a86ecc6b091e319a338c5390ce1385e21a8e16a1b729540548a3a9be3135c6f850d98b0e034a86bc3f121ab0fd414550d3888a0cba868cad501522cca867cb0d01522dc270bc47b1c2d433659290cb81522b1a862c48d218943265a780a915e5431e21b8c8ea18b136c25850c382520a2a860c4db099d42fe1e8831ca17b136c25883f3095d42e61a083dd06513aa615d8ea90336)) (q (ReplayFast.packedGroup 6 0x3da079c2970016056c00481590c36166c2cf80f30b1e1a240078513034611248f38d9d021a1c9407ac0b30782096407a461b8016002409281271b3a1536059810c81e70a5c00580090b36167c2c786890a2611248f38d9d021a02cc1e080f2871f0024005805b222e0fac3a4811b02b2106c8f091df231212b4135822105ae051437082970936148407f8065071e04948f3859f08923d721c7c159083647848ef9189095a09ac11082d701b6016c88b83eb0e9236743c884eb0a6a1e6a06dc6e1052e0024005805b222e0fac3a4811b083647848ef9189095a09ac24d852102b2153434286890c36167c09281270166088416b80db0f221b3c08180ff0e2a05144ad80658012019206dc00b00120424082810d01c63db406d878f06da0ef41c746e1a22e0fac02d91e10a421d4479f86e08e93002c00487489e7f478488b841b23be4624256826b0832056439ed18f1e7d1b8600580090dc21cf43a4c29b1c551b863a486e10016002413991eb821213bc8f4c11b16a9479e0ac8b2912613eb66f78187045a3eb202dc41b23c2477c8c484ad04d6056402d51e585aa167c09151e382122d428f0c3f7222f477c1764b29926606cc5a6452182b2462488b83f707f6148459451178542477c20d8159222d3f1e20c8159038e117c0fe81c28daf002c00486cf0dae0a6428986890b3e04940808109050a0432594cfc7038d1766274815b02b213bc59485d903121c927e3c00902b2019c7e38068a3bf05641cb82268aa70efc2a951dd80a2254a7afc1591ebd476e073826301d94766005841ca3af0eb48e851d59a3e36140694ee788763b9a700c5cd0c223802239c47b08e618da8e9cc190b9947461c091cf87d20e128e6c5210965472e2488395049d42d624b8d929bdb0f2c7514ce59bda42d467251c9888a3de277cc1730b9f173c17a446980620012211c64909b23be423484229df313643368649098608ac77c817ea38b0fcc8e251c786760bb28e2c45f08ca470e0fe8488a3830d6c7534e3f80c238fa8dfc3cd0a91098e13180fea37b10f475151bb888245ea8dcc54f0ba239d271dc4451c760f7c003832ea36f125c1be51b5a0aa42528d9d1911fad46c619d844308bd0c6e843831aa35f10d420a51ad886e10528d5c3a31a613e1e1e58f86a3530e948be51a78b5e18fa8d2c0550ad634ea8d1c49309a5161621a85848caf00b421c8656a34300ac763519f8056153a8cec55d0a8136a60c48da902e9466e0c48160a3330d548cbc43d224946562a785b8a2fb0ba48be51939aca354a812c54f204946466958636a2fb42641b951419ad6164469d4e078a9e381a880c65d0b993bae1098eea9d8f0b947634d8b8102362c0b950f183123e5a842d0851a9543862208dc8a133001430c50858a9e1742763c0051d8d3e1e0028f869a930ccc6a450818926054283dc3a71a61408e26c8ed09f2719ac6a94ebd892e05462208ebc80bf054402f4f0f82a23c3a6afc1511abd0bc60a882f09f0705447c14f4d82a23d327bec1511ef93d9e0a8907a9e6f054484c463b82a218ea798c15121c13c9e0a890229e3f0544842431182a20c42718c1511c6134d60a88d349d7f054475f4d2f82a234ba77fc15122f93bce0a88f929dbf05447b3461f82a2187a69bc1511a6d37d60a88df49a7f054469f472982a21ca23b2c1510ec93a8e0a88f1e9bbf05446ef4e9782a23b7a744c1511dfd197e0a8865e89830544260454982a21522741c1511d111bbe0a886ee8c73054431c4e0b82a2382a2a1c1510a8515060a885409a77054469d4d7782a235da31fc1510c7d354e0a88d528c6b054431a4d2782a2349a20ac151082918de0a88636800b0544002454782a2151a698c1511a6135260a88d489b870d5c17a405782a2015a2a7c1510a9d36f66b48d3d1de500060a8843f000136860fc81aa9b073c6417d8fc502d51fee17e82fb035503ee13680fa8fd31fa426847f982d605b40cb8f308fef10a479382f2859f1fb40c082cf05c5162e2c582f28fe7065c0b446478c82191a3f6c17f03e606023f4c2d103011b160ff80a684930b5c110423d859603a40a041f59b8608920b3c1f503c104ae01c800c821b1b1400640e38e1a003206cc3cd0219016e1518220803b04ac421805b070e007406c82ed07f23cda05ec44308c5007600e885b0256210c02d8387029a052c17680bd01c60fe43fb836d07d61fe205ec14d029605241fc87f280b704ac421814d0296052402d80df01ae1fec1fa87f280bf3c3c840405b80b62134115816710a1016e0a6814b0456214402d820b1a3a02f4420405b80b6056441d814b029e05b40d7800d004e21048a780530ad615ea02dc8510256210c115805b047a090402f884d02cf360c420405f833601760b3816880b704ac421814b029e0524115884f00be035c06c88411b0621340ac800d040a016c02e87ec80bf3684427812b108605340a58149045609244208d83109a0564102805f00b636f43f94249829a053c0a487e9004a0b2c1244da18256210c115824510a2213c6d088409c6707e47514da19b0621348a785790afe34842e88e329b07084c880914e9acf3a5c30940bd8ba215fc05e412b803a216c11591410b0e17dc17e8fcf10a9007611588511b06359c00e88431082084c4268db502d6213c0c191410b0e16dc0ba401d9ace) (ReplayFast.packedGroup 6 0xb9c69b405b847a0512004c00901c6056407a83970e96106c02d84b30012038c0ac80f597422ebc10b8a5880130024079c3f900cb0fd417640098eae03cc02d877901c6106c0ac800909661dbc5d78a590a1a0e345d98e4b174d00263ab805b07d203d402d83f50dce0fc41f4877908320024224806508c9002602d83f50dce0fc43b680e300120564086873900d2114c0288942821b00240ac81c7053a0432071c7570aa2068c0d280e30892016c20d81590ef206c43b683eb07f20fc407a84b30ede09cc0fe849d0eea0d1c78c81c70e461ce40c5818903662544180886c83fb081c2e583471a9e34b44ab41b180b6068c3bc80e30892056422684530ee61ce40fe81c5054e0a7430580f4834706c40d2805b0836068c81841b18362069410980e308920fdc12c826f124506c60d28213001210640d883f707da0cb453841b1834a084c02d841b001210645388f95096640c20d2c009083206c412481a507ee09c2124c2770362002420c824904e30fb41968c3e8493016c3b680e3089205643bc844d08a61dcc12487388363038c224805b036209dc3b6827106661ce44a4845304b21de213bc05b0836002c78883f707e23104259876f18920e34536427182b211240e3805b0eda09643bc844d0ee609260fe81c5054e0a74305876b0dce1de420d800b001210643b8811b0a1204242778b648363038c0d88249129209be22481b306661cfa124c1b101c6112420d80090832056412c8a6d0492086c1c383e907ea01a403381fb038a0a742848c49072631347be8c4084b300240ac83fb00d2019c1548fcc84930bb40d8c05b08360fdc1f88a6d096640ea0d2ca6d0436016c20d8c4903470e5c259413387b60cb2086cfcd00cd038e09980f301c60e5c81840e3883204cc1f983f101e6043423283e900123e541c3841b14da30fc10d8c49072631047be8c4d0a120a7420c813307d2106c1f980091f2a30fc079821b18920e4c620838700b63df462685090a020b1c25783f108ca117c0fe83f50aa20b8c137827109be038c621818b0dbd04ce079810d026640c481e413380b6106c8e6410da0223112079c05b021a106c09980f30e9612ca099c10d0836002c127805b021a1dbc0658c6f071a29da086c05b001210641f883f307ea0fa43b686e701ea019439c846500d2477207ac7710dce1de420d800b001210643b5850923d503ce20d800b190a03cc6398f11021a0e0c1fa80f4821b312402d83d707b208a46498b5104f61daa07ac05b0dce002c004841907e60fa4232877100ca1dac08d91e281e7321402d841b001210640658f9507e20fcc1fa83e918ce11943738771079601942848c9281b72a6c1098ca680cb106c20c829d01b61404163806481c7106410d80b1016e1b2c1f883e908ca1b5c0218fc680cb0a14080806481b7002c0048e2a81970d14176406580b61db43bc829909d20a046e585e10e721a247e3859f0086049202dc41b083205648ef91e1231212b413591170e7a445c1f5805b00ca032c07a80db09de1bdc071827b024229b2071d11707d6016c032800900161d2408d86e1068a010c0ac812681b703d402d911707d61b843a480650196036c08680430012002c08d841b1e2205643c886eb00961a9407180f3067e049e5948b2481c71e44005800908320f441e78121020a038c3db8085065e2a4a07ac05b222e0fac3a480650012002c08d8b5501ea1b8406582972312126c287868b0012002c02d911707d61d2408d806516aa14ec10581590aa221a46268bb304ee06c47d6410d8012002c08d87050fa21e6c08484ef16a9036e065805b222e0fac3a480db09da13ac3c840db8dc2032c14b853b00ca0024005805b222e0fac3a4811b08363c448f091df231212b4135849b0a42143c33f868b0d1a2d5406d80f58dd6048453f40db883612b40ad841902b20ad42a88869189a2ecc63b81b10366036c6f78c890dee061c230804b0e5a1ac421581a481b70ad420d8401021214ac379823506da36da065c0090016016c88b83eb0e92046c8f087010f2e1f3c08480cb0fc613c45aa40cba3c2477c3e1911707d61f3c004800b00b61d2408d841b1e221e5c380810916920db43e49189095a09ac0ac84c9049214ca032c0090016016c88b83eb0e92046c370841b1e2247848ef9189095a019438087c30f2e1f3c14a8109024a2d240658597078e0db427885a10f921f8c26483b70a660b4c06182ad02661c6a032c05b222e0fac3a491df01b601943c587bb021213bc06540db8016016c88b83eb0e92106c78886eb0dee13bc065895b068244b463b40cb8012002c02d911707d61d248f440658dc20a5c88b83eb083647848ef9189095a09ac0ac80db00ca088416b80f509de13b438a87d10566040c29981250992132c2cb87c50efe168420480cb026503d60ac841b23c2477c8c484ad04d6036c032822105ae1b8414b805b222e0fac3a487910e1a13ac20181050f3604942998597096e132426586170f1e1dec1b680cb077a0ea2079cb4707962d22032c0db0dc20a5c004800b00b6445c1f587490236106c78891e123be4624256826b093614840ad81591ebe088416b81450286030c1c780f3068201940d180f50b1a1664092812704b2153207ac10d09de1b3c07a872c84b3042413d86cf016629b2086c00b00121e4408687250bb2)))) (q (q (q (ReplayFast.packedGroup 6 0x15e42be8d2b1a4236ac0b9883b0d1235da2d4c14d029616a40b0875d017116a610988508af7210430988550746210c2fa857b0b5236ac34285b5109a407442845b58b6a0ba40ac8173107634ec344c02700560034054884682e705cc0e6834b1a8220f476088628d0b210442e814d0296060c0c5884d02d6082c05c401b9072213c0a6814f0c8e006c2b080148c8f053c6d4884d0c8e060c3424647829a053c323817480371644427801b1072060c0c4884d0d0b05ac105884108bb05340a7904b06db0054101c55f0af1006e41c861310aa0ba40a6814f0036157c2ae85f11b560d2c101884d01b2215c1b680270a85036630988550746210c1cc814b02920d4c41e8dd7108e00cc06c436d8b4e0ba475388610df620ec77084330c6d080e3098855029a20e40a7801b0aba17c46d5834b0c2621541d183a110ce05642b2855f05d2043c20b849310d246b4430845d1076150c013802b005a0034753905c821f0e6430988550746210c1d0886710a2158c2be814d0296052426988411e2e02ec82580e906da080c054810f108d193e80684d28c270bf44288841029a052c0a788390c9e158c2be904b229e082c1098387109a05ac176816d1d320fe4309464f829a053c17d801b10ba060c0c78193109e0a0442646479afe006a313c033029605241e68d670c9d186e1a583331d2d185e21f83531bd9160e2ae85828c2738fc3f345eb8742378c17a8ecf094237aa2f0c8d30bb310e446c45cb83b63d422d0c2370e89167e26c83a7046e37822c2c3570b09167612582d70449154e6ed82f48a9b10cc20a452180623bfa18fc031087a0c7a03fc029012a01fc2a1450f80560b948a040ed825a0e6407644f987564742243c43b082910c61618f0286f305342a94377890e10c21baca770a9a321427c837518de0ddc5f98c450a1e085c46c8ea917563e9c30c903505fa31521bbcc450a9a32141ba8c6f09f20e1c53b8233042e1aa4299852118a90dd62a68c8509f20e1c6228a77042e0ddc62a837517e608cc2cf437586ee315453b854d190a311410b837906ea13e41c382fb0b3a167e299852185fa23621bbca770a9a3214622821706f20ddc1ba84f905ca14845f9859f1cbe3b4c5d5843321c9167e1728c850b3a426c21991d88b3b08ac11b8e85190e3e64269452185ca29dc622836b209208cc6ff85cd0ba234ac690919f02ea254c2908dab17560d2c2d987b1212915362a6839518dd153627c83870a9a075462a459b851e17722cbc2131f3515362cb8b4d188a29dc27c838705f631e417e88d90a1e2fcc0c782331e6615342b1459786d6401427c458fa1320dba2a8c3cd06e200cc174909889f30e1c57880ab18de41842a88c63079a0dc4309860109f231548438d2906a2320a2a8caf1015631bc6228a7720c2001c2c7859915e202ac63784f9188a29dc8308007070e32240dc8d6104f60f3c309820b042616445d58d6b02d6254c1fa83f3067a373479a8021082e0c0c21784ae89f32bc40558c6f188a29dc83083870aa2320c2cb8599191234e40dc8d6104f60f3c309820b0426164430e8bab1ad613e40b5816d12a6149c0fc83f51b9a321c17e90e9014916660058e088b2f154457880ab18de311453b9061000e163e6428b41191211147ca455195e202ac6379061070e318c1e683711ad23c7c641450f81860dac057810105d2143c1058217042632145d5816b03063ccc2af8543072e163a2a6c0f10afa161c6a18d65017603341048371023e04b41398dfa8a1f143c0c1854d05022eaa287ca7720924184622850f0b2e02fc2a885788b2f0e1c2c7c2ed0b1e0ce4631458f805a37dc4a9458d9a3a17342a8c55f1e65153653b8c450426412483080f10306064c63c817f045634742e682fb1b4631541d180d08a1f0ba42a08e070aba08ac287817e8a67347481b80be8a4306240c588d9060231e2225c38d06e2183c6b48d4f0895147e21b8d530cf23ef2289c1690a1f060c7994509800e09c227dc60b1e9113c626c8eaf0c6d13b621f83d10a9101ce039817289bf07fc04f445f846a390a22cc4d91cd6191c214442d81de0052215ceab00310b16362808a822b0454162811a883308d481143c7887e324a111c2df05c2088a1d4c3511d923c7a1c7c4a7068318ac31a433f87560ebc582407380e6005a197c44502650aae16b82df03c10aa608c81f105ae078209bc3ff026d0a7e1c882ec83d7117c6cc8462824b00cc015894c824700cc1e8843f1d4504260c480f7846a3ac2035c20100d502c627d85ea80d710b4244403585560aa41528807053e203c16e828d05be0b5c1fb851f07e60fb440888150212048c2cd859d0b1e155c035832f100e204c3ff80b1014e029401a80688163003c01080f7101501ae40388110162203c40a806b0fde013449384f10a6a206a058c0b101fe3a64007801f10161fbc026836703d6026a091c1250246013405887ef065f007c07f40b181621ffc0598812816302dc058880085a7103431342c5858a051a163cba318aa06cc4a542ad85360b0c17142978796152214ac43d03660ccc23d845885033c1c0be4277859239c2138c60b035109be6b683e90f61096617291911cc1092611c83a701a108f601589ae83fb36e473a41b19d86354a0d2c18b111d068e56b8ae307422b6a086c43d191903d61a482ec81c7) (ReplayFast.packedGroup 6 0x2236172888c9b3b0cec14f40cb872a032a6cccfb91bfd361e36c84eb0db535fe1a2829e81c710e40714d738f760d5c7644d6fa21235bc7164d67805221b2490c3731ade442241bc1b3129d20d663b850d18e520ce637843718ed20c6384871d08a61c3a416c029005e2482415c18f084d1d4648b8751137920a662188cf1dea2fa2340c1970332452410f82e28a7f00f4138453d82961a02250c53f0a7614f441b449f893e20a4415849d1059127e250849f1061128625084a31069127e24f8832895f123c28c84ae9ac700bc0474d51887e18fa694c8010b7134463f38d7305e51fde0c987f690030b9c400464f8732193a653c03106a6043a604c43f12992ed61cc8dd68b1f0e8422e8d6903950ed61d0838d0b1d0ab61d08ffc81470f8c208407b8366255203cc2670559018603080a280ef0ed4269407585ca01d48ea80d31e4a161c03c8d7680eb0b9403a85fb05ea01ec03b902480eb15546fc80751a3d147646289c108f6250405080950d663c9a261c4d91f26130a230c51d08c12e3e1ab8de8967f0d446f44323800e0cf46b683231b9e0bf41ad90d486473dd4191826e967b001c7a34b39800e209619c88238c160ca2068ce0101a120861e78728902f1f6407e452382fe060c7444035806a148a00cd19d0031204e40988171042128c41248178942127c41148139032205c24e881295c73b546b18e2c95c310d421b8d10958700cc1738f268fb309b43ec4473886a11ca548c659211111a62348f36935f06048048ff305b6092a4a1c47b025e1c5a262c4d9074a08dc2628e28902300ac408492785fa03e2447ce5d04f63c2a446c2e918a121a619e902090cf0b9c018908e853b0a7408b483b846a20ea427c18b109d21961d2823701a5218e1098d512039213e427901c90c3173468e485da34e407242dc43906661b2a42ac2e9087a3d32428c38d0cbd213e7b785ac909b00cc07148479b7a3c7a421c2e70a9e3c7a420c3cd20d520f611a818b10773d6470d4839846a405a40dc2e7087218fa40acb39018120460d98d34901f0e34299480b9de63972403cd770afa02fa400c0310a9d1d761e5875c8fff063c76047ef842a1f9a3f5c933129209ec4ad45df89de177c28847e7832605823e8c2e920f91cf63e8873c822b02b408a40d985ca0362225c2e90895167612f859c852f10fc14b47e385ce44e23e8c0c3167d1f3e1728d528f9310ec5c747c5806642fa3e1c0ab23ad1eee17291ae857f103c15f479b891a43023cbc03d23811e460558e548f1f006c42d478b801621523bfc2e51f051dee26d848d095a0a9486247798152039a0e0c3490382119a3bacf2902f9119e0b482ed07e601ac233442b831e10ac179458f85d2163a3b9cb5d04662cf23b8ce23169d1dbe0038e928edb06cc712476b85d210dc199802d1f0d07fe0d681a704c20602052c1ff004202923aed19306e51d460d989de8e9306cc6414745846a08dc570472589920ee22bac725193a15d45da473f84663baa0d1c1a30e7e30441d18c208e7f0e941d38c088e7b2ad411a8ac28e732d141d08b488e5b45542f147258e4a084c10a8a908e4b42bc52d4723806230fa38dc2e91abe3aea241c2e905ce335a202c21314e507b60f6848283df10140f7463b85d218ea0d2c1a50d1a296238ac02b12511c362208705891e1c06004841c8def0a6c6c846f3886a3c32375c3cd1a7d1b9e121823f05c51b867f38e748dbf12541c246d7879e367c0dc46cf86621b2e01991be868700e41a142c9872e0bb20eec1f305920772358c26d01f904561f0803f1dc6105c1c183f50229154e2a98d86811f0b9469b408d811a3f4404746a5800e472a346c1890326299a345c18f118114b67b285f908b9069644b81a5111914ae0c4818b11ad0ad629c82b50a5a095a15fc2bf0a551a261fb91328d0b34ac711465d805a038a323c445064d189e173802d1e4d184e1cb8d6c8b6b0ba431a45a986ae15122bdc4951e360fa4691457985d246ca2b0c3951f3d117617284148837440c46d41cf85363ec43f681ce868300f47c442f187220e0a0b9c3411c250536015914082930ce481040d9a35e0d5c71b408981123e92067c00b0c262152005c0d905ca052441d800b107a00a417683310296053c8d2400b829220ec06c82e50296053c1768331029a002c06791a4829b0bb4198801b10b6093c20d84971b4a033c6dd8869108e13b442b414981b237da087c2e505e1036600d839110b5033e00d885b004e00ac00680ad108d006e0a680d91086006c0a4861310aa033c2c385f71f9d036600d861310aa214406c8159109a21040a6814b042602e432e857881b3184c42a801b021e02a470888470c4e215c19e883b00560362087c00d004e0366309885500363b1a00ec43f1bd9006e309885507460e84421886700363fc40c18841003a16a4426401d8036184c42a83a110ce0e8c4218ff11082060c122814d029e066c41c8851002611742b085630416085c2c8857d02da21948a7848d1d320e1c08782ed1c7e1faa00dc84f003608ac00e86471071006e3098855109e0ba400d83010af616440b986850af215f42bf8d2b1b560d2c06c88571aee009c7538861235e218a0b9c8410c2621541d188430b5221340b9814d0296053c82580bb04160e1c0b582ed1d3200841fc87e682e70564309885505d2)) (q (ReplayFast.packedGroup 6 0x304c4b0818b0366071c38f4255882e0e0a043c2e717ae2b2c4618bd314ba03c436c850d179d008e0118339053e021a129c44d0e9907d619c829e810f008c4468099010d050e004800c810f008c174888d010e01c46cf81f518de31c463b860b22760bdc12a8c6d08f61f3412984ef035e1f5c1fb814284ab0bec44642538e9a1f348b584ef0fad07d644682f705d231c40388d9f227607d40fc81c9022a0b5c3c987890a6a11ac3ce41f58046182c17480871b3e31bc19c814385d22bb419482ed007a00fc1f989db16920504135413785d224b44b8891d126e250c4b6411583f219ca043c087004600f4446835b1049021e4468023010e02660048096810f367c038802307620ce417482fb0a62021c04c89710046367c03883b1067201ac17d8531010e0264062811505fa0ba468184df02861a9c2268f2b0d6d026606282e900d602642938136822b0ba417e84df022a1acc2938143942a025448040c585d201ac50b87090d2e025c4b982fd018a240a09bc2e91a0211ec34b809705fa0452026c04d0d650456174897514322414062c4df012a1aca04ccd070a4e3422043c2e900d61a643d387db010e284c17e88ff012e137c4b780950d71025e191812a810f11343ab87e4809b013437e404b86b60452011c69b07661bc436280230d5a0eac1c880090d3a3a6403680711b3e0bec17b913b085e138438e83eb07f20fdc6d284a11bd608a429886a301f6100c3c6814f0fd6026404b877d0286099c73c81650b3a07d43fd8181051a021c12a8359018a1cec02586e8818b053c1578137078203141298f0105a61ee21acc6c100961aea09bc6cd0f7a04dc3d4425587861c4a0a1c2e705ca05b424f84a303f2072416b828d05ba050c1258769055e09546f7860d06b20ffc206840b10111df611381c70ef91a8e17386a28e3b0a7c1d946ad87660e4434e869b07721bc417382e51b3e32ec0388cc305da1ebc181850d0d1232fa351c0b505ce33cc0388cf50a62372c676469d87660b9c17283ad189d1a6e17e8500867f353c37d402387660e4401140fb85ce01c447d8d9f11e6143447c84e10f0a23c2011c3b300460eb419f871d030601c46cf82e707320bf426f82fb085e138417683f701f61a7447b8969153602d4356869a8d3b100c34e82e70d461ecc47846a385ce1ab4495896b0d4625723d9c8f9114a239411b8d988d5b0b9c04a8a0d134227ac351c2370b05100e20186ac8d3b0b9c54b8a9f124a22544c584598a1a1eca217c491216e0fdc71e40b5962623dc0788a9a8167338c66d850d19bd008e19f83b303060b9c1728cc10f6a02cc1808cb907f610bc65f84e109b2008c3e086d508b202d4543442f892238dc12743fb85ce0b946cf8cbb00e2330c285850d197e124485b40b38f6a0b9c172871d12be27ec6cf8cbb00e2330c19f83b311d2137c04a80b30d6e143465f8491096612b421790ac81671ab417382e507f61a7454380b701661a8c34d826701fd1ed61c883b28f67025435b47ab85ce0b9465f8cc1060213843d5433f87660e4417382e50e3a0ecc1d58d9f197601c4661833f197e14343d7c2e705ca257c24a82ed049e2a1c05683f707f22d9c0908702867f0b9c17283ab12be27ec19f83af092a38f41278a87015a0fe45b38141025e37a23d5c785197105660ac815b034d1e1626c87dc8e3b1bc41d9471181e21b62378c3911bed160e88485831e651b2633686ab8b1244221d9c2e905ce0b9465b82fb05ce0ba46cf8ccf076644ec29ec2e905ce335c6cf8cd100e23364669853108f6149c3ed43b385ce0b941748cb705fa0b9c17282e9196e0ec45858ccf1b3e33444778a9301f6334c24280f11bc50e2e24683f7095a135c21486490aca3ccc549436989163cec1c5407185d20b9c1ed807118bd09ae097883080e3125c1eb83b307560eb41ed826b09d2367c173839105e23a5400382fb05da37dc17e84e1090a0bdc1fb83f91bd603e4050814106d2319c4ec853d0d5a01c4389453d878601c4201c6b5093a1ada1e1c719093a1c721b4c4a10e221eac3d987a90de21ebc36487b50d56100c1e1849d05320da429e474f8e9a1d3c210871e8efb0b9c40984a30efa13646748bd5036625aa3beccdb179a06cc4b144a38f821ddc25187dc8ed31e143be84a30ed11c3e23d84d91a091c266838d0d08f633fa1edc3b307b6111419c8da880a30ba4418870f0dba1c24028896e9b230b9462743b39b220ecc6c88e251c6f02ac1dc4e2b87223a52712c391092e093a6f4c1210db936ce0048f5a9b23002479785008f1b1e343cc849d0f2909ae6fd826b0a030b941738c4e84d70bec1358de9075614dc247826b1bd20eac00482d909ca107427e83951b6509ae1358de9072a37da135cde9091e0b9c1728e25072a3a5428b84b3095a09ac71585010a0a0a6c6c882850442073c16d8d9b02d21fec6274e2b9bd20e54247837b049d38966f48e09867238f26fdc0091c1137ae04680a71d220b6c7394de9801238246dc4de388f61b4a6f0c3eb224d376e0c580f69b9f0f148b14dcd801242d26e5c5270db536f6293841f09b213843f04d9f868a367c1764db789b203c436a4d9f8722367c6db8db985ce0ba462f4b71952a04845b846ed81e21a6a371c6e3009601343a046e38dda013c3714db78886471c19d83e91b530bdc1934d9f9afe) (ReplayFast.packedGroup 6 0x1d02059cea91cbe0c0a038cb3d1a65013644680b3039a0ba4026817d00e2073c236837a80e3021c14f807105fa02f2038c2fb010e0ba414f824b00e202640ff832b06b600f420b82fd026e0ca41f480a707ba0fb416d8deb0a6a3c5463690b704d507fe043829f03fd092e8ae81ff809a07340be80b305d20dfa09bc1cd009a05f405982e91db60dfa05ec2eb009a0bec05982e705d202f466788ef051a1cba062c9cb1106063c50840bd85ce0ba4667847b19a1013617d808705fa073402681ff03f2103417580bd010e0b242518023081a021c17683f507e6457430580b302b607340c082cd05f60bf402681ff03f20b7c16d8e99014a0a7c04b82eb018a12dc7b18f2f028e100c1438117024204dc23d86e30d65031617580b3039a008c25182fb1f320ecc04382fd009a07fc16d8e99081a4574052829f02b6025c0c080c5135d0136251840d039a056c04b900905d6021c176819708260e5c02682d7044a37f2026c04d05d602cc0e6802309460bec17c840d010e0bb41cb8f9902b6060416683b307ea0fcc20983211d324574052829f012e402417e824b018b03141ac838b028a037c6d6438b85d602cc04382e923b61de4003838b065e0ffc680404d8166128c0ad81cd0302008c17c840d059a0bec04382ed072e3e641fa83f305d6104c1908e9922ba029414f809705fa12dc7b18f2f20e6090c0a38403082e3cd401f812108f6013409b412185d225bc5098aa302422df2166c2cd1e71103625181cd030208ac17d82fd03060bac05982e705d2073c66788ef1d322a4c20682cd0a6a14dc7b18b0b193e03c477586d3179611ec8408cd0881b0b9c174808705fa073c47784a305f6333c0e6818105d602cc74c8a93081a03c45858f6309063a941d984d905da0e5c66a44a3810e008c05982e906f6457414f837e86f7021c25f82ec809b01343d042eb85d6021c176837b05f6121425184bf872236e2251c0b3010e0ba414f846d8f2e0dfe5f781d313b50dee04382ed05d20b941c88c5085d70734035817c809700fc1f08ee3065217b402542d3815635ea059c0b3039f0e440a0c08705d904c6027894e81670ba46384087894602cc1bd82fb010e0416056849c81670ce4280846d01660fac05ac49505d60df2059c2fb020a249c08280b305fa0fac22c84e1026102ce17e83390166041417382eb0c1646dc1bf814108b2138427580b505a62c545868abb114a28dc57e8b1709be106410b827b15b21ddc3ca859d039d0b4e17384ef097e136416944bf897e1f1a277c8f101e22a52275c2e705d21b5435e84df025e2ddc82884d916e9137e58a8b0d09b22c4a169c8f901e22a72098c0b306720b9c4c58881140e28344d08db71415041605583ad093902ce19c80b306ba0412059c2fb09460ce4173808702620fc41f5849f00120d141a383f707f211646d2896301662dc4381413182620fc419c85010672128c04382e705fa0fac22c837f06fa0d141fb80ab092a121407c84e10fae1f543df82d30da504c604384a306720b9c175837b05fa0fac24f845906fe0df41a283f70156125407c8531026211ec26f8ce682630b9c58888f519e204c454c44df85ce11ec6748dbd19d512fe0638718820b0414251c3391b71127e1eb91b6820b0dec08282f8893b0fac1f8837e86f70b9c19c8d90820b0ce417382e51b3e01c4082849d06f60eb465d8cc307d6158400483f71b5e32fc5b3850d04f608a43cc449d86720b9c172846d192d0dee1bd846d85f6021a1bdc2eb020a0fac1c1849507710416038833905ce0b941bd80ab015a021c17d8301192e2d9c4748cc3150e2c1407c827b01e21b4436383f90d76041483386bc88d7149c370440385d22c6450888fd12da100c550440b942a28642938a1684cf099c61e42a19cf20a840e4413181e2102a090c12105ce0ba436e87070df21c0c098862288b30e54248837c881b1b4c36d846d0d85102e6c386d08783149c1e087cb097a1e1a201c0950dd90ffe1748a1119f225b447e845919f90fee1748d031202342c4b8845914290f0e1a5800305d212141e18a1112da33ec60d88fd17b2074c04a81891b150f0e0d380a107fe0ba405081a7078623fc5098c1d07f625ba1ffc2e91202307c4b88a1507f702540c7869e8787000c174851d08f63f7439743c18fc21f1c25f878287671f843b0846d0fa90e2e174870f09b21f3438b810517010da60b685d5213d0d6637a870709721bfa043c339010d099e83a8b4481f70fdc85b4087810e0c0c17583eb00e2367c17382e905ca32dc6618cbb01f612543788f11150e0fe41fb895f0f5e02b42868b67197e048425686f9099213ac38340fb85ca0b9c17582e9196e0fec21783f70f55021e175802300e2367c17382fd04ce07d41d583ad07ee10bc27080f906b2021c47880b3161a1c4454a408781f2008c0388d9f05ce0da407d8193031e021c1408c17049a2b645fe84d9046e1e0a1b4c2e711ee064c0c78087050230521acc2e70e561ccc39886bf05a7127405a426785ee0bac17e802300e2367c17382e904ce3c5419c83f711de333c66c8cd116160a34399838b0a1a3352146c193031e2f2c1408c1284d70ba46388c7718ea36f46394267867209ac0118d9f05ce0ba4667853d06d2396c133426b9b3e0b9c174833d199e121429e426785ce0ba45e58cd1199e))) (q (q (ReplayFast.packedGroup 6 0xfa600183e90c6d0d9e0ee8b48850f0a1c5a94325800643c2143cb25168e0ffc2038301050d0c8639c877116890a1e143832100060dec1b38b42850f0024143862f0866000c1b586370e722d143428b4e850f0bfc2058321050e22dc19288ae86432e2c45d8b6108720c82205c009000618bc2198637115a0fa669083e8880f1c341808003080e103445d440785f60624203883b16d6102c1d082e4880f101c5b0440d915e08d410a8eed087a22e2143c189050e20ec5224407915a101c5a1440b80062d8445d893d031200b48ca8e8087ff0ffc5a44407842a20e21ffc3ff168d100e18088ac87ff002400190b5210e18dc690830107d222b20eec1dd03bd0ff60048d9287f72de45a343ed87323ae21f4c1891d022d0a1edc18b07a718fc2d7901d14a90f061e08b64878710fc5c48b6503160f0607b8a56877f08d47f68a4a86f300241bc43b3805a3bfa1c7c0030a9d0e2e001863f0ba62d0c11a8b51168637fc521437f892e2d221bdc43916990cae1958b5086f326cc6998934864b08d4192815886cf085411a8eec86b308e412943358316094a195cb43107a2d2a192cd431c350c860c482eb846a094a174c18904a50b9e74d80e485bf0e9416f42e58692384216fc6c91e950b3637387e905c50b0e82287ba8533000c30f850d0662387c254428da2ae3982143c38d04363b5457190150b5612f47d4426b874a08e48848d851cfd098e00191a70ed9098600182351c0e153c10585b9200205aa129c0031ba9092e00190e48487000c0c4885c847f1fdc6f88d1083ef000c77641f181e210aa0f2c003071d077e22c83eb1c7907761d581cf872a10ba0bbc003232a05da0e1c60b1b8906de001854c835b125427c4167801244da0adc1d30b0904ae004812a82b3000c21c8d52829f002487041479ba245f20a0c175026f16e42b28f328263084c7f5412187522782073c23504662c5206ed13118b9031e1098a78818b000c2b940bd8b9e05d2052c2131485016e02d80e681430e1c2a84097988a43dc5a64087800634da026c0031d11008e267906909a9000e043829f000636e2008c44308c9000e0e782e505d23144001835b007a021c4114003818e000c008802305f1004617e801105d2073c026817f0262077c3508721012e0bec0624097809a077c34a809680070bf400882fb014202940c087ed000601460d682d91d39000e04382f7014a014400881811f560bec79487ed05fa02840ac80970006073c17683210332104c1cb83f307ea0aac0f082cf1e320fec05e82c3022e0f0409040a585ee0bec17e80a102b2025c043804d05ce0bb419081df00d60e5c1f9875b0eaa1a843ac84131d323c6425080bd07fa0d9c19a86c30c120de2050c01102fe077c008817f02620bec17e8087039e013434a80970786013e8e384432389000e0e782e900a22864008804d0006241402789750142025435081df02fe060c01182f9069615ba027c2e9039e01440528d0e8023014417481cf05fa0044687804f014b13ec17d8d091a02121423d8697012d013e17e805105d2073c0088905143201344ba80a1012a1a840528179009d029617e805105d2073c0088905143225d404a80a10d3e0bec680818f0326308c1408bdc8023029402881cf0282056c04b8f43014200440bc8281028e367c74f82fb01ba3a9409b40dd85d2037435986b90d3e1c242938cfb03262f6a0a3c17905023d0c17482fb1e523a9409b80dd0d5e1ad435986b90d3e108425c8cfe826f0ba40a388fd0e6a1f6c21087e081bb0ba409b80951422102c06e89c0826f0ba44b9897112da250429380dd83261cd2008c14102b6025c05080a500a23d0c17481cf009a402400887670d420bec3ac840b028e0254272897309721d82062c0c5026e02544a3818f12d90046052805105d2073c02680230132133406e87210ece1b0c0a3801101421a820a3c9010a4e240a052c0a50283077c063804d0d42013c390813105fa0ba40e782fb026e004413186c2826f232c47e818b118904c617e82e9039e013404382ed02d205ac17d81df238612ac73e87210d421d7c3b086c30842004447e404f809a021c0ee826105fa1d54350836705f606ac0d381e503f20574176873707e6013c0db8762818f026417e80a0814b090c06380a502ce05f2063c15b012e08fc1228243096e014417481cf009a021c09b81310046077417e87550eb21a8407e8535029e0d9c36181470ece0efc3858407018e14e42d14131810e0ba40be87270d3e07840f881310e3d04de0ad8097047e091412181cf03060a040be82fd0556078407e81f703e20bec0a081c309ce424c22181368387092c0c1808705d21d3c36a87a303861ad2125c183010e0ba426b84210e9e1acc3d086d30387013c437414185d231b2028c051028104de0e382e918e231bc5d38c6d106e3ba2028c4451f2a0f6c028832505f1014601c8007010e40841ed844509d2073c1f983f5026e077c155805108ca07c40e18e5f2389014674d808705d23a7c15480bd00a2284c5be82fd025e476c58d4137809a021c17382e90eaa1d8c3ac875b0dca0ff41e982990c4219fc288844908a602f47348736817b013404380bd055204da05ec087017a092c22784530f41092e04387a508a21f5a0ffc27b040d04de3aa8763089a1d7a026c1cf009902f6043875304a6) (ReplayFast.packedGroup 6 0x1a5c5a1837b0d762c9234bc0ab23950dfe5a28b49168e032c592837f05f607741bd86968d771a745a8437f86fe0ff235cc1d91c5d1ade0188147828e3a8a35ac43f00391ace10a83ed889e3e7200ec01d07b60d2c6b483ed05f11abe6e88eb88d5b0f2c69f46a796861a8e34d8a428d4334c47208ea28d3f3e9c79b46358c6a388a34ec4070b5e0ffc6a18fa28d37084c12546998062021a34bc4070b5e0ffc6a18b511f462d0a34ac215046e00c42b7469386a241ea290c52108b91a3e11b856e88070d4400e43bf845607da10dc21b09990e2e10984cc81972ccc006c0cb08062d1c1df800d164a2de41c5818b07f6353c5a185ed1f0a294a1c5cb85171210fc1e58edf149900360068b470d1e2c9424983fd06f60e2a347c403169513fe0138086877f00342018b4b164a123438084330717062c5a185ed14850de623d87fc81972d24201800d168e032c1bc8b7909fe2d2c1df8b4716f20e2a27fcb27165a13fc24a918c877f0e4478d43858c461fba1bcc0cb001a12542018b47164a0de4055870108660e141c5c38b16850e165c28b5d209e41343b984d486f312541fe8b4b070a0de421c8b5f171640ac55f437987160efc2d68d4f082a200401683788717062c1c546238b5e101a27fcacd147e08cc26a438b87f6094c6a7823307150e1624a83af070a008c27f870086cf16bc79b40cb801a0d9c31180cb092a1a1622387008c6b34ac1e94623801a0e5478d84950e020f5c24f8517096612b442982210e4a134e14d850486cf100c0068b4709a6188c5bd8b5b06ce2e0417e88b30fde16bc79b8b7e8c47003424a83ab0722182c1be40b587560f5c05a829e89a72cac59384950f8607745598b2d0e0208cc21984d5147d100e5928635168e003431184d316f22d0c5a8821507f6100c6a7919a89a7188c17d84d3168919fe1c7902889a7136c2468b5516862d3c52183cb06a2084c6be839909a608ac2f988608c47124c1fe837b05f62d141e98623169d19d621980868c6f0d442bc4635801a2d2459286350ce62d1c24a8b790c6e3c6c1d780ab239d19ce1ca874b226518fe2f881890aba3cca31acb4709260ff41bd8b25169202c431a863787fe2adc6a18b511de22d0a31ac3af0156394212fc21303ed02c624984db072a1dec89990c5044202c412f84d08c2f00c430b45079aca141c85846319aca102a317c2131a3918961c785b88c470d442f946218366133230fc5f307a505ce21e8b4e8007000c6a84071800605ca004c00900e1006600180188c1b000c427460980063e5a261c003098517b6001885c8a47000c29145cf800620422d9c0031fc91696001880688d3000c23440b1801202c20a6c0030299168e0018d4c890f000c243459d800646ba28fc0030a3d01fe001807e8b0b000c8dc44f1800613c20d8c003036115ce0018ee688e7000c239456f8006381a2a7c0032359153600190848a97000c8cf405f8006017a2a3c0031e1d150e0048dac8a83000c2a541578006055a29ec0031d6914be0048dba8a3b00246cb41558006055223cc00308f114460048f2e8a03000c2d944fd80064232277c0031e6113ae001901282a7000c0a944df80063c9a26ac0032135133e0018e30899b000c69a44c180063d5a25fc0031ee512e600187648957000c75644a380063dc2250c0031bbd120e001867488db000c260446580061bba229c0091b6111460048da4889f000c7b7444d80063772217c0031c1510ae0048dbe884300246d7441d8006150a20ac0030a8110360018d3a8817000c6bb4407800618fa1ffc0031aa50fee001863487d3000c69343db800610521e9c0030c6d0016001800480af000c02b43c38006151a1e0c0030b490cde0048dc885d700246e042d5800618c214bc0091a650a1e0018d4484f3000c6ad426584160c5a0f1c0091b2e136c249879107561e6c269852f09fa099412340bd81561792006cb3300062d1c143800d17262cbc21f8b63017a0f6c5c340bd968e02f45b18b930006062421f83d2817b0c0445e400d850e2c940068b47052e0bac05e843f07820f2c0c58187030a21244258b5d149a2da411a86250426078c1d0827504f21a4c1a6834f066e0b5205ec00316ca2dbc5c48235074230640c580bd0c22415c31b42eb968e0bf41e188b5117e0bac45743c380062d1c0c483c3087e0fa42da8d5305d218a46b28e471d710fa65ae80f714990f0e5b2823507f60ba214bc2fb052e0fa41d083c287d3000c21f875c87870f0c18088b0878710fc0c483c184b22d5c07b8a46852f0f0418088be839f0a5c7108f7c801b2c94143800d039e2d1c1e180030c6e18fc69085af0ba60efc11a8175031629346ff8b84877f2d745b08fbb14890e2e55e8ac11f7628c20e7c287164a00345a381cf17062dec5ad82eb887e062c17541cf850e2c940e7800d801a2d1c1df843f07150efe0018b65172208d452b8b79213500360018b47001a2e0c5ad843f077d0036004800309221a9420e830108660034457888b046a3fb2006c00905d208d411c8aff00190f060c483c08657063c1294321874245f2143cb53168e2c9414383ff06560024001836b0c5e10cc31b8d2b07d20bf419043e987d222b21ffc287164a2d1c1ff840707fa000c1bd8b51169618fc0c585af2115101e24b8b7b170220f45ad43ff850e2d241ca85170d1d)) (q (ReplayFast.packedGroup 6 0xbc002860700121d848cc80e319051d8663086ef18c91c7600482fb0e391c7e28e8c688e3b00bc0028607189e466462b4711808200241a482ed070e154437a802f1abe1744386870281430d240504703987e31a47c88c668143028417640418012040402081428da30e3c2e8871e898313f463043df993a333436888ec856b1b8c6524263846a44447408d551cda131c0c282b484b7084c40a40099b660022093c23309dd00260938009174d055612d8414824f049c810833d02aa049c1f2902104c600241ef803d129e06a4637842103662bb411991671d6631b4225c189060223521efc00907be049a0aacdb3001213040aa886916910556004812707be4084131803f13b6253c3ab8aed0466055463843dfa042098c62043bb892e0f7c05582f084c702b43d64127898200246d98b488013049c434800880eb0e8c1198074849b063c026400980122c940048127088a0cf47a984fb0e0a0f145a68b510896290a093c14900122c9438e812720421084131833b181a0d2c126895312aa24a421a8578849b098c09390210676071c606834b0e3a472401e8445084214741b5816f049a0eec38881b30ec21c0c1d1823310391c0e519870315ed1d865738ff70af11c466228c870e2229da131c71d2392049c810833b058e0cc44a58c5718aa10d4131846511a20c04629412780121c7429f8a4316862d34093821302c6353c87383fa8ebb08d42f5471d8e3a1d743b090210676245c4a984450a3a25641d080d912a91d8600489330ebb1c743b09021007e0cec3b180290eba277a3b2c75713351d76222851d13ca1d743dd89e08ec730341a580091a620e841d1803f088a147488c81428ec31c7400489b1005200142fd901f1b551d0601f87568e3b002438e81490e811d5e05481428e3b1d5c8108331067630f44a489d50e3a311c01482ff09fa310a3abc00916851d064d889330a8e16e45a791110a222d4a004c74100121d5c3a0803d098224fc0158df9071e17ec36e8bab0b3a2eb23abc7570e831d0438b84c1175a13043af8d5f0b7226f4888851117611d7e015802f12291d766b485f907423e2a3adc33100b11d5e8e484c117451d062608ba080131114004471184263e32260c71709810cbe19e832e8dbb3c2475346bd825a03aa260c4c10dba1d043ab803d129e0f7c0d4895512a61af438847578dba13043a0803d0eae25223acc43512a91d5e222851d12b20ab411a85d31a3a084c491475583523a9c1e2834b1ae91d363868c488e831b742608741005600f4222851d0e9a37e42fd8711188231d43a9c2130e9f08d42b7474d94e635e4388474189821b743a6802b1abe16b429f87410df71d3c0c5860d0df631123a7cc4318f2084c310474d8056111401e8df9055a357c2d6851d0602237c3b6853f190d1d0653a872f14ed1cee28e8c4a8e6f225c3718aa68e6717e4730471187be125c79183f11c91130638884c10e1e2754389c9dd0c1a2612260c7110dba1c4c38787330e1e151c6fc85b90bf6130476c86ef0e1e460c39ac60d14f1130663683df092e382453a8c7d09820e1c72447138dba1c4438947339292254430689228e5f062c37d47138e1e1cbc3898c7b0e630d5c087472f9bf21864222872b86760bb41c3810f0e4f373c1b847198bf63982388c4450e221c3c4ea851d071e27942e8823520dd1c4618084450a3a1c3c38c894910da25640c4844f0e211c6618084450a3a1c3c2a385b90e02123c38c471d988a054c46747198e3a1c62390c4450e011c7e6208c751f2231ca376cc4118ea444463846e1805e1b8236ec6ed01321b7238bc4451ee91b7637691c90e1e1b7422287171abe16e46fd87190e02124c38e887b0dfa275238ec71d0dc60c9410a8c468e3b236c46f9111119d1c6646e89e30dc6322a38bc2fd0dd91c4e0c586ef1abe25543a48ec48e2316e4740470f805600bc48b470b94ea29e437789848e1310d420347079a9e12e237ec21506491bb63768c53187a062c22287010a22123c62d883b18b11bd624983fc8ddb111428e86ed088a1c1427d8c59187a316c62a8215046a3f640fb46ed98ae1bb437a853f0df91c0e11a86828c6318c41b846fd8dfa275c37186ff8602234237ec02b005e246a37ccb070dde267a37ac4df18a913ae27589d68ddf00bc27e46ed8056252a374c3f10772127a36ec6dd1b661b9617d8c508dbb1b746d98c51239214443728a11142e27b40c580f713191b9628884450e02123c0e986e51db216e4017838e8dcb33fc6568cfd046a44446ab8e1a8dc70624370c6251d811b766d98c708db700b47514637887a18da36cc2910e591b3621e86cc8dab02ac14b425f846e097a369c19305291b460c48e808d9b0d4435043bf891a0efa364c3311c791b1e21f86988d8708dc0fb46bf874237d21dfc4db22790dfe1df852286f740c412540cb81960dfc5a38b250d7e2c9424983fd06f51b0611b828686ff0dfc0658b47164a1afe5bc86a68d773a3c22e46a385f607721bfc0cb168e0dfc3518b53164a1aec1bdc37b16851af62fc87ba8d772c94386836b0e722d0c5218b511a8e385457146a396a62d1c35d8b251686032c1bdc37b0d451aee17e80cb22da0dfc5928b4314862d4481888ad071a0bec5a58f7f0fdd0dfe0658b4706fe2d2435d8b4316a62c9455b8a430426168235dc49707fa) (ReplayFast.packedGroup 6 0x19b47408d1f1cda3554263818503a2083c29c827f019e095a2e0c6e30b8211d40dbc041006220042dc85d10df2001427480cf0dfe1bd40db8703042a386c2668609045a06140c5885f0cb51c0e40d8c84836f06dc38246ff88d2323237cc4e9046a1d3c7408d551a3e083c0c2818b03a209fc067885f04af175c12b46e38b8211d4370c031100216e437086f905fe1b8c0db851c8dc7237c3718c8c8df300c400286ef98b6124c1fe881b18a91b86740911103121c0a2e0c4750012010406585c100520024215894c8da3350c25146a18b6e350c8218e6c8b8316fc2e08213042a1a848bc870515351a8635082fd0ee116fe1c785b9000a170410a8407086614742df870519e516fe74081890da106d614881b50b7e09fa348c00914e1196e68e8207045e1b622e0c38f0ba213a426686091a3a081c0c38185045e0a4413f885710b2170232cc15715dd195e62c870d18a915ee23b8c3e8aaf310c8c18d291db111de01880e3188911d604089d5082300c40f6d121010d051631583fa824f46d434c4081801230fa039d1b5080d0106020814500e600240f680ab01021be401989dd031612ac7c7901d0b5e3cdc0934081815600bc3b0838f0b7202043068fff14650206274808118f507b6020807300122754017838f0b7230fc0f6876287870f3401982b586a246f20a2c00900e6051415a89d500661c4a15ac009008201cc0a28033100216e415a83c318da18347ff905e878700cc002860723321cd401980050c0e466463d42b5808201cc00482b502890c7e82c85e2856b311c0f6c033000a181c8cc84fd06aa074c1e18b00828b30fc3b08a070316262c7da85ec80e701cc0a28ca713c200cc0f1c3511e81026e2fd8e4c80e705140208073006605bc04d81ed056a0e3c2e88ef1057e28042bd81e3144d0afe0198842856b02ac4cd41ed85f627a204dc0330156107c27482b501022bcc18f8a78810300cc20685e9000a181c40086590b72074c1aa843d0dc61b8488884c10106020423a8477030a0afc1b286910aae196c04d865703d90ad60558497056a0bec64d42b5806610342f481d306aa1b8c76586ef05fe2bea0a2c009008201cc0a289d904c70f24632414593b202ac24b802f071e16e40a28c650dc641e458282ff082105160178c9705fe0ad2039c041001201cc131814513b600cc0028607079a0c8440d861514522a04511461586a2465a131c9d9028b00bc00285fb1c9a098c62f407380120514039861503120bec019838f0b7227f44f485511d020e1c50182ed0e3a1b3a30ac2fb060221fa039c009028a185417d8033083a157c0028607089e16e40c48c51079a15441c382ed066201cc18c461585f61bfa260c355087a18520a2c14505f627ea0a2c02f0da2003c17d84c0824f269c4f985b1143501060048041024e05144ec80330d9a2782312cfb5010d15ee51489930ea627ca0a2c127008200242bd89d70312003c080870b028a1be4019838f0b5a16e43be901d071e16b40c48ed513ea18941d585e48efb25fc4c38fff131d1be64c589a1140e16c44f54145875a016c8ed80ff05b205122bdc12700821be443f887510fa0bec7e488850b6221dc2bd80f7110d1cde10a89a88df3049c37c873705fa27a44c489ff031640742d78f3714011cde01982fb10862802385c2fb13ad18964fb89ef133a062c3128e7e8df3002409389d88ddf228c3e188e2882323a43e188a4824f1bbc2088127005e010400285fb0df23934017841d1a421df438581890dc61cdc7ff860d155e2a3c2bd8a388e6f0e3c2d6901d0e6d1c2e017877d083a348446b8fff0c1a224c444857b11391be637c802f0dc6311a37cc127119d1a8637184fd11e1104620880410dde0d4c0178497076a1a82377c127005e1bba15ac2b511c91bbe00486ef0dc63192377c00911a5130647486e31979104617d8127005e315c37188d0824f1304377802f0082125c20e8d210602049c1a98df50d420e6421e8381070e1c2c2088aa71ffe28e2208c02f071e16b420e85710816350c2be8213203a03042b78207020605c4041431f8426055a093c02f083a348424b877d0e16049c18f82fd198a3ffc3068a34863f00bc20e8d21097e181c83c831f0df20f142084127805e107469081271ffe183451d4127963a049c1cc91d08efb1074690823522223a042b7818b04262a9a385c02f081615f4080877d0f060ebc78d83870e16084c7fd805a8f0731fc3068a7c8efb00bc20e8d21046a3a042b7818b22e11de689180868eef2c447ff8cdc8ee7084c2b74771997a13f465c44c1801200bc18084c08ed32bac7788c668ecf29c43a98c688ddf0c043774763a3063b6465746ef98861bbc623473189b61e6c6c084d08c7310f431c47118662389a381cc5705fe236a368cc4f05fe234a020c6d113b6010400486d1194e317a368c04100121b444ec87030e221c7624983b48e2300cc3bf470393b200cc1e6832113c913062608c648da300240208ca704c50f26017873084c71b4475f84e90f1e30fc63187bb22f21c7c75f866d0ba216e401783a106420f2413146d19d7e1744220870d0a3a1c0a1dac4330e0102861da8a708083002402090fd0142002462f80e318dd02860048041088243f4382851d0da101060048711008227640048fc11099010602080a100122764388c7110e3a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2406185c1022202dc0c584ab0b62010410cc02d0625044605b80c3016200242e080b70b62062c255801b006640fa05bc111001202dc05680cb212e07c60f68c3e83af03c4009411183ae002405b85bd0082114408880ca83af171c02041118056062c0588a6d0a9616b437d8ed50e9902de00d8c408103006c0588c6c8037020400d80b70a82006c05b8081016208cc088818b0b62442c1294111846629d46298eb105fa14aa05bcc47003602c404080b70012310c1d18a6d03e2062c177804106a246ac77c88cf005a07344a4835d1a8102de6238081003616f4536818b018602c40b7843d06b230f4625811105fa1bd407881a701f212141bc8c4480370204225804100da002405b81d703160864019801b063d086606580a92006448c2f641e7806637e42fd870318f5075e040844b01620f7c886411185fa233a05bc0410162112c040857f00da13a4536818b0df20e3c20586090b5a16e478f85930432057c76c81752072079c15b83cd0aa2075c05b85c504fa04422d5c7291c4215222bfd06507bf15441c382ed0db21b3a040c081089600241ef9169031629c42f6901d0b5a16ac2bf8d691a86417412d838d236a170e3868c668897112c2e1870b0dca1504020806d0012006c18f802d0066032c14b842112511c2e1ef844b00121c2a2e1c041052e006c38986e50316112c020806d063e00b449185ed01ee10e44ac86f512a50c7e0c58609071e083410785ad0b72192478f815f1db205d40f3822f03ae170c18f471380820a5c22586e500122534627818b016201040048a710b82183407b8eeb005631a411585db01951c2e0a180270c1a29c2377c02d12a11b96058844b001231840a180270e361b6621e8c7a8d9710841db46bb852e254232bc6cb1c42154204ec09d1fc118fe21080ca8c2b0e8435d45bd8162310a225c041001230fc14b8949005a4484334840687bf02c40048c60845b17e438141d185f62a220dbc3cd056902c61ef85bd03a206dc00480b1045a032c05680a9045a40fc576823308963ac2116c0331bf217ec38190a30956062418088da81630f7c2de81d1036e010403680090c2a032c05480b10a82006c30a84e92006211436c822c816318542748df90162150440d91191502418230ac0330aa20f341908df9070e181c18082ed0c2a0cc4365843314f21474109832511bd0f7e0db82fb00120f7c06580a90b7a0c0432b43df83a200241ef80331b9a17ce8da808687bf07442de86e505f617cc1ef45bd8c7e07440db80090dde16f48908033011d16f62de80ca8e070d446d545f38aa20e1c38682ed0be61b3a31fc6ef036e074438183a303a229b41808c47119e18fc71147038df240e400286070c2a311a37fd12104b11be601990388ddf0bec61e46eda06207da0e8c08100120c040e846e39dfe1742322ce690c891b8608f82331cc63bea31ac43d0c691b6621982b10a3a2bda2a0c5410621195e5748c4f11a2062411981750b6e15546a186ef10363e4432b41d194e2234c109824310720742350c02d125106de0db80410c3f00ec0a145db8762375a116c21307f60ffc0fb8d4f1a8608bc116901d02c6081c0c286d8836f002406581b70c3e002402085db00661b346fc8dcd1036320a2edcc3f14e2084c18088d30bb60c9230fc00905f6032c62780331086315a0dbc1b70012032c62f8033108631c22f9c43d0872331a0dbc1b70012032c2f986a1079a00cc1ef8df90642181c40d86150c3d0f7e01980051abe16e42e8830105f61bbc25b8f9107bd1a8600480cb0be600cc0048551000a0e1c303870d079a00cc8da865b9cb20c722f9c1b70012032c02080090bb6002404384330a3a1d9a2edc02b0aad171e14b89488aaf0a5c4a64313852e248a0e8c4330e3d06de0208009019602041e68033052e252417d8c3d0642216c03ac73b08823112020c0090082032c03a81b703a202a44ea8985133616c44ee41d1836e002402080cb00ea02a405681d113da263450289a3042642ec0ab41d1836e275417d831313ad06de0048041019601d40e88557015206dc01885c198c229c42d88aea836f010400480cb00ea07442ab80a9036d155e2ab8c3e83a3002402080cb00ea074405685c10062317a2e0c5bd015a0e3c2dc85bf20f231c22dfc0a9215507460048041019601d42e085bf00620bec0e88c4e8b7f002402080cb00ea16fc2e0c2fb0b8113f6014894c836f06dc1c785b90eee13f483c90ce8b7f002402081d10dc216fa2e0c0a9187a30fc57383a31be90a2e1a4828a80eb002403a8fb50a73021c23ac02702850c4e004804101962764189853908ea009c18887648a731c6c23ac4330a3a2792189c4e901620964158c315062635d2058c235071e1d3c2dc85d1041e3a0468f8d55030a021c158827f087a075c2e385da80eb170423a80090082032c05880750a7200c46fa83991cf631b427e8c708a733184538860d0b62009c3ab8aea80eb170465380090082032c23a85c1016201d46308c6515d613f401387568163002402080cb08ea17040e88539194e11d40048041019631a428e917918be0d5c2f98e7b016217341d787688a7312dc29c88011bea16e41cc8e7b0dd914e6350911118c907460e88ca70a71187e646849307fa320a29ccc690a3a10cc8bc825786ae187a0e8c3a10e6608d427485b90ba2) (ReplayFast.packedGroup 6 0x115e3a78e671d010df6255818302d6082c0ab431d83de021a058c16b1c6605b2006c003001a006c4de800305f6003400d80310f22125c05883fd01c62b3a058c01b016208cc40085b91752390c17e88c0803303c400c43138d3207be21e843f191d070e21f8c94801b07bc00683ab03bd003600689d50626003618e81ef137a000c0e1800d031612f42d78555203a3ffc4bf400d8006070c24883b5001a26944d5823505d2115a006c407000605bc1828233010e3bcc0fb802d001a084c056842b12210c760f78491076a1a620f7c00305f607bc18e89ef13f226fc21f818b080e16bc7b4431d862607be0f782fb06fa000c24a87c308d612f423b89c3087a0c7225ecf37080e10fc5154477831616bc2aa81611ffe1cda235ca21087e0c721bec35f08661a621afc4950e0107be17d8003060a0d640f78cb5080e155434c89f713de26fc6ae899c83df07bc1be830521da1a620f7c35f03de10fc5108a2d2056271222bc2ff10ed0df6119803102ee055c5d682151a36021a1afc9ab1352265c4d68235042a10fc0fb41ef846607ba1acc35f1b4d0c76001808702de0c140198359001906b60168031122d04160be818309e1000e00180b5035a000c17d831d06fa04144f7849702a227c41408183009a27ca082c1dd06fa115c0828281030601344f0410586fa115c21c8791143e269450e82370209115e24b815113bd0df624b8151024d0c760d6800305f6077418e89d5063a125c1fe8476863b125c18e83fd1f7e0df218ec49707fa049e1828126824708dc2774003860a000c02dc35f0f3d000e0d682fb0246275418e81dd13ce279402d80030ba6278c4cd82371bfe261220fc52709850df64f1869d13790c764f3843f04fa26f20f7c1f713c608544de410589aa263a02dcea901560eb41408105033203fc02d4123862606b417d812303ba07bc36388010c920a040c18c931cde32520f7c801063a07ba091c1ad05f6048c01880e31d5231e46408031082a157440085d106fa235c140809508ad0df64a8847108a6082c0ff8b4a863b12441ed84331da50c4e65a869883df20042e885ad0062021c21f8c9303de3e6c5d941ef842a085c53041ad938e07bc18e8031035a42041be843906250df6616843d06250c760f7831900620c4e24a83ab05a60f141c8837c85a70014303831d06620a7a0f7c1ef092e06b4169803101c6107a169c1ef0062001430383130e1a038c1694313835a07bc018880101c60c4a20fc15118050c4e2e884970f2205446178adf186208dc20f42d3985a38f419884c0835b06b405a89c7035a125c1698031010e10e41fe8b9a85a71a8c17d81ad0626125c1698031000a206c1fe8c0285a70b4c2348c3485a700c424b880108d2021c2e88663086630cc10a8d4b1c36384c7358273070e142c281874504563a543db82d2862700c45cc8c0118520c4c613870d01c63092189c031042a1a3c3c88adc835b271c189831907560c140d680ad05f2032c1a580311d460f445fd4313862602ac1d6812308d610fc5cf89d3180a00c417e85e5119a30e410a85b288d7048c18980ab075a101c2d78699139226ec17e85e510f21fbc4e7431388d612f418c831288d72b943638998862711ac1ed8237100207dc18989ba897b30ec36389d088d727243638c04889712f40a284a4883f37fc53443ef891a42f2088c11109c10f7e01983ee80230cec00843d986720bb20f9c43f0f89012e19c804a80f307cc03c401b82ba006a0a5c14b23c9079e05681e682470bec1bc81dd060a048c08280cb0066310c5d486b318f9048e6218c8103ba0c141ef80cb02460d2c3cf83d887bf02b40d683d993ba2ea45778c7f0d2a31f21bcc2fb17e10d6624a80ad09f10c7e11b8772863310fc21e8c368627084c4c142b787a211aa13ec69b130907be3638bfa83cf0f641784137888e3b4a082c3ad020a0a7a088c4e31c9e3a8207cc38f090d03a60d78464814710e42d54041803601040048ba48083006c52c804101d20bf405140b78152032a051c0a3003602dc07c8033219903e66fc86190bf6006c004870315a202a40658657108210e45f1870d17c103a605880a30a82010417e80b681a317dc695858701a102de00d8ba28163006c5d040418082006c52c40418082006c46040418082063c00d80090102028c05890cb019502c61e680330aa21f8c32b838f082a00141c383bd087a10e4324855d0c0e0bb41988017084e07bc18c40a380362e9a040c18f046604dc7214041803601047fa8ac900362eec21e86568083063c20f816f034e006c06180f1008209ac5de8bbb0dea03e42428379177101065db801b8162002400d8c610146006c0588041010202dc05681110d9a31ea05bc009016e032a067c3af1e3603a41c38ffa816f028c00d80b103cd028e00d80b7016201040408497019e00ec1f180ad18a629d469180a3022300b435d40cf8102125c00d80b701620024065803314ea084c32c8c5307ae348a040c01b0101028e2058587082a15dc74a83871cf60e64109874f01821b840568b0701462c7200dc0cf00361a42067c0b7008201b400480cf022209f431f411180360444519427d80660c7a00dc01b016e11d4306401b8222006c82f80b7003602c4004827d18be02ac2e0427d8222006c004827d0b7e032a13ec0b700661832088c0b70162)) (q (ReplayFast.packedGroup 6 0xc5d38003034e12745f7800305fa23540c4831d217629cc10980f71dd6406463a822b0bb62bb218ec4050649099610985b2834f000c5d3830501960c7400182fd00660c145f788d50dfa006c0c48c7307ce31dc11490fb000a102c1e8827b0cfa350c27b880d1aaa07fc28581a704ca31d218ec31d060a032c0018033098329cc25ec21307d912760018ba70006446c236436786ce4242236c69b14e501c61c68070883f084c73644198d36248a1f1cfa70cc901c610b80708273000c09c83b705f1017e02f8e670add0f1e1aa8638875b10f421c8cb28757174c84143938b220fa21c2c43f10150c760018ba685b3376c463429f80660c720eec3fb07fe353c6a181ff016b2e7c61587e71199000e00180ab075a127414f402380463c6426e400385f6000c1d58495016a41cc0ee802380460b642734377871e16b46f2432998d200b44ac42d3805a251215fd0d908150ade1f485911ad509e6604895a833f00b407141118a1a085c735400385f6000a025c3c718cd000e0018c47022204040258e2b05a6067a088c003001b311c0fa85731685000e0068451000503ee57a8aef158e0e14450400d81f604440fa8c8d15e62d3c632803304f2323c0f7800c84f3006c1be8bac822307d407d81110cb20afc15b8278857f1a3c55b42b78cb20afc6308c81169609ec15b42bf8cb208d40fb86c104a6082c0c1818b02d642cc065411181f6000c8e4801b057e044457b8c6906522ec2088c003239208d40888aeb15ea10f41c941118036000c8e4811118c22ea4194c43d0a01044600d800323920bf4088843d18ce106446942bf8006472417e870d236a0ca457b8b53057e31fa194c329156e2bac5618af08653006c0888c6116962ea4019837c822308d40fb82530416060c0c7816b118103ee001845102222fd40888ad50222000c5fc823701f62fdc1bb91c906522fb207dcbf9166603ec5f680330b0a137c13d8bf30e1a2fea1c9c4d514650b4e001843305a50dde20f8bfa865310f426a8a6285a719641ad85ee857f31a446f8033031e12aa07dc491000600f41ad83d5072603ec194427996a6325411984bc83cf2134065411185f60444623811115e604440ee81f518ca323463d8c8b03ce421c6e681ee83cf08dc27881f7030608541408bac82230bec088419f968630fc056842b0cba2522088c00308a204440ee81f50cb20afc065828103062d4c5a584f116a1044615f8497098204440cf83fd03ba46d40f38ac115722af451882d3157d067e15f81110982125c1fe91b503ce032c0cf828116ba2d7c0d0c1830099067e0ee80cb0502060c13c819f170e01345c6419f846e067c26a8b84833f01342788b8a822313040018dcd033e3a2c065803b015a0f8c74a8e4502220fd408d828303420dda15fc1f508da0afc347c65915d62b9c57b8af904f6149c1e881b088db07d415f849705f60ff40ee91b515ce2bbc5198af115ea0b4e10b837e857f0afc32c846d192a31a41e8803305a511b615f82fb0d4619643478c3f212e31346218c4907a213647518dd108d91a3e15f86a30cb208dc36083ff04f6350c6498dff14fd0afe15f8573987e425c42142bf85f6125c1fe81dd0d1e0afc2b9468fa36a08dc0fb80870066138233ad097010d196621e8d148c4b1a6c53b441f88762fc45fc841f17ed14d6226840686b300ac04341fd8a4e07f217fc4370a01000e0fa800281f3313407c8c4685e3110c5a642d985b214d20a8c0291265016e014894480071aec02d835900062baa02dc00300b631a40018c3f046e054417886a300060bfc67281c118d6302427080290add0bfe11b82fe82a305440018573816a31a2270ca71042e319a0a8c2f1092e1a3c0a891b5080e174c11b8e7503ee09cc10582f102da46d424b835900061c042708b4707c6114c0588d9b20e113760b585ff09ba0892271c029010d121e83f8a9685ff101c2e98c671bfe29c2178c1f50d7607d431281f505e2000c02d84871952016c00184e305fe0d6447c80e70d29138e00d805b000633dc670818b018a33ba243c2fb05e2000c1ac801b03ba121c57e8b110ae62c5a243c48709c6329466e902b19d9121e00d8ce3195640ac67a42f183ea18940fa82f10006016c63442f183ea0bc218fc1b308c90bc600182f1015a02ac065802f090e329454c831f1621121e17880ad019600bc0018bed0cb20e3c2434659892e032c01786751da50bc632c82fb0d8e000c1788c6b0876000c0ee8359080e174c61f8c671c522baa178c49707c60bc2363c0cb0d9e00bc00184e90d8d1b3e0018c6b092e032c01783fd0be51b1e68a80868d77000c4ec469583123bac54e4691871e16b42e890431f3503160e9843b01891a3e0018c3e8cb3000c63246498d362a6231fc43b13cd18960018ba48bcb1a6c51945c58d362a7a2e0d1b50b7f1a6c5384573846a15ca2dec21303fd15fe6a183fe8a071a6c82f44f9897e101a277c213005e09ec33f44e3847215ca270c4cf080d130e34d8a36890f121c63544c1888a125c76940518fda01440bf44bd84f60a1a23bc2531cce07da189c27b05a909e65278a4d009a2942006c27b04f1000e18283590626266c0018313001a12f44ea8477060a189225ec31313aa0c4c7df800d0a02000a23bcf6103590c4e1898699092e00341828151236911ae0b58da102d9) (ReplayFast.packedGroup 6 0x2048e48129020201b427485db087a296403882fb219a2ea410886f522da2ec43e88bae84232ea40788bab0b3a0dfc29184070b12084411585d304124424066839f0bb901c652c843d052e0bec5d4862717561bd48b68bb100e22eba313c627127d176e8e48ba487270e347f4438582220db2040c11101020db60018ba2810302045d0412981ee2f2a040cba701022ecc33d812901960e145d2412981322c9452c827b079e10ec1c98d6b127d0206088808105fa2e8a040c5db0cf602040948bb7177e1ab44df412981ee2ecc1e58128810318ec33d85db17420db40808bb314b223045ca866f005a24fc14b82fb219a02045d4466f803a03da31dc67b0bb60db431d866f176e2efc27389be8cdf03dc5d984e7137918ee5d0867b0bb60c141b680f714b22ecc1e58421158e051c016893f1dbe2ebc3378447212618ec5d8466f86920b222edc66f174a00fc0888ba304e2026449f89bd0bb62eaa33ec47b100519ee0888ba28cdf2e9430f8111174619b61ad8b388cb709ec2a59028885b10b40724643815614ba31cc0311bea3dac751460580521c6a11ec75f047a24c22facedd1bad17be1a880008bb710d427140018796000471087288bb30f2c36d45a786c23a9a1c8c0290721154e1e7827b0c8507f61d381fc8a8b0d5c698450f8732383a088c11117590ebe1d786de873b12547518f6b1a61044608883a917490e4604a8eef08390d9e016893e825334fc4de4111975a2e840948443067604447718b2505ea00f41e489bc86cb0cec1c88f1285eb0f540d4411194b204a42218111174e09545d89093175e46ec5d982ef071a2d0459290b91d4e0d2c767854506c20e6456382451bad09561d0833b073906e66b68387037104a65d58ba114b204a412a8613175d095619e8039086a085c250864104aa2e9c7918bb30a1a12a41c38d6c84ab3b7c18983c5176611147a9415b84f60d9a094cba1175629640948baf127e38245d58ba70b3a0e3c2a5802702b60b0c866415ba30a0442094c93f086a0b5410b84a104e615f46b2864102b62e9c6d98bb32166143459284a9015a0f841c382550251056e1c68edf206a03046ac83c5219a047c59290b90235053612283be82232e540888449029a059c2138364829b2ebc5d080091766296410b814d174e2d0459290b921e9053619d84431dc62c940ff85d10a961bc449f411197562e845ca8bad00120db45d98a5902b62ebc0a68ba702222c9485983cf0a1e184c49f411197422e545d6800906da044452c8bb31756056c5d7814d174e0bd45d88553137a15cc2c8c421158d15ce1198fcf074603422a9c48d06ae074c6d587310bea14946ec42f5846a0e842a98f4b137a19b433786670bf216242aa8e0105ea347c124834b039a19ec563414d80120e542488d6d127e158459290b3029a00ac1e2844d0bf639222b0c0ad07c215820adc50d042e12840fb8641046608d42548313158e2ec41c38f1b174d04460048bb314b204445d3815b09f624fc8bf8b2521660d9a0adc111174e29645d4800917662eac3e7815b07a6359432089bd18322ec41898baf091a14bc16190cd21660f3c89a81b886270e343e9411194b200245d9811108860cec2138ee3175e0c4c592411194b22ea40048bb317561f3c2ce86410bf204445d78491072a39246b683e10ae50446088850d042e13545d884a904660e1c78d8ac68aa70d5c0e985528ae724fc1ac8b24884f0cec71e439d85da0e1c70682f286cb2e9c5d58bb106ca1d521b6cbb308762eb21b3c3cf02990d96013800917662ec485c83cf064104a619c8ee2817f0d2c0874093860a021c01980cb005a009c0ee82fd073a109c1b2836714ea084c4a88aef068e04a407882ed00ce0e1c049836d017d0d9e0ee82fd073a109c1b28027005a064c2b9909106ce169c57989550abe0d1c09481d70126019a2b9c585068e0bb434e839714f510a601b83472185109e87982450e850e7640b87d9048a3edc7f8436585fa0c9634d889083bb0bec05a801b03ba10fc64a843f003608d419281891dd629fa192c01b05fa238212ec78107960e1c32d41dd83ba02d417e8087004e00cc016825d03120c945c3897708562aa439f9106864b0cd42f6823321b6050a12ec907031617b444e41dd816a08d417480b505fa235c6ed8890816b02d45fc80b5021a1a6c53e80b585f616442b9832501ee0bf412e821306ca0c64109830507b6101c0ee85ed03ee35a42d780cb032608ac11b80b5139a2b745da8eb886cb00c42d986b5185509762c88573064a0c6407b83db07a615946b4862d14d63ae41ce83a50d1a299c75c839907960be41a58429084e00041b2825c8b2315cc2ec859085bf08dc16f45d983de1a6a2c8c57303de15cc07b83051016032c043858514fe10ac1e5863b200515ce2c88573064a0bec8c385ed03262fc22c8ca630ae715cc10980f704963e9c219843d0cca1c14645838d1c260bec63d457385f615ca2c2c02d124515ce53a8325032615cc10a8fa70c9639ba2b9c325032629ec8b68a77009a29e2192c5850ae603dc10982fd11920c947d3838d0cca384c17d88d68b0b0bf444882130bda07dc0c1822b02fe23222b9c2fd1121142e21f88e089ef09ec30244e787961ada26ec2371d0512760198d5e880b00b44364325887e176446e916d11c10c76162817c81ef))) (q (q (ReplayFast.packedGroup 6 0x2cf463788371dca12e202cc1b100ce016461e807b2376142462586ff187d01ee6238c3d1ff201ec61f80d1212e06da068cc3d1ff2311c03d8c3f0c6e40e203dc44522f6096462540598cf606c402c807b18ae0f74627407b80ce034403d91bb058e0c848858a708643019c068807b2376084c244843d00660f341904489889213a463483a1091238b430785771a9e18ac3434489888213a40f642c787d20f6c3008d6907ea31a45388f450b8501ee8dd80cb00f602a4875854118d21b1c53841eda1ba3b4a0e5c58514e103468da83e907b618046b4807b07ea16fa03dc3c30d36400a02cc67b0362019c222805918ae14fc59e8c55058e12e46a7917302c501660d88067088a45ec33d853f03da3cb42228b3d01a2084c2448435191a255403d83a10056058c2d6856d1ad2072c02c4489888a2cf4643895308c70e848d041ed888a45ec00383db0bf21a6c0f68a7c81a311140038463028e3034796834b042611b41d18fd71ffa03442d7823702c6321c0d9895888db418421a90c888c7111400383db0bb617e40f6911887eb3e841e68710878741141ed41ed8c2a3a341e2834b21a506c60d88c4103621aec8af8c7118be10f423641b183620f0c14b81ed07cf00b44a443c38362457c61f41b18786457c62781b118ae0f7621e84888787457c03383c307ba187c37a80cb00660f3415a8321864232321eec3c300ce1bd41e1811122be31a41ee806681433b4c05090dc87bb11042748a7104263b4c86e90471e890f0e088915f0b8246d434d83db052e161422740118022470c8d842b99fbe31c214ecc7114e63f7c34d41fb8eb2254a0e5c37306620f1478e41b182522f1a0d3c8d9086a236a0a3cb4f086a2d32040d0ff010d01c66388c7714e62d2463786d10b79019e038806708c501c65d38067834e051c033866d051201c404083cb05f6024c17e8c47108e1be453688cf1886064c79985651e3d020603881a7028e019c336808121e602bc080866d05120bec17e81b1039623946508a8303263ccc2ae85b4839719b40e2c2890b7d06c65ac869b1491020614482fd0a6202041f380cb045230fc63283cf04f620bc2938c68810302040d88649194906c65388c6911a60b7c61f4081815204042618b5880e3051c03382fd010243cc03880ae8103069c0a380670cda0bf404083cb00e2032c5d08bb109ee2eb2038c071175902060408bd0834f051c033866d05120bec04281a7012631320d3c2890b8902160948be480cf19ec03382890d1e19ec033849d010a019c144867b028e1a8c83182890bde4322042cc5d00ce0a240a38c8f078631ac06580a915f20e8c161808f1c223224016834912b5019e0d3867b028e14fc59e8d6d00ce10cc1c383750d1a02144108b44810b10cc042882116850216219808510422d3a042c2c30e521a6c1e7900280cf35b419e853f000e0fd4034806707ba07ec15c81c5010a0a720d3c67b034e12ac29f86d9036231145a1894903660f3c01583e90e5229b42b586b68363051c33d81a70a7e1b6425581cb126625544a589530aa625642d181b0839719ec0d3853f038e12ac11481cb168a0b1c13383cf0db5072e33d8147034e14fc36c81c7095608a436781cb169e1d241e7827b0db7182c40f41cb828e19ec0d3853f0db212ac34e81b1169a025c1ba8c85079e123485883fe83630b0c251869b1aca400c53d81cb079e12341cc81b08db310ec2c846cf8d9e2d3c2c78c8c8d9f1b3c5a68553190d1b3e0d982c3080e16bc0b182132006154c53e41a7991e256c626853f1a72322453f81b3034d12ae33d814701521b3c29f84ab0c4b30f46238c4505862b9a255c4ab14de44a434d44ab895610ec31282c30bc91b3e62e8c8f15f214fc1618c888d8f084c11b91d31a3903de62080f718bd1aee0888bc28d7332d461f45c78dde3182144c1ef1a2908668a386b905121dec17141a784260f020a3c14714e61aec0a3861f18e204a45a48c771882069c2de8c5f1a861e5c2518c6e828f171c35d852f14e229fc0f783cb0432051a2e3c6bb0a5e1b1c61f8c4d196a0f2c0a3802d0b8d1b1e35d852f0d821b1c0f782fb01251b1e68a869a8d8304a45d646bb8d76314435d8c5d22be313c1e58a6f174630f430f80cb04ce16f42e885951ad60a5c4a546bba2be187c06586bb174e317c5398c77188200cc37185bc8d77187c8af80cb022212761e183cf0d4600cc24e82b514f1127624e85d10b7a3c7c62343c398d60f0c64745c58b8a32aa35bc3871cb20162356ca711dd630fa351cd1514e21a6c61f469587462482347ca6f0d3630f20d8c3ff1a8609ec1048f7b03611a3653f869b189919be002863b8056256a313c83718dd118e87f84628bb70e8c1ff85791aca38722c5c58b221116468638c828957320c863869b14f1122634d8a6e88c729cc34d8c40875f10ec5aa439f843e12ca1bfc19508c509ae0c7826a847308e4741423d86b60bf404c876e842302ac1d7412982220db409482fd0cf504a6094808108d226f2100c77504021222040c1290cf602041bf8211174a37ec04c8149047a021c21a838f17562ebc5d484230dea2ec21bfc2fb0cf508465d28009172904a65d080810cf6472410880cb025221545d242119742230433d8081239201c45d28b9505f62ea4020818f085624fc01684ab0b2101c65d088c10cf6) (ReplayFast.packedGroup 6 0x27743a8822c816b0bf443d409380520412028c2fb00a20bf4039816f020604c405a803101261acc2199093009504c60c88c6318c207ac4a6834905da1a441c38193004e00bc0a1905d14e203c409841eb80521a420c8c8d311c2057e21f809282070144039844919ca0dea028c2fb00e60144081414b836e021a081c201082602644a981b709c5014603982fd00a2026420c8053886e25ea028c0290366014425e8377012a113c20684cd15c216b42e886510ad617a4106820f02be36240298183032205fc0be822b039a082403e82b30206052a028c1b300a208ac3418890838b110417d833b238a471a032c037069201941454105812a055203ac33b20410146028818080e701cc61e807500e60bec09982fd174227546218c3f119e064c018841d0abe041479e9038820b00c40028607000631048cc8c4680eb01cc61e807300ea30fc00189d51882311c37580cb08560bec4a49121188e00c417e88cf1742310c1008193052a31148b684410dea31246258105078e0cc40f5407593aa000c620809905f637ec62389491886312401481c509be01d20e2cd5f0846021a039c29f00e604cc4de8ba508d22eb2039c29f058e275c1a089d7000e09c462a8305038a316c7ec84f900e64532163c00302de0bec09980f706aa0b1c219837b812616fa163c4e922f63b4c0ee90dd18c231a435984c5005e4172099c0070265048e1d28122853f1b04163829f13ae0d065378867189d0a7e1a0898514e200c435982fb053d0d564ec80b501261bd47e0434188ea12f2163c2c713ae04ac4a5802922c21acc62c43218052253a163c09902920c844d882c713090c860a48099088a1c14190882d0d6629ea190c133004e12f2099c445067204ca163c70f09790a7e0b780b501261bd421984392126321212fc355072107162888c4e8217016408581c51b66311c10dc3a9187d071602c810b038a1bc44a441c580b2097c056810b04360c140e280ca84370a7c0338059092a097c8ec80ad0216016461f914b14da2d0c0d9802b04361034624856b0eb638f212fc05900ce042c14b82c7129200b465a825f188d0bd601e8c3e858f042c2978c3e853f042c5d0425f86a20e72085c059021636cc088825f015a032c14f80331dfe0ea42d685d1058d0a7e02c8067021636cc12f8a81236a16fc088425f80b2042c0888db304be032c14f803300b23bfc2d685d10d9a0b1e2cb8a78853f019c02c810b1b66044412f80cb092a29c4109829707fa04944a6862118c5097e033810b0222016424a83fd00b236cc8da8e95072a0dea0f3c2130b49042e0338059092a042c8ec843302221bc40f3869b06b2248a0f3c0ad0d4d042e29782890a7101ce8b986c280cf01640338dcd00e6042c02c8305236a02b40f3422d8c463792085c05900ce125c03983050c3e032c1da884c80cf01640338003187a01cc1828059021602b40658067038b00cc18286b9011d019e0338073060a0164001836b021602b405580cb038a44ac62d8a6f04be2ba20e2c033053e07142e8822d0b7a29f214fcc8f192a1a4c57c41c580663bfa085c073060a187c14f80ca80e701640398dcd00e6042c61f8059000601cc08581c507b906c68778af28217016401e82f480e7016400181b1021601cc05680cb07ba0b1c65184ab19490b1e02c80ab0912318a039c0590362042c00183dd00e616bc6318a711ae2155a085c059000600f408583411e4602ac374410b80b206dc29782c7188a000c1f4861d07b602b46268c3d1896311c5a1850d0a4e3bfc3e4810b09e90b1e001867b015a08540db84070ba61a6c53f81ff148506c60d88c6700b2000c01e849d01560b1c3748f22858f016400182c70642312224ec05900060b1c624805906820c860db869b14f50b1e0888bc8836306c41638321093a30fa255c4350ce9127602c800303620b1c1ee80ab093a33a454b8b0f042646d4361449d80b2000c1ee848998d24154538825f15d50f760888bc086430c841ee81b1058e30fa1eec1b1058e46d420385af18c629c414b82131a5a2532190c1b1174a0b1e6d98058845b16f413d8e7520bd06de69c8590836306c402c84910d0906c6704805880cf0e1402cc1b100ce034437a81b70d82019c02c91c901a245b40ee91211896312440580cb14da0e347b3842115cd06de03380d10dea1b040338059239203448b68c69187e319c10a8fa70cca29c41c68e1305f63182068c0d10363016403391c901ed034602c8067239246d436080d105f60bf40d890f3036e024c6218c47188a233c5738193052a25246fb839714da3f8c62441b780ce016436082fb23920bf463088d318c631940c9852304561ab20d8c05901a20bec17e80670d8247248da81b103ba310c6238c4b188a233c1ed880b0a46162481c8a6d04560e9488441b18b8230fa068c06700b21b048e4829701a20bf40d88c3f1886311c4a48c450da6233a068c06700b21b048e491b50362024c06841b185f60162068c06700b247242e0407b879a028a02cc059188201640d886bb18a2019c03d91bb0a2231c46378c5f045a1eea03dc06718e231d403d8c5f223603440db8c73042a1b0c28141b798de444c03340d198be0d443dd84b907d217e469e8d4f0caa2cfc576905f0152084c80e80cb03ee058c0c180330456456c72b407b888a166463982150a12)) (q (ReplayFast.packedGroup 6 0x14401a8d73188d00d6021803500ca12441da827c80cb01440398043029a3ecc04389db035a1504032414d806a053403980430ac227620a6c043130a00d4021805102a6278434d8433212605320a9c035008645844ec414d887628945078a1904aa28ba06cc3530c71010e01a804300e6027e05691ca808f00fc36e404380a2329c02880730086011c62f8c651a2a027c27e8086808f00d4039804700a101be19b8c74808f011c06c806f04ae31c2037c029008e0c940a98167029a01ba0d4c3971bed05361ed85f9029a064e6d5834b04dd05364aa83570af20534494406f87b617e42b2806f18f635cc63c415387b617e412c8c8d06ae36aa06cc087008f00fc023802901b220cc27d894e81b300a421983371eea0362082cc95086e321a06cc95b12b210dc12a89528143256c21d8954808f130420e8d2b000a10cc1568337192a10dc36e8c868087014401a80730086011c62f808700522534632809f82020d5c2bc905d085501be0c9801700de36aa023d1610069010e021843309d2126c0f64043981a0bbc1b04035808e010c01a89e313b21a7421f89e71b9a3f02023c051008e01cc021809f042a00c408082ef0a42200426686090ade10fc2e8878b03d209446fa8d4b07320a441578e7b02a5027e028804700e6010c01a8031015a027c400804b08b9027e3668c8a808f010c01a8051008e0284014894d08a601ca023c03518cd010e02189db00e6010c01a89e313b2011c359802d122e0196175899a808f010c02880350a822762021c09f0086011c10a8073020201940188801099a18242b786990ba207a421f84391a960abc0da406580e6027c175803500a2317c57583a300ca318c06c8c64813f011c028803500e6027c10a810105de04140188801099a18242b785d103d209446a582af05221e2c34c843f02a721ac3964105929a00a4050ceff2065027e274821502020bbc082809f23761104274894d18be31a401480a0813f13a410a810105de027c082c03110021334304856f0ba2198c0f482511a960a44157878b04fe175c82985e2813f08544a6809b18c5011e0238051006a027c633803106a631cc649804b1bd9027e04f8349237631cc7a78c90813f319c64288010f76322a023c051006a011c6398c671926255c02583530bb1011e46e8047237631cc63386bf1921011e642895702a60ccc633403580e600fc02882ef008e052437885a7044e071c04f89950ea200d440c89e313be14344f3409f80e6011c02882ef007e169c04f86f1020a254c01486b2820b085437881490136256c21b869c813f1bc4818895701363212023c10500a20bbc039803f0b4e277c028807305de00fc0a485a7020a278c10a8f7713ce143421481c7122e1d44266803508b620640238223013e1fc2082c05105de01cc01f85a7020a31bc028807303520524177803f0b4e04146398215106a10a40e3894f106e025401a87f11032088c04f410580a20bbc039803f0b4e06cc10a8105045a10a44a9422d80520fb2082c1b300e610a410a809b0292256c0828922836701441778073007e169c64281b30852255a0d9c029036640c426641a990f606a446a803f045a13ec44888dd11b20414470422d845a09146b38086848b238421b8245000a00a443942458bf61b7446c422d845a440c04383db005217e436e8870845b1eec6b38efe835300fc1f2902103520cf446e887b11b221b410a809b80521882039c07301362d0a104c0291269026e03989d500e6026a0afc387238d026e02883c9188d01ce03989b100e6014404d812113b1026e04d8e09013601cc02889db018f031c4f3815f13be110c12a909313c9057e1e7827b086e163c4f2848d13c2141c25140c7818e184c4f089df0e1e137a04dc05100e6057c4f182150136279c13d854d0de21c3a04dc44506ca026a0afc9db13c608540af89e704f635842a683871ada1c3a0afc215088a031c04dc09b13bd031e12a91bb13c9026e2e78f75122d01ce02880730196082404d84bf0c0e00bc06384bf0c0e00bc13183530e1a1b2418d409b80a201cc06584bf0c0e00bc04d80c7818e057c25e8a7e818f31ac2778a708137031c25f809a818f031c632420980a201cc10480ca841b0a2404341eb9d7e402a063c4e9005e021c219843d18be45ec0508c6880e7031c03981eb01ee109c521815116520e2a0f5c0c700a22d445a78357042a3b247ce40c780e60144104802f01ee109c1e48a7912aa084c3a484cc80e701440f580c700e601445218213169e08343098150841b0bbc2d9856f0a8a2d2c115873922c20efc5a94073818e2d240638b4f06ae0bbc5218b51071a16a47678ab70e722d4c12286a700e614240a340c784120f240638ebf0ba207fc8b08c8e84133afc2e885ad20623e6a0f5c8ad005e12f444841e7870e079a0c8c3a301b1057e1a98f2080e7060417387d901fd01463608051187a014403989d6816b472c62c407380e6014405a912b0d32313a098c7070fcd041610983e3062503de1ca8d6c816b02d4028807314de13ec62e82132262092a05ac05100e6252c89484e280a301444ea82fb00a2000c08280f700e6014405a81050d72139c61f41058132080420989490052040e62384df188902d6028807318990146039805105f602d44f3815f13b102d64f080b505f602641008413144a) (ReplayFast.packedGroup 6 0x10c672837d000a0e3c13085fb0c32181c2e880730386256c4a7825d1299070e672816f03860a2c0fc8421052239344ed876b13cd07e667281f918d60a5463b41f986c607fc105816d02d607e453e815b18e90d8e1b18b4885172be4575876b15d9070e62e8c510ed6313a039cce5051631bc6318af10842195c5a640438e1a010c4a4804300e6109c623821b187901ce0218c4d187a310403781911896311c201807280df009c0168271187d010e3868043129601bc013827104fe06b4210892904aa17e47e78451129d01be0508086808f10cc19b81c28087010c352842702860a2405683908087010c013802d077d010e24d8005010e09842fd843300de010c19b8c5b192a070c0ad804706f50efe13883b598be06b413f8c4f14e2108457583af84660e8c3558254875b108452143ab846610ba1ceca7f087e29c21c8c27f010d0dee1bd8b508717253c63b8c410cb62d221bdc33716a5025e04b8b4d12a61b5c644435392520ecc57542ad93b6275415689e4804b05a42ff8dd30049055e01683b302ae0d4c23c43778136021a1b1c76b168d0d561a58012862f140449441f983f207248b582dd062e06aa1a9c5b91e090d3e61f850115d50d06887899a866731fc46f89e50ffe3232192c23506490ab61d582ac864b00a402f43218a020c6a18fcc550872313a18dcc51189e195c173cb4508422ba2169c37d15ed0b1e1d48af2858709f462042b5851a2d22159d11b087a0a3464642918522317a158c2b9038e0a347fc42af8a022ba214fc03317490a76015877e8533319476089d8852b195c5aa4293987e195c5a14291929a18144ec428b98aa32246378c630c2e277a13fc12507be2d1a0d6c1ad09fa276213ecae7078630f208dc16b0162045408d426f8a02266a131cc9518ba0a3463b425b889206da12bc16f230620a212ac5b90ba2454a062c4a1018a19040c1816b02d2082c0d7829884a31404576424b805a3522122c2930bbd026e085809a845b363c24341dd85a62fb20a8c15d03b9042e017815081df01645cb40d1821600d2033c0670069033e068803480b3016401a407d8156033a00bc6690c3241aa008d1c705f60fcc0084015873208ac20a855d081a17a404a8017002a05c407786bd00f9004e1158029082a157404a839100fe05c409691590025088e056824e842b000c4eb420986220ac48d4830f235507b60e1808683d70ebc5a741c3838631a20f4caf9086e2bc20eac54518c9071e64384351919044628588d280a30e9c8808e74806b014401a8110836b253421e895480a7014c4a941b38c7e2782095c3a307422c52021ca7d066e29ea01ac03500862752093c02f041100d60218035024e45fc0954191800a1c62095c72303e1049e021857b008600d408080510256049c2a14167810e00a44a44127988e310462282c3207101c61d68c3e806b00d4065804300a202fc6b14035808600d41808051009e01c2063c005021e186439340bfa24230fa038cff907b63afc06340438086014405f8120808702fc021807102562762038c0bf006a0c04038804f13b101c601a8043017e014418081271c7a0cc44ec814d07b603dc038870f1dfd049e05f8127029b45944f0412b815a150a05fc0431afe02fa027c33b009d02fe0288043017e02b42a19185004e17ca05fc0bf07b6101c25f80c7a03e3b2205fc14703d63cb2021c0bf13b6014401a8043017e0c04063812b1f660f4c69589e106a200044f391bb1d1a2792095c5410256009c3b2412b9f5e3efc1f4860106360cc417683971f7e049e34e89e2818f0c1406580c7060a032c1e68033056a16ac41f8a1b087e3e048dd8a2907420dcc3088d2b0cce3a341a7834d024e1c345134127842a13641b183891c31031e0198fbf010d02fe0288043017e446c29040bf824e00c400283530bf63a340188843010e07bc8dd8c8c8087010c4ed80bf008601444ec874122fe277c4f082c3133502fe02180bf13b204ac59e843304f902fe02189db008627644d8870f00a23bfc06385ad0ba23e8c4f1409b8e1e26c2038c9b5122626e418f89b68087014402180710136317c01b82710539026e2158101013602fc1a482ed070e31942d4905c817f319482e82c318c5026e21582eb167a35b4219838703aa1792038c04300a201c427d80cb0792334c0a684150aee001430c8eff0ba20d24176838709f6032c1e4825b153101c60288043013601c40658cd119a643f426f407182562cf422280708137026c065802f0be5026e19e82ed070e026c0178b4d1ae62d3a04dc0050c320dc41e280bf0f61010e02880350086026c8bf8c5f22fe13f40b3409b8322026c0c883210322010c2a1805102023bfc00285ad0bf6189c0b18dab04260d5c8714191808601440c885f3004e00a43ab896512560b0c4b3419180a206cc014874112a624a40c889548367150c002803f0202021c2198ffd074611b2040c0050c3217ec221833b05da0e1c1b883c51e120c9a021c051006a010c0a6830102ce317c0a9808082cf001430c80870e3210cc0b3872b1a29059e219830122f631a40a9c51b00210536013802f04e2032a021c0430e1e054204dccd112c22a4c109809a8087021c25e8f2c806b00d402189d480e7059c61f4065989a10dc6224043806a104401a807300a20bbc0218c3f007e169a021c035188a)))) (q (q (q (ReplayFast.packedGroup 6 0x279463a8c6912b229f457b8c9100be005c7168399010e0c3c00940c5816206b41c785b908ae0df40f681ad071e17440438279073a43b40258fc31e2a0ec41aa8dfe8163000c17d80b1000a0e3c1be820d0c3216e422b825d18ea31a453e8af71922210413540b184fe072c210825f046605040c785c6802b02c400a80c5023636cc4a48c41020600a401589d516861084312411b8a7e055a062c015187e252461e802d03c6311a00ac0430162031408d8db3088a14440928167002a009c0148262802b059c002838f0c3216e42e8845714fa0b4c63a89e51bfe005471641578676182c1b086468237010c05880c51b66111408d851d02ce00ac0ab8a7314de0a3453e41679296253c146895882af36cc092853f02ae059c606842105620d2c0ba86a904a105d6576875d15ed059e15a8b5282af085c1738c510466203a092cc5919220a34639411b9b660df420a838f0aee16e422b8511192229f457b895918ea085c210838d1ab22d4a062c11b035a0df41c785b90ba203148a8856e818b06b40628c4f129a2bac4ec801503a903164218af313c2315c06289548237010c058812504fe072c12484211d2a055c08d825e824b00142fd8125026a059c5378a710e0629e20b3c38f0b72115c2e884150aee0df410b8dff0456059c5a3894d15d631a46ac807d071a317a0b3c38f0ba237fc11582170b72115c20a8577000a18641be81751086059a0bacaf716a625644208d5918ea0e1c24b80ab049d059e5798b4f108201f46384135800a17ec62c8c670e06322a092c37d08421de4575411b842e08cc1c38532818b00546fa40b1808602c46268a6d129203140928065188a153c04381670aca152c01389d516861084573827d0a26310415083e1015a046a092c305187a09c417a803f188e27541e48b42818b1ae414540b1808605dc013812504e2011404b8341016204d40629174826b256c01489e6818b026c0138271026a00a44a980c512a904d64ef8f77028a13544ed823507c208444f240b1a2ee255a022c04302de030c1198205054205ac05881830d6239dc0ba82d705ba16e42db82470aca350c0228dff14fe0bfc53b404594f6255c07881d7008a1fd204bc135012e248c01580be812f085c04b8715156e07a457c8af109aa0fec2868145046a18ac5768af709520f8405684951ca5025e10b864308420e2c1c68097028a256c0158b54828b10dc0a28312826b324c53d824d12ad04960bb8043035a049413f806d0842055c12f8233039637fc09a85d30cb2101a09ac2331bfe03c42e68da31a4244240668d1f02ea102415e818d0b9204d212fc6a115d5055e57a8c5912ae055c63341778086001420a838f0bf615dc2e8820d06fa05dc6498c5d15f229fc4ad8c8f1bfe085c137825f13cd09be321842118ee40bc5aa417786fa0e3c2e880050bf609bc2a78293052a248c5378a3314f205dc4c24295871e17446ff82170cfe07fc14a917f1362099c5a783571e810a5600285fb1906277c4a98c5504be2bc2149c03d04e229dc10b852f03fe4182137c0050bf62bd46458c5914f6255c12689e302ef05dc12fc0151b85093657a852f0842416c0ad8b50847310845a98b4700fa2d240e1c3cb20d502fe1d68a328087010c0e1824d129202fc0168029187e47244ea40bf838637ec02181c3049a311c0018c41129230fc05f829301c627548c1825e81c7000c6208a6d08422b9c0718239188a4204625424d8086070c1378dfb000611d413f82fb0152093419486f5236a0c5c016834e84df37ec1c785b9000a181c30c826106fa000c12e8c75191a2bdc63482fb087a0ccc1fa826b88422d4a12ec6f50be5070e02181c3129203e40168029187e0a444ea41c3838609740138271036e09bc148809b0e820d04119832b04d509be0e1825d004e09c40db80290522026c3a0826e85230d6c59c852e84bb09840cf825c84d70bec4a841c38006070c0d6827f05f61084126832922de067c223424d849a1614016894f125209ac4a8424d98be29c4575826b18c1070e1308047010d067e1a282c88087010c0e1824d1bf62524622819f187d09360e1804300ca2524148824d005200ac4ea8b430ac21084161429192920194145c65d187d093603280868387010c0e18dfb0499098e15689d6849b07e42f98249835a09fc1da84210b0a00b44a5894f075e24a20fcc48f072a472c71e80ab07d6145c22c84ad0772136c18141c383863824021829103f209244a5894f051a25642468955049a254426d83631c220e64839424983f2098c0db824884c700ac5a28b49051a0a2c2468b4f049a0dec5a54249805600a40fc8249052a12dc146826314de0cdc16f8c56852b05bc1c882330656081414a904504a90a5662d829518a50e46014839113ca12344f0824d06f627721c8c42115ee1234579824d15de0dee26d82c906c70fdc6e3433785ce275a124c16f14e631444ed842115da08cc12a80f1065608142c4824918da31d414ac3ef0c6619120fccc6f18aa29dc1d781f88523010c130825d84ba021a145cc9514fa056c5a9425d88660cdc08241f992a631bc6448a7715e2056c5a681b7084218144ef41c3838612441ca91cb1c7a02b405583f704fe12cc1be838f04162be455b85d103fd070e0e181ad04fe0ed42108585005a256c4a5894f12520f2c11986948387) (ReplayFast.packedGroup 6 0x21440f2822b046a0e6426b91a318d100c605f81c1236a011c03880bf0a02101c01886611f961132018c047133600c4226404780e202fc02981c10006025c1168a730a02011a04bc0bf038246d405f805305fa070417d829700e2000c280840707f618a404b8421013611345b98033169e443423d882a812f02fc02982fd038201c428082fb018e2bbc578818f009a2bca038c0bf00a60bf40e0800314da31247fc8c41119e311432b8edf080e2d0c043856705d60c3457382fb0a26310c0748c4680a7014c05f81c100e20c7c4eb80310a6901c605f81c1236a014c290812080a702fc0e080531b1e29b45378501012e28cc36a8a7280a701c406a8053017e07048da832080a702fc0e0807101aa46d402980dd0842101c1ed85f9089a00cc3818b4e81bb0944146850108ee0ffc57a8af70456190410b838d10a2129c1cc84d72345026e04d88d481ab01c402980bf03821b5406a831f055d03568da850115e6021c31a8033073239ec55b40c78bc214044504071817e07040628c4100e209f432b84211685031637880be80a7031405f81c119ca014c280831b08ee08ac1ff8d43080e15547328d650afa1dfc0398033018e2d442108af4818f02fc0e08ce5018e21440a2839916aa375c57c40c7842e02fc0e08ce518ee08e41284053817e1b5405f81c119ca0ffc20385011a86155457a8af915e2399410b8af700a607fc24a838704462ada062c0bf038231246228c4d02b235940e186f1188103061708e7908d502fe0218c3f129200b40f840b5834205aa04dc3db1ad2237442088ac811704f404540978a42195c1e18091817e2612041c16d022a05aa03ecc6718d6014c631405f832a119a02acc5d18aa014e28684371eaa0fea025c3571521010e00982fd0085011e32b80be8087004c02180470602012c21980551b66013c807805300560d7c130810480ab010c023804b0026017c02a801d0a220ac202ac433036e09c419d802705da01541c380c71691017e02580130602011c021894b00be36cc02780dc80bf29bc628805f02a63f6a02fcb4504ce317436b815f2261012e02380430096017c3bf809b0c860c5c0158501156d017e023804b1b66010c4a58b4504ce00ac23c8ae90c8613aa025c0470086012c222805f004e0ce479a405f8efe252c1ac8b448097011c02180130096017c013809b04e2050c05780c3012e01f4015894f02ce1fac4ad87cf091a0f3c283407d84e20c040a18b4b169a2d3c1e984770ca601340c1817102d217fc012908902320354048405f80861dfc02540558816164c6fc861906760bb41c38f4106960c9c1e2837114e6253c8978c76809729bc4a58b4518a2099c62e83cf056d01260f5802b0141011e02180550092011c6bf91b4808f46d413f840b0afa37e4332861904c21124023804b14e225345a38c5f0e1a04d4270902e809737e430c81e3169e446c75b870d026a0e3453c4047881615f41c785d121f6011c1ce82790096085c1c6906b095237fc33f8d59045e091202ac04304fe0df43bf8a6f1296313c5748055015602d46bf8c55049613541e282350422316a02acb45189e195c6284045821a31a2021c043008a07d401f82711fb6015412a85f91f9e0ae202ac03f04e21d047ea4045808646d40218d7f0202012402281ad04c20df402f8aeb00aa2bda02fc101009201140d682610152017c1598c6880bf01240d6840d0bd20e3c2dc8055129a276402f822b053231940b8854506ae03b40414055809206b46fc86650c3211240f181b505123ed488d8a79029e017c645821720d60e34254822f048a19fa022c10108a2187c210804506fa43aa024cc4f087a315a021c0550e820124021877f0a020d02021c94b13ae2ba40148042809301540fa80130e8201f4080852f06020c5c203850107d2160405f8ae915e22bb4886863d0efe031404b8af52042085c1c6833115e6030402486f2818b2bc4579804d030605a42ff821d0163374c7f0407da2fe01562038055035a001202ac501080e114418d84211bf2011612f82550bf23f3c4a7802d18bd010e119805e803b0c040a9401584fe11440d640138026233c009801d002a000c4688db311a610140f188da802b21b400a804311a614448e488df064a21ea021c86d002a2354202837d1142236c21e804311be08d402f887b0842202c45640438dea3c5430d88d8802b2354468828d11be124c46d80150e42234a00ec013003a010c20281f511a5010e448837d082a0e3c45085770b72174405584572396237c46e82171bfe08ac03e401d802621b4021801d080a00a4469829110f50076009886d0086235444888e106fa22840ad88ad0e82044400e88d28087235444888e111a2056c4568043005221ec21085731141010e46a88d111c20df4450842110f6185c469808111b2096c38d40178a5e08f4070915c802b00b40f14013802a005c0098949052227542a385b905f6095a00bc013002a000c0218c3f14da25246248c41071a00b42a880f9000a105400b8b430ad20f1407189d5012a101c187830b00fe015c02a812d035e047c1b481168027004c00a804301620314013809b04e21d041a08149008903161c785b908ae031428882fb06650316008814a816347243cb81b70a02025c0434013802a010c00180b1035a00141c7837d0c3216e422b80c504ba)) (q (ReplayFast.packedGroup 6 0x42046344051851213a404081011eca17dc3358587074e01e40058c3f0b4208dc028820b01a6131c1478471081e06b403685dc818f0044575407980f20302040c0810016031c6e68288818f020400880c7225643ec20e8d2b1f9e2baa063c08118be030400591bb010200da060c0c1018e0384062801115aa2fac20e8d2b01ba0352070c00b01c20314882908100062fbc008801d17d22b545fc84dd14c503860628011001600745f48ad5172a471c0f38a6281bb031400583651f9e2fba060c0c517da002c27d80d5018a030206ac0c5220903064a2802b01822cca063c0c517d9013e0278bea806f0374022401180160d1417680110512031c0628011006e035402c8bec81ab004406a8bec81bb064462740d59cbe004400581c1036a007421982810402060c0cc809306fe172c4ec4037818e03141c38011006e002c06e81c102e6446c13f80d481bb10f4008803700b2032c2a88c1e81ab0f3431840c79b9a002a062c08500df0a24008c00b0866026401e833b05da00441b0806e8023004400540c180ea002a01bc081006e10cc060808500ae45ec03340c1851202068bf800a80bb01645f44057a30e2fb201bc0370ead00fe23580c1044a06ac2ff403780ae00dc00e800f00ba0bec235820b002600fc02b8be9003a009c33f82730ade08ac0408037001602a400780ff01ca044c09d8515032a03040d5816880bb004c01f80570102009c0058c07018a01140c8805c818b004c01f8057010202fe840800a80af002c2198e5f0502065c02b8241017e031202bc281032e397c01b800b015210cc02b80e502760654062c5e702da0a942fe4057806e007400780fe806f00dc0cc8e34806f1d5c0548037037617540d7803b007e009c0098057138d026e134826d02d5015e5f68945003a025420e80570abe0c1c03f812d08590266138800a81030c645f6405d9d7a2fba005c00b236a06dc02e8db30053397c02c400b80163f6c02e81b7236a4724014405da36a06dc004907717e500a60a68003236a0074219805905023dd40c1809303f5002e0db90070052002c02e91b50e820ae421991b522f61c5c0a381c708c607ea005c05d236a0024274800b08662fcc5f784350e0a2fdc2888be917f20e8473084d90be217dc3148d650cd611f41b783731bce3b341c48231080219c202ec029077646d2014c0291b6646d2014c029236a017457683a10a222bda02ed1b507460e9c2888c7480530bcc2fb866b0b0e13a48da84331faa0ae47fc8fef078a34bc01390d3065a0d2c19e81fb0e021444014802b038e08dc2f584c70b42014443290df0a52166a023ce030d020172017c02f230100260098008803b00740428289036e011c20d401d803a020401a80991d52069a030c0611fc1020604c8081003a069c2198f7901223f6a041c08300ca0a6c37b828502f604fc0cd82c48133020400e809900b2011c6d9841a813300740408ea9083602640ce81c506050266140801c81030074040843d11b60264754809a817f06ec1208194813710f40688c568103020400e409980063aa402c40919d520342040c0791d52234a03cc059000601ce0688c4e803b23245fa9105087a10d45f6801d17e50056040830500e6005403980810a42025c1828013010e00cc06580ad08a20bac8e5899b04661bb2039c09701020fec6a7807314e6090c80e88d503160c04636407381020c1403980870622009c13f875704bd01ce0408657010a02040398b55006e0c443ab8af880e702041ff8d650c2e3ae41d18091010202141ff8d43012e18bc11780870bda06140c3818b1efa359475c839b07460ef41c3807907d218f4177878b060a00041768351069a0c241a4855b090201cc29d8454812f004c36040858026006c3604081802610f40f7801b175901f601882fb05fa01f453f80810bda3132040c289002206da03ec18b0312242203cc275041e081a038c60d031640742d688011ad2353c2d883050036004c0198eb1019608ac18283fb087e0c5463b911f0bea3f0a037c3f10c160c9a032cd9502d201e40b6405587b635a46088ad7034608dc24187d11d0e07dc26b8df3181d014e0098ba2809f004c5d1801b18b9012e0948b9c8087010c17e88c917e62fd4531821302620de2021c04317ea2fcc21a84a3010e350c02582eb1665012e0198bed0a22298c2de8bfa80872fac5fa8ad517e61eec2fc8fcf0de22fba01cc3b3128d005600a808680630214009c04b0026184c0184013809e010c0258013007230f44a48065188100e6009804b084e00c2009c043009e004c61e804b00a63fe46208c4312923114623803913aa14bc1e184df005640e2009c3010025014e0188e09009702fc0d480308073151c0e9804a806300e401880990072013e17e8012807300c401c8a6d14de010c1a18a7700e229e201cc031009e010c38b80530062013c0218343036e00e419e8d6d1e6a0e1c20b8055024a31cc62c850f004501566b683870686085c02a806f07b5013e61e8c47009e00c41a18c4500e31eec037c5f90325014e0fa8030809f00c400980531b6631044a4801d1ff2040c13e802b009d014e01881f51292310461e805300cb01bc0404053989a3114032854f04fa152c027c7411685011e180804e8047008c8394031817e07040188c3f09c229c40628c5f236a319c1c6807d09aa) (ReplayFast.packedGroup 6 0x65c3058099050600d401dc0f3022d00d616b82cb059d00c601d81db011500b603a81c1010d007665389c6801f000c00e800f002602cc5f4400f803a07d461f801d1c7a0cc40fa800f013e032c84b84ec803f034461e401d9c7a0cc40fa81df001e12441ca8003003a0c048e580ab015a00b4065801f006201cc5f640318732000c01885cd1a5634841798b0519723ffc5e04031892207fc10580ba805b0cc400980b317da007c599401d9c7a0cc40fa81df0732003c24883950006007400991cb015602b4059830317da1a2400f80bd166d0076378801c803f0f4400f401d801e38f419881f503be0e642488395003a1a5c01681dd0396097c1198031174a409c469403186ce406c202402d805a03a45f68aeb14e20eac469402d878a0e0c05680cb07a209ec5f6847915d500760fa8395000603440338035043229bc5d18c53189e234400e894a80430f9c61f401f83e60084301401d805a0992007c00f003a000c05980d118b9003e0078bfb003b003c7048031239638f4055801f00c200745f64061806a3b5c0cd8e0300c100760078031003e00740018ca717d5007e1ca849f239602ac001801f077102f659a8ab50e7a29042c588aa811b451c0234031800607e2007c0030026003c00d867a801f05bc001804f001e00c405e80bf011a33dc47d8a9f0602338c6ed8caa817f023405e8031001e02fc47d830119c62a7c2d88caa817f0e5478d83d9162d023600a8c4c801f004c36080130312003c33980bd011a114c8e58e3d019602ac19880bf073211641e280d9006603a206cca9f19ee042465540bf8b763b1c01980e71955023604680c6817b12441ca80f7011a17ec1ea8e48801f31340c4800f09220e5405e8f1b017e084c7588233163e03642fd864b1b5620ac59d846f164102fe5558a3d04663b446f89016817b02f45588aab046a051a05ec395001e03f42fd818902123ac411982f316460e6405e408d802616bc2e9808d017e313408a8bb30aaa16bc0c48e8112fa1db42268d19005a109c67b41158026227c487841f118d03f600980fd1556344c5ef8109121103f62aa8013092203640558381073203f444f82d9121d03f6009845f047e2f9a05fc673072a3c6c002866f0b5e02342b380fd01b202fc54240fd92f22e24016856119c5036600980d9113e231c2d888a881b315542d780131c8608cc51e909115a502fe1ca8f1b11ce2c0c8368cb0811b004c8e580ad060237e431d8a5716622d948548b88804309ec08a401fa39638243528e3d1e3612542288003093e1c341eb835d1fa602341fb80bb003e00843ef84ad004a02fc269822081770fc41fb84b2808b082c022405b97ea2fbc38485af0892084c0b1902d00862fe40a58ad5214a000c5f586d500b602ec4e38bed092e0362070cbf100fe010c5fc80570bf20bec7308bea80ff40b403f918b02c502ee02d8bed01562fec05d8b330e8e0f4428f80e08177298c02d8bed17f202ac0018beb017603868e58bf681770564286854f042e043407186410cf217e4252813d04e612ec23f80e1023a271a02dc00317d602ac29789c7024a1bc402d8efe8137047c1fc8e1f0175015604d80fc8017002c02a40d9801603620a5c00b0d850526005888e8003002c000414780160cd207dc00b01f505160058656827b002c225413b80161a6a09ac00b048504c600582e8825f002c2f6412b801616d2092c00b08b9048e00584f08243002c6c6411b801614f208ac00b2161044e005880a8223002c892410d80161352082c00b0fa1040e0058ede81ff002c0fb40f98016120a076c00b0cbd03a6005854881cb002c1ff40e380160b52070c00b09e50376005828681ab002c1e140d3801615fa063c00b080d03160058f66805700ac00840878016077404340c18016094a05fc4c90e4a000c1db40a1801614b2013c011006a07040138271035902660cc84410bce0654230409580160dda047c00b07a50206005825880ff353c03cc00b07f501be00584fe80af002c1ed405180160a72024c2370ab1011600583c0806f002c047401d803a0852017c00b109900764f083a91b662762008c087001700dc00e843d0016000c62b400b8016446c00e400b8016007421e801115e5002e005802f003a10fc21e843321be3b4a005c01d087e10f4647802f06d6016401b801d087a0c14005908118ae011402483a5005a0bec20e8ef718f5012600e8305001607040da403780de00bc00e843d0022002c219912322f632341048dcd223500be00e8305018a015a00ec0490182002c017803722da000c02c9081002200745758c3f18d2317c6338237074a35bc5384049801600bc0e28037818200bc001805900160a24140806b082500be0178037051100f613d8c6a806f002c6e6803d005e0144008800b189e317c095803705ca09fa01ec02f017e01e2017c051018200bc01e8db300b100f60058271001642041a18027007a012400e801113ae2ba461e8b451296316c097823700fe0afc091834b073238ec6284049804e002c840801100923b1c69783a115ed012601e8027002210740878ec71a560d2c1cc8e3b18e2276c5768b8f18e900be0608051001602041a18049002200740f581b1014210742b88099007a06cc04a802f0cee0552040c0d1225101460408051004e0262028c0c7189e0a2403c800b00a2))) (q (q (ReplayFast.packedGroup 6 0x514023400982ba0014003802500620c8c5f6804702a23c541a581110c06359475b838701ea010a002c0050026001c01880110012005c360807d0a120c8c17d80a90256031c6a785d3002a00ac2de898f13221cbc488402b80261b044c080a713690056003801100ae031c002801300621b0419182fb015212fc2a38939014e247a002c0070062004400b850906460bec054812b018e353c00a81270009005600986c113de246439789f08023004c00380310152004408980ca802330fc00382fb05fa004400980310152032c0428033053e29c401e852b10c5001e00a802514c6017c0038bed079a00cc051810317e6067c5fb4007804a005402f850917e6001c015832f1ada2fd45fd838721f21672015c02b1289005602f8051002a051461f401580a2025c00d805f002a29c40438c6a802b005401a405180261b0401a805f001201440728065129235940dc8c4c80cb002402880e51aca019453f81b91245019606385d3025e04d42de818b19020c04470405f806202a402780131686290c866812f026a062c45683012219013e01290d0808f02dc0184035a29a009401a8ba3187a009402783cf008e29bc13d82130b7a35842e883870b2a35b46b5894a808f0094023814517822fb464b8a870036084c0698cc2808f009401ac01317d500960188081006a02ac62880250a12020401a80652299009601a80250102315201ac025006202ac02c8e5f0152001c85082810c16066427280690b9600d42f3805f008e020c29b810b0ff203da034c06d004e01a2036c2fd019d01a6055805913be0a040c182fd11b2024c4a940358502066401a40258062009405580591cbe429c07390a2806b172c2f3821f0ff20452012c081004a00d462b4065828a313a01ac00705fa00d40598047808e00c201ac0310152428405580591cbe0a040cc84e50c1600942248007006a179c03280830231019601880a9012900d605580590502065c0cc81831d320bf405482d704823ec42e580351ea2072407582d102da0e641058225072e0bb419883391bc20194034893b012622e2034c121011223d2032c9b9145627cc0a48a08804b112401880ab00b2397c003806d00d2009403282d705b607240b4809f03b604fc16240658062019403680690892009405580591cbe001c0c080df063a027a032c03101560164224806901b2397c054806501e6076406b82e32142182c27281198a6e042c3fc8505002e111c7698499022b0e5c25a410b8c1602a485080ab00b2087c15280f78a0a126400b813681e7078415487f281af00c40558059089201a406c81d905c600c405580590bfe060c01880ab00b2397c040804d18a501a6036803101ae011e2e58031015601648a48047000e0a042f38d2505460d1c03440d78156016472f809f81ce2772036c03101560164754809f00da033e00380b3a1ae37da04fc0310152042c26f4089812605144b34081806202ac038c2ef01650096055805903363b5c15d80250232035c0bd40318062000c0408aeb058e2ba2018c0810062004c5738aeb158e28cc00a8ae900e20bec5774031813e033c578402d8c160a0407986c5005a045c01880891c09033e04f8ad5019e397c57780e715e503a607b80e4817b0a040cb81990c1603a405e80af0506045437384cb0a32141208ac18103c20b4489340f79a8635946ff822b1c5a0e6484e40e98502124c8a385e70a2e0e5c1cf40bd89260b3410f84ae800303940008d650d5d029e0c5812e813f02f40748ad50102027c1a481c100d60164001800f015a089c0658efd160a15d458482670452209a04fc0e915aa029c0ae809f00b1029e05e80e915aa03dc57482fd0502065c053802701f70a040cc800301f602ba084c2810332065c0cf80fd9cbe08041a28d8305da119c11d81bf082e0b3207dc03100bf0d1402f40f786da0162074c0bd0102004c573801104be2ba417e82fb035203ea05ec08115d602f40688ae7002a2b52069c0d303fd02f60e0808115e62bac1a98f1e8117007400780ae810307d42848af1017a020404580e915e5022e02c8e5f01162c1c17e832305021b14453892f0306024c4d2835b027202ba074c05901cf068414040d985c20b740e485d481630aec05840b381660162058ced7033602c2040c08b15ee020457640bd817a004c56a40bd811602f4057810115da020488c40bd817a2b5205fc21301fd02f6573808b015e040405e8235223102f657380c70ba602f4568862f147102f606385d3025204c43178a3505fa222204cc74701c5022e0fa808b013211148bd8ad48133022c04c80bd15aa02cc011c00716720ce417b82ed1e6a0e5c20b8022817b016456240998116057404c809f80060dac85280d115d102660ae805915a9022e0098ac715ce022c0578101200604d409788a103160c04577408b80120dac05680c70ba62adc82f85bd15f1021e06985bc80f73ccc2af808e80eb05145f64073806601ea01cc013174100b600186cb05f1007603a802d00d61bd400e808517da01cc01c815117d500e6016806b010a2fa200ec085005a01ac00e870d17ed0076039802d00d601d45f686f51b9a021c5ff8c21024a03946a18e2915b6007405482970071021e016806b0dea01d45fc83a100220b940ee4073805a1b02035d1bb00cd00b60358013005901ae140806b0332) (ReplayFast.packedGroup 6 0x2d400c8cca8027003c00a8c5c802300540078c5d001e315c0088007001e000c1b5805917d5004600780130036004462a8007001e46ec00e8b368037003c0018cc90a120074660814516d9004e009800f18b5004e00680b5041603fc115847b0926004c00180790c520dac1408425008d006624784b0802b004c00a801900060dac02c815d001e001462b859d016a1594537913f0062144a00cc00f18a90056001836b0026016428481c1001e313c00780032286073a009c007001e2faa003c019000a003400385b1001e00540294007801a00640078009002a004c0038bc4802b006400f801500360bf4010c00911ad007e00d801300122ea200dc2fd0032003400280130b621a2c002800d002600642d882fd04660504460401980320034002823301810066009816f001e00240d2801903160bf454540198026003c17e8a5a8023000c1b5900500090026001800501aa0bec004801117d50056006821320320012004c019001a0014004801480330bec0068003000a00542b98052802b0bec009800f14b60c0400282fb001a08cc0988892801b000c002800d18860bec06a8c3c8023000c1b58028801f001406a8002801b000c0078011001a2fa45d08c3d0502060c00a8c45002e312c091819f1891005e14081970332000c1b5804301f900560088ba1001a2fa40738c4680230034001836b02ba0172007c0d500090036001800501aa0034001836b0026010461e8c4d187e1ad47be8021070e37da006c013174230f40c58509064601e4622833f1291000e0068003007200545364003801a004c00880030cf600340028233017e003400d8005001e00ac53f400f801a00141198011015a029407f400d8022005c00f800d004a00bc007803701a2397c002809111ae0a040c1801901a2397c01981f518c100de01b80d1007a1254140818300923aa402b80c711ba152c43684cf011a21ea024c10d011e08ac695862d0c9e0bca01ec0050142034475488de806f034401e820b006d00f6002816b030601ea01bc00501e200dc06385810ba6041c05c400f805e004400b801f004a003401e800f01a205ac10580ad16a61684002400f81a2397c00280ad0336012c45a8b8701e20e9c0248217001e2e12025c0d10336060c00280ad00f622f42cf800f117500f60128011002e007c0688e5f092a1c04025803d09d20a040c180ad169601341788b47088e0d4408781c104fd00f60088017003e012c0568b551b6600f2025c011015a2d3a017c011015a00bc521403d87522d1a01ac0050186066c04e80b0805f00bc0088a7f14f2005c00f8db3075229c2017ca790022005c00f802501a20034056800509d209ec0fe802f045229f424a870101a23aa400280c3102e397c02b83a901ba17e4538822b05e6110c3f680c914ee122c33e402f9cbe29d2012ca63001a004400b801f005e0094820402fa082003c6d9809917ed003600880ad0019007e0018c3d000629bc00f8003070a02b475e8267001e038c62c401f80062fac5d18c551d52003c72f8003003e3f1462988d1005e060c0188168805f000c0078c59042e0014091858d18b608ac24a84d1030214940e6847318ad007e0018e5f18a605ac0c1804d18ad005e00b801f002205740688003027629ba00fc0110006057400f4017802e298a015c27b02350046008804b006a00ac5f74011806a00f462080050466051c00880bf005e0742008c005018602bc0808011209d012e00280c3015e00d4532801314bd00be6208a73000a012c11980bf005e2e9a025c02f01de00d401ec01114c900be009802e806b00d401e8c50808f00140618076807b05bc0174035807a016414081991cbe010c0cb8ea9006a03f402c8aa51542039c551404380b20014061916f033e02f40118446807b31d402c8ea9000a030c140860b030602bc62088d514e6001411b80f11e66158c2be85871a86033473a809b025a38e201ac005002e00ac07781090502060c72f807b11fa240407388fe806305940bf827702f900be0388bee8057004c00b8ba700260e1200bc011002a001c056815d002e00ac0688d9d004a032a015c449042602b4001815d17d6019c035849504ce14240658701040e17442ca802b0de2252a015cd6b228a0f4462e4017802e000c5f581f50426000c62b869f189d005e0ae80d100b62fca00ac011002a005c6238c450a12086a012cbed006600da00bc0031932000c0568b570a1200bc64b4015800630f46238015002e062c0264015802a310c00b818907520c040fa88e4802f05740688be8802b003c1d480791a9e058476a81f501b50046620800702ba01645f74009846602fa003c213000a08cc07f4005800a00c405480ab1692001401880ab14e6001401880ab1882001c0098005006202ac5d3800701ca350c00280310156006c2de8c76800f00c40558005004a2fba002c005004a2fa40028025002a001c00481c117e5002600486c0800f00140128007002a0c8c5f6807300210056002802521a2009400a800500e9005600280250012001c025850905f600540d7816917e22fcc0d08bf4802b00440028025000e0bec4a28bf1000a00942848bf3000a0094004804b17ea001401284b9009a11942bb8183066205ac176820b223a298a008c005009d0026002802500120044284807e80230574002802517da)) (q (ReplayFast.packedGroup 5 0xc00582fd00260004004832301b2004401f4003801600340098001000e000c54081c10a1207745f686b517f500360068001000e2fe2009c00d0002001c5fc8001000e004c5fb800b05fa2e54000800f000e000c00288c91fc6298a009c001000e2e540038001033e12341cb82ed068e02ec816804480230ce4164400d800e0004007800d000600140828bf7046e0e9407c80ff01da135c10583870e9612d2000c005018600040088e0503020b04165860b00060dac01d80ae8023000c1b5800500b2004c000800f001a004411b8c8d01ce321a008c011041603fc00640138026002c001836b00b20a0475480050186070436280fa80270aac001836b00b200441408199033e0892008c00306d6016414080110bce076c013800306d60164140816d02f200440cc82cf08620014061860b015e045c03182ed070e000c00280c50002000c1b58059001e0dd40738c8c8023000c1b58059050206640b68431000a030c16b81bd054e02bc005860b0002000c1b580591d520014061802d20e10006001836b00b2002c754800f002e004c000889901ce226a000c00306d601640098ea9001e000407388da8003000c1b5800b008601647548011002e004c000849305020034074890a8027000c1b5805900160a0402180170306004c53b80191909004e001836b0016010c00a400180060dac02c82810306004c000801b19ce006454b401b80260004001836b00b20a040c1800f01ce33b400c8a9880030004001836b002b016400780e70502060c645801914f1000600580030002000c1b580590502060c68b80191559004e001836b00b2002c754800f00260054073800112190056001836b00b23aa446d401380060dac02c8ea9001e23cc07388f48023002c001836b00b204cc011400f801e002463f801500260044005828103060024001836b008631f453a8019801a000c00280f11e66080c1c940158026004475480208023001c0084013800e000c1b58059002300245f8400f8016001c0048003001a0dac25b800f00b22e640a88bed0a120382007c00700122fc4754800911ae003c0048a74801f00141408183001a08dc00183a50b05002e004800f18a6001c0078003001a0dac00280c3002212dc0828013002a01645fb848f001500560068003000a0044082800f18b200540098005001a004411b8003074a12dc003800f0012030c247808b1816380c2728a8d00320e1c17684b1041634742e68da3221223ac01a80608033001c0078c0b000a003411b8003074a3a1c88a86110416368c6da910911d50056009800d000600140088105046e0e9400780f901da03fc26b83870416) (ReplayFast.packedGroup 1 0x1bc0a18007000200345f68003000a030c009800b05fa0154007800911922fcc5fa84851e3e11ec25c86290c9a298c305838f01e2385c1868804801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28676 : (runProg 6 (evenMask 217) (s28676,get4 s28676 0) p28676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 44] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h85 h89 h98 h100 h110 h114 h115 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28676 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4959,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1245 96),(R Z7141 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2404 48),(R Z7582 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3665⟩,⟨⟨(R Z323 u3 3),Z6740,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1502,(R (R Z7239 u74 74) u89 89),Z1502,Z1502⟩,⟨Z2865,(R (R Z7677 u21 21) u85 85),Z2865,Z2865⟩,Z3874⟩,⟨⟨Z618,(R Z6865 u119 119),Z618,Z618⟩,⟨(R u100 (R u98 Z1860 98) 100),(R Z7347 u89 89),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z3152,Z7822,Z3152,Z3152⟩,Z4182⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7038 u74 74),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z2133 u97 97),Z7471,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3420,Z4497⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5491,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1354 u74 74) u89 89),Z7162,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2646,Z7616,Z2646,Z2646⟩,Z3733⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z6767 u21 21) u85 85),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1556 96),(R Z7272 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2962,(R Z7706 u89 89),Z2962,Z2962⟩,Z3995⟩,⟨⟨Z676,(R Z6902 u74 74),Z676,Z676⟩,⟨Z1899,(R Z7394 u119 119),Z1899,Z1899⟩,(R u110 Z3201 110),Z4259⟩,⟨⟨Z1024,Z7060,Z1024,Z1024⟩,⟨Z2203,(R (R (R Z7501 u21 21) u85 85) u89 89),Z2203,Z2203⟩,Z3460,Z4607⟩⟩,⟨⟨⟨(R Z244 u85 85),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1403,(R Z7189 u74 74),Z1403,Z1403⟩,⟨(R u113 Z2712 113),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3793⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6794 u21 21) u85 85),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),Z7304,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7774,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4063⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6952,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u110 Z1959 110),Z7422,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3317,Z4335⟩,⟨⟨Z1140,Z7088,Z1140,Z1140⟩,⟨(R u48 Z2255 48),Z7531,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3533,Z4663⟩⟩,⟨⟨⟨Z289,(R (R Z6473 u21 21) u85 85),Z289,Z289⟩,⟨(R u96 Z1444 96),(R Z7214 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2782 u114 114),(R (R Z7661 u21 21) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3847⟩,⟨⟨Z551,(R (R Z6828 u21 21) u85 85),Z551,Z551⟩,⟨(R u96 Z1652 96),(R Z7328 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7806,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4130⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z7009,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R Z7441 u89 89),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,Z3353,Z4411⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R (R Z7114 u21 21) u85 85) u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2339,(R Z7557 u119 119),Z2339,Z2339⟩,Z3613,Z4727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5306,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1280 u9 9) u57 57),(R Z7148 u119 119),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2408 48),Z7598,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3672⟩,⟨⟨Z346,(R Z6748 u74 74),Z346,Z346⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7258 u74 74),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R Z7681 u21 21) u85 85),(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128)⟩,Z3878⟩,⟨⟨Z628,Z6873,Z628,Z628⟩,⟨Z1875,Z7369,Z1875,Z1875⟩,⟨Z3156,Z7826,Z3156,Z3156⟩,Z4195⟩,⟨⟨Z992,(R Z7044 u74 74),Z992,Z992⟩,⟨Z2139,Z7478,Z2139,Z2139⟩,Z3428,Z4523⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5625,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z7168 u119 119),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),Z7621,(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3759⟩,⟨⟨(R u65 Z443 65),Z6778,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1560 96),(R Z7281 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7710 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4017⟩,⟨⟨(R u110 Z706 110),(R (R Z6920 u21 21) u85 85),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1919 u97 97),Z7403,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3228,Z4281⟩,⟨⟨Z1039,Z7065,Z1039,Z1039⟩,⟨Z2212,(R (R Z7506 u21 21) u85 85),Z2212,Z2212⟩,Z3491,Z4623⟩⟩,⟨⟨⟨Z255,Z6325,Z255,Z255⟩,⟨(R Z1408 u89 89),(R Z7194 u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2734,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2734,Z2734⟩,Z3799⟩,⟨⟨Z522,(R (R Z6806 u21 21) u85 85),Z522,Z522⟩,⟨(R u96 Z1603 96),(R Z7309 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z3031,Z7789,Z3031,Z3031⟩,Z4091⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1969 98),(R (R Z7427 u21 21) u85 85),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3322,Z4350⟩,⟨⟨(R Z1145 u85 85),(R Z7096 u89 89),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2308,Z7536,Z2308,Z2308⟩,Z3542,Z4686⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z6489 u21 21) u85 85),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1451 96),(R Z7222 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2789,(R (R Z7665 u21 21) u85 85),Z2789,Z2789⟩,Z3854⟩,⟨⟨(R Z562 u67 67),Z6848,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7334 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3105,Z7810,Z3105,Z3105⟩,Z4143⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z7013,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u48 Z2050 48),Z7455,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3372,Z4423⟩,⟨⟨(R u32 Z1212 32),(R Z7119 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 (R u110 Z2375 110) 112),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,Z3617,Z4734⟩⟩⟩,⟨⟨⟨⟨Z158,Z5434,Z158,Z158⟩,⟨Z1313,Z7152,Z1313,Z1313⟩,⟨(R u48 (R Z2471 u46 46) 48),Z7603,(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,Z3699⟩,⟨⟨(R Z352 u67 67),(R (R (R Z6752 u21 21) u74 74) u85 85),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1521 32),(R Z7262 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2927 113),(R (R Z7685 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3884⟩,⟨⟨(R Z643 u9 9),(R Z6884 u74 74),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1886,(R Z7373 u119 119),Z1886,Z1886⟩,⟨(R Z3182 u46 46),(R Z7839 u119 119),(R Z3182 u46 46),(R Z3182 u46 46)⟩,Z4223⟩,⟨⟨Z1001,(R Z7048 u74 74),Z1001,Z1001⟩,⟨(R u110 (R u98 Z2167 98) 110),Z7487,(R u110 (R u98 Z2167 98) 110),(R u110 (R u98 Z2167 98) 110)⟩,Z3445,Z4534⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5820,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1373,(R Z7173 u74 74),Z1373,Z1373⟩,⟨(R (R Z2676 u114 114) u115 115),Z7625,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3763⟩,⟨⟨Z471,Z6784,Z471,Z471⟩,⟨(R u32 Z1574 32),(R Z7292 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2996 u114 114),(R Z7722 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4030⟩,⟨⟨Z738,Z6932,Z738,Z738⟩,⟨Z1924,Z7410,Z1924,Z1924⟩,(R (R (R Z3258 u111 111) u119 119) u128 128),Z4303⟩,⟨⟨Z1107,(R (R Z7070 u21 21) u85 85),Z1107,Z1107⟩,⟨Z2235,(R (R Z7510 u21 21) u85 85),Z2235,Z2235⟩,Z3498,Z4637⟩⟩,⟨⟨⟨Z267,(R (R (R Z6449 u21 21) u85 85) u89 89),Z267,Z267⟩,⟨(R u32 Z1418 32),(R (R Z7198 u74 74) u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2750,(R (R Z7653 u21 21) u85 85),Z2750,Z2750⟩,Z3816⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6820 u21 21) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),(R Z7316 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z3047 u115 115),Z7798,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4103⟩,⟨⟨Z830,(R (R Z6976 u21 21) u85 85),Z830,Z830⟩,⟨Z1989,(R (R Z7431 u21 21) u85 85),Z1989,Z1989⟩,Z3326,Z4362⟩,⟨⟨Z1165,Z7105,Z1165,Z1165⟩,⟨Z2315,(R Z7542 u119 119),Z2315,Z2315⟩,Z3560,Z4706⟩⟩,⟨⟨⟨Z309,Z6726,Z309,Z309⟩,⟨(R u96 Z1458 96),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2807,(R (R (R Z7669 u21 21) u85 85) u119 119),Z2807,Z2807⟩,Z3861⟩,⟨⟨Z567,Z6857,Z567,Z567⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R Z7338 u21 21) u85 85),(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨Z3121,(R Z7814 u119 119),Z3121,Z3121⟩,Z4159⟩,⟨⟨Z941,(R Z7018 u119 119),Z941,Z941⟩,⟨(R (R Z2108 u9 9) u57 57),Z7462,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3384,Z4450⟩,⟨⟨(R u96 Z1229 96),(R Z7123 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 (R u110 Z2385 110) 112),(R (R Z7572 u21 21) u85 85),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3642,Z4811⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z5441,(R (R (R Z165 u2 2) u3 3) u36 36),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨Z1324,Z7157,Z1324,Z1324⟩,⟨(R u113 Z2517 113),Z7611,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3706⟩,⟨⟨Z366,(R Z6759 u74 74),Z366,Z366⟩,⟨(R u32 Z1535 32),(R (R Z7268 u74 74) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2942 u89 89),(R Z7700 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3971⟩,⟨⟨Z668,(R Z6890 u89 89),Z668,Z668⟩,⟨Z1893,Z7377,Z1893,Z1893⟩,⟨Z3191,Z7848,Z3191,Z3191⟩,Z4243⟩,⟨⟨Z1017,Z7055,Z1017,Z1017⟩,⟨Z2189,Z7495,Z2189,Z2189⟩,Z3452,Z4547⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5981 u21 21) u85 85),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,(R (R Z7184 u74 74) u119 119),Z1380,Z1380⟩,⟨(R u49 Z2687 49),Z7631,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3769⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6789 u119 119),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1578 32),(R Z7296 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z3005,Z7770,Z3005,Z3005⟩,Z4047⟩,⟨⟨Z761,Z6940,Z761,Z761⟩,⟨(R u110 (R u98 Z1955 98) 110),Z7415,(R u110 (R u98 Z1955 98) 110),(R u110 (R u98 Z1955 98) 110)⟩,(R u48 (R u32 Z3274 32) 48),Z4318⟩,⟨⟨Z1133,(R Z7078 u119 119),Z1133,Z1133⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7517 u89 89),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3505,Z4647⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z6463 u21 21) u85 85),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1430 32),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2757 u50 50),(R (R Z7657 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3824⟩,⟨⟨Z544,(R (R Z6824 u21 21) u85 85),Z544,Z544⟩,⟨(R u96 Z1644 96),Z7324,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z3054,Z7802,Z3054,Z3054⟩,Z4115⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6980 u21 21) u85 85),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1999,(R Z7436 u89 89),Z1999,Z1999⟩,Z3337,Z4399⟩,⟨⟨Z1180,(R (R Z7110 u21 21) u85 85),Z1180,Z1180⟩,⟨(R u110 Z2328 110),Z7546,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3591,Z4717⟩⟩,⟨⟨⟨Z316,Z6735,Z316,Z316⟩,⟨Z1479,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z1479,Z1479⟩,⟨Z2840,(R (R Z7673 u21 21) u85 85),Z2840,Z2840⟩,Z3870⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z6861,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7342 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R Z3131 u57 57),Z7818,(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4171⟩,⟨⟨Z967,Z7026,Z967,Z967⟩,⟨Z2119,Z7467,Z2119,Z2119⟩,Z3413,Z4462⟩,⟨⟨(R u96 Z1238 96),(R Z7127 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 (R u110 Z2389 110) 112),(R (R Z7576 u21 21) u85 85),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3649,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5008,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1255,Z7143,Z1255,Z1255⟩,⟨(R u48 Z2405 48),(R Z7583 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3666⟩,⟨⟨(R Z326 u3 3),Z6741,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1508,(R (R Z7240 u74 74) u89 89),Z1508,Z1508⟩,⟨Z2866,(R (R (R Z7678 u21 21) u85 85) u119 119),Z2866,Z2866⟩,Z3875⟩,⟨⟨Z621,Z6867,Z621,Z621⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z7352 u89 89),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z3153,(R Z7823 u119 119),Z3153,Z3153⟩,Z4183⟩,⟨⟨Z989,(R Z7040 u74 74),Z989,Z989⟩,⟨(R Z2134 u97 97),Z7473,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3422,Z4503⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5492,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1355 u89 89),(R Z7163 u119 119),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),Z7617,(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,Z3739⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z6768 u89 89),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1557 96),(R Z7273 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2965,(R Z7707 u89 89),Z2965,Z2965⟩,Z3999⟩,⟨⟨(R Z694 u46 46),(R (R (R Z6905 u21 21) u74 74) u85 85),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1911,Z7397,Z1911,Z1911⟩,(R Z3206 u128 128),Z4262⟩,⟨⟨Z1036,Z7061,Z1036,Z1036⟩,⟨Z2204,(R (R Z7503 u21 21) u85 85),Z2204,Z2204⟩,Z3465,Z4611⟩⟩,⟨⟨⟨Z247,(R (R Z6245 u21 21) u85 85),Z247,Z247⟩,⟨Z1404,(R (R (R Z7190 u21 21) u74 74) u85 85),Z1404,Z1404⟩,⟨(R u113 Z2713 113),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3794⟩,⟨⟨Z512,Z6798,Z512,Z512⟩,⟨(R u96 Z1600 96),Z7305,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7775,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4067⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6954,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1960,(R (R (R Z7423 u21 21) u85 85) u89 89),Z1960,Z1960⟩,Z3319,Z4337⟩,⟨⟨(R Z1142 u85 85),(R Z7091 u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2261 48),Z7532,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3536,Z4666⟩⟩,⟨⟨⟨Z293,(R (R (R Z6477 u21 21) u85 85) u119 119),Z293,Z293⟩,⟨(R u96 Z1445 96),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2783 u114 114),(R (R Z7662 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3848⟩,⟨⟨Z557,(R Z6830 u89 89),Z557,Z557⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7330,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7807,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4131⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z7010,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u48 Z2039 48),(R Z7442 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3355,Z4415⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R (R Z7115 u21 21) u85 85),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2340,(R Z7561 u119 119),Z2340,Z2340⟩,Z3614,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5314,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,Z7149,Z1307,Z1307⟩,⟨(R u48 Z2409 48),Z7600,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3677⟩,⟨⟨(R Z347 u67 67),(R Z6749 u74 74),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7259 u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R (R Z7682 u21 21) u85 85) u119 119),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,Z3879⟩,⟨⟨Z638,Z6875,Z638,Z638⟩,⟨Z1879,Z7370,Z1879,Z1879⟩,⟨Z3158,(R Z7827 u119 119),Z3158,Z3158⟩,Z4199⟩,⟨⟨Z993,(R Z7045 u74 74),Z993,Z993⟩,⟨Z2140,Z7480,Z2140,Z2140⟩,Z3430,Z4526⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5629,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1360,(R Z7169 u119 119),Z1360,Z1360⟩,⟨Z2672,Z7622,Z2672,Z2672⟩,Z3760⟩,⟨⟨(R u65 Z447 65),Z6780,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1561 96),(R Z7282 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2988,(R Z7711 u89 89),Z2988,Z2988⟩,Z4019⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z6924,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1920 u97 97),Z7404,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z3234,Z4287⟩,⟨⟨Z1040,Z7066,Z1040,Z1040⟩,⟨Z2229,(R (R Z7507 u21 21) u85 85),Z2229,Z2229⟩,Z3493,Z4631⟩⟩,⟨⟨⟨Z261,Z6327,Z261,Z261⟩,⟨(R Z1409 u89 89),(R Z7195 u74 74),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2743,(R (R (R Z7641 u21 21) u85 85) u89 89),Z2743,Z2743⟩,Z3800⟩,⟨⟨Z531,Z6811,Z531,Z531⟩,⟨(R u96 Z1604 96),Z7312,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z3032,(R Z7791 u119 119),Z3032,Z3032⟩,Z4094⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6973 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1977,(R (R Z7428 u21 21) u85 85),Z1977,Z1977⟩,Z3323,Z4353⟩,⟨⟨(R Z1146 u85 85),Z7100,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2312,Z7539,Z2312,Z2312⟩,Z3553,Z4691⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6491 u21 21) u85 85),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1452 96),(R Z7226 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2795,(R (R Z7666 u21 21) u85 85),Z2795,Z2795⟩,Z3855⟩,⟨⟨(R Z563 u67 67),Z6851,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u100 (R u98 Z1749 98) 100),(R (R Z7335 u21 21) u85 85),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z3108,Z7811,Z3108,Z3108⟩,Z4146⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z7014,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z2083,Z7458,Z2083,Z2083⟩,Z3375,Z4426⟩,⟨⟨(R u32 Z1218 32),(R Z7120 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 (R u110 Z2376 110) 112),(R (R Z7569 u21 21) u85 85),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,Z3618,Z4739⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5436,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1315,Z7153,Z1315,Z1315⟩,⟨(R u49 Z2501 49),Z7605,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3701⟩,⟨⟨Z353,(R Z6755 u74 74),Z353,Z353⟩,⟨(R u32 Z1523 32),(R Z7265 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2930 113),(R (R Z7686 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3885⟩,⟨⟨Z659,Z6886,Z659,Z659⟩,⟨Z1887,Z7374,Z1887,Z1887⟩,⟨(R Z3184 u46 46),Z7842,(R Z3184 u46 46),(R Z3184 u46 46)⟩,Z4227⟩,⟨⟨Z1005,(R (R Z7049 u74 74) u119 119),Z1005,Z1005⟩,⟨(R u110 Z2168 110),Z7488,(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3446,Z4539⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5821,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1374,(R (R (R Z7176 u21 21) u74 74) u85 85),Z1374,Z1374⟩,⟨Z2681,(R Z7627 u119 119),Z2681,Z2681⟩,Z3764⟩,⟨⟨Z472,Z6786,Z472,Z472⟩,⟨(R u32 Z1575 32),Z7293,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2997 u114 114),(R (R Z7723 u89 89) u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4035⟩,⟨⟨Z747,(R (R Z6934 u21 21) u85 85),Z747,Z747⟩,⟨Z1934,(R (R Z7411 u21 21) u85 85),Z1934,Z1934⟩,(R (R Z3260 u111 111) u128 128),Z4307⟩,⟨⟨Z1114,(R Z7071 u89 89),Z1114,Z1114⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7511 u21 21) u85 85),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3500,Z4639⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R (R Z6451 u21 21) u85 85) u89 89),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1419 32),(R Z7199 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2754,(R (R Z7654 u21 21) u85 85),Z2754,Z2754⟩,Z3820⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6821 u21 21) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),Z7319,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z3049 u115 115),(R Z7799 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4107⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6977 u21 21) u85 85),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1990,(R (R Z7432 u21 21) u85 85),Z1990,Z1990⟩,Z3327,Z4363⟩,⟨⟨Z1167,Z7106,Z1167,Z1167⟩,⟨(R Z2316 u46 46),Z7543,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3561,Z4709⟩⟩,⟨⟨⟨Z310,(R Z6727 u119 119),Z310,Z310⟩,⟨Z1466,(R (R (R Z7231 u21 21) u74 74) u85 85),Z1466,Z1466⟩,⟨(R Z2809 u51 51),(R (R Z7670 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3866⟩,⟨⟨Z587,Z6858,Z587,Z587⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z7339 u21 21) u85 85) u119 119),(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨(R Z3126 u57 57),Z7815,(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4162⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z7020,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z2109 u9 9) u57 57),Z7463,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3385,Z4454⟩,⟨⟨(R u96 Z1232 96),(R (R Z7124 u89 89) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 (R u110 Z2386 110) 112),(R (R Z7573 u21 21) u85 85),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3644,Z4904⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u36 36),Z5442,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z1327,(R Z7159 u119 119),Z1327,Z1327⟩,⟨(R u113 Z2519 113),Z7612,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩,⟨⟨Z379,(R (R Z6760 u74 74) u119 119),Z379,Z379⟩,⟨(R u96 Z1546 96),(R Z7269 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2946,(R (R Z7701 u89 89) u119 119),Z2946,Z2946⟩,Z3975⟩,⟨⟨Z669,Z6892,Z669,Z669⟩,⟨Z1894,Z7378,Z1894,Z1894⟩,⟨(R u110 Z3192 110),(R Z7850 u119 119),(R u110 Z3192 110),(R u110 Z3192 110)⟩,Z4246⟩,⟨⟨Z1018,(R (R Z7056 u21 21) u85 85),Z1018,Z1018⟩,⟨Z2200,Z7496,Z2200,Z2200⟩,Z3454,Z4550⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6053 u21 21) u85 85),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1382,(R Z7186 u74 74),Z1382,Z1382⟩,⟨(R u49 Z2692 49),Z7632,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3771⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6790,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1579 32),Z7299,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z3006,Z7771,Z3006,Z3006⟩,Z4051⟩,⟨⟨Z762,(R Z6942 u119 119),Z762,Z762⟩,⟨(R u98 Z1956 98),Z7416,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u48 (R u32 Z3280 32) 48),Z4323⟩,⟨⟨Z1134,Z7082,Z1134,Z1134⟩,⟨(R Z2241 u111 111),(R (R Z7518 u89 89) u119 119),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3506,Z4654⟩⟩,⟨⟨⟨Z276,(R (R Z6465 u21 21) u85 85),Z276,Z276⟩,⟨(R u32 Z1431 32),(R Z7206 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2759 u50 50),(R (R Z7658 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3829⟩,⟨⟨Z545,(R (R (R Z6825 u21 21) u85 85) u119 119),Z545,Z545⟩,⟨(R u96 Z1645 96),Z7325,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z3080,Z7803,Z3080,Z3080⟩,Z4119⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6981 u21 21) u85 85),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2016,(R Z7437 u89 89),Z2016,Z2016⟩,Z3339,Z4403⟩,⟨⟨Z1191,(R (R Z7111 u21 21) u85 85),Z1191,Z1191⟩,⟨(R u110 Z2329 110),(R Z7548 u119 119),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3594,Z4719⟩⟩,⟨⟨⟨Z320,(R (R Z6736 u21 21) u85 85),Z320,Z320⟩,⟨Z1485,(R (R (R Z7235 u21 21) u74 74) u85 85),Z1485,Z1485⟩,⟨Z2841,(R (R (R Z7674 u21 21) u85 85) u119 119),Z2841,Z2841⟩,Z3871⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z6862,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R Z7344 u89 89),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z3132,(R Z7819 u119 119),Z3132,Z3132⟩,Z4173⟩,⟨⟨(R Z984 u115 115),(R Z7033 u119 119),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z2122,Z7468,Z2122,Z2122⟩,Z3415,Z4470⟩,⟨⟨(R u96 Z1241 96),Z7137,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 (R u110 Z2390 110) 112),(R (R Z7577 u21 21) u85 85),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3651,Z4930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z5047,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R (R Z1278 u9 9) u57 57),Z7145,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2406 48),(R Z7587 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3668⟩,⟨⟨Z335,Z6742,Z335,Z335⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7247 u74 74) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R Z7679 u21 21) u85 85),(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R (R Z2887 u104 104) u119 119) u128 128)⟩,Z3876⟩,⟨⟨Z622,Z6868,Z622,Z622⟩,⟨Z1871,Z7362,Z1871,Z1871⟩,⟨Z3154,Z7824,Z3154,Z3154⟩,Z4186⟩,⟨⟨Z990,(R (R (R Z7041 u21 21) u74 74) u85 85),Z990,Z990⟩,⟨(R Z2135 u97 97),Z7476,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3424,Z4507⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5506,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z7166,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7618,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3756⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6771,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1558 96),(R (R Z7274 u74 74) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7708 u89 89) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4006⟩,⟨⟨(R Z695 u46 46),(R Z6909 u74 74),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1912,(R (R Z7399 u21 21) u85 85),Z1912,Z1912⟩,Z3211,Z4270⟩,⟨⟨Z1037,Z7062,Z1037,Z1037⟩,⟨Z2205,(R (R Z7504 u21 21) u85 85),Z2205,Z2205⟩,Z3488,Z4615⟩⟩,⟨⟨⟨Z249,(R (R Z6247 u21 21) u85 85),Z249,Z249⟩,⟨Z1406,(R (R Z7191 u74 74) u89 89),Z1406,Z1406⟩,⟨(R u113 Z2724 113),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3795⟩,⟨⟨Z518,Z6799,Z518,Z518⟩,⟨(R u96 Z1601 96),Z7307,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7783 u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4078⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z6959 u21 21) u85 85),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u110 (R u98 Z1967 98) 110),(R (R Z7425 u21 21) u85 85),(R u110 (R u98 Z1967 98) 110),(R u110 (R u98 Z1967 98) 110)⟩,Z3320,Z4342⟩,⟨⟨(R Z1143 u85 85),Z7094,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2295,Z7533,Z2295,Z2295⟩,Z3538,Z4674⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z6481 u21 21) u85 85),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1446 96),(R Z7220 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2785 u114 114),(R (R (R Z7663 u21 21) u85 85) u119 119),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3849⟩,⟨⟨(R Z559 u67 67),(R Z6831 u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7331,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7808 u119 119),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4135⟩,⟨⟨Z920,Z7011,Z920,Z920⟩,⟨(R u48 Z2044 48),(R Z7443 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3357,Z4417⟩,⟨⟨Z1201,(R (R Z7116 u21 21) u85 85),Z1201,Z1201⟩,⟨Z2341,(R Z7563 u119 119),Z2341,Z2341⟩,Z3615,Z4731⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z5368,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1309,Z7150,Z1309,Z1309⟩,⟨(R u48 Z2410 48),(R Z7601 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3688⟩,⟨⟨(R Z348 u67 67),(R Z6750 u74 74),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1519,(R Z7260 u74 74),Z1519,Z1519⟩,⟨(R u113 Z2921 113),(R (R (R Z7683 u21 21) u85 85) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3880⟩,⟨⟨(R Z640 u9 9),Z6877,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1880,Z7371,Z1880,Z1880⟩,⟨Z3163,(R Z7828 u119 119),Z3163,Z3163⟩,Z4210⟩,⟨⟨Z995,(R Z7046 u74 74),Z995,Z995⟩,⟨Z2146,Z7481,Z2146,Z2146⟩,Z3433,Z4527⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5630,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1362,Z7171,Z1362,Z1362⟩,⟨(R u100 Z2673 100),(R Z7623 u119 119),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3761⟩,⟨⟨(R u65 Z450 65),(R (R Z6781 u21 21) u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1572,(R Z7286 u74 74),Z1572,Z1572⟩,⟨(R Z2993 u114 114),(R Z7712 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4023⟩,⟨⟨Z724,Z6925,Z724,Z724⟩,⟨(R Z1922 u97 97),Z7408,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z3235,Z4294⟩,⟨⟨Z1041,Z7067,Z1041,Z1041⟩,⟨Z2230,(R (R (R Z7508 u21 21) u85 85) u119 119),Z2230,Z2230⟩,Z3495,Z4633⟩⟩,⟨⟨⟨Z262,(R (R Z6353 u21 21) u85 85),Z262,Z262⟩,⟨(R Z1410 u89 89),(R Z7196 u74 74),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2748,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2748,Z2748⟩,Z3810⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6817,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),Z7313,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z3044,Z7794,Z3044,Z3044⟩,Z4095⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6974 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1978,(R (R Z7429 u21 21) u85 85),Z1978,Z1978⟩,Z3324,Z4355⟩,⟨⟨Z1148,Z7101,Z1148,Z1148⟩,⟨Z2313,Z7540,Z2313,Z2313⟩,Z3555,Z4695⟩⟩,⟨⟨⟨Z300,(R (R Z6719 u21 21) u85 85),Z300,Z300⟩,⟨(R u96 Z1456 96),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2796,(R (R Z7667 u21 21) u85 85),Z2796,Z2796⟩,Z3856⟩,⟨⟨(R Z564 u67 67),Z6853,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z7336 u21 21) u85 85),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z3109,(R Z7812 u119 119),Z3109,Z3109⟩,Z4155⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z7016,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z2084,Z7459,Z2084,Z2084⟩,Z3378,Z4434⟩,⟨⟨(R u32 Z1219 32),(R Z7121 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 (R u110 Z2377 110) 112),(R (R Z7570 u21 21) u85 85),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3619,Z4751⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z5438,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨Z1316,(R Z7154 u119 119),Z1316,Z1316⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7609,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3703⟩,⟨⟨Z354,(R Z6756 u74 74),Z354,Z354⟩,⟨(R u32 Z1533 32),(R Z7266 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2933 113),(R (R Z7687 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3919⟩,⟨⟨Z666,Z6887,Z666,Z666⟩,⟨Z1891,Z7375,Z1891,Z1891⟩,⟨Z3189,(R Z7845 u119 119),Z3189,Z3189⟩,Z4234⟩,⟨⟨Z1010,(R Z7050 u74 74),Z1010,Z1010⟩,⟨(R u98 Z2170 98),(R (R Z7489 u21 21) u85 85),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3447,Z4543⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5835,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1375,(R Z7179 u74 74),Z1375,Z1375⟩,⟨(R u49 Z2682 49),(R Z7628 u119 119),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3765⟩,⟨⟨Z475,Z6787,Z475,Z475⟩,⟨(R u32 Z1576 32),Z7294,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2998 u114 114),(R (R Z7729 u89 89) u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4039⟩,⟨⟨Z748,(R Z6935 u89 89),Z748,Z748⟩,⟨(R (R Z1945 u34 34) u46 46),(R Z7412 u89 89),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),Z4311⟩,⟨⟨(R Z1119 u21 21),Z7076,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7513 u89 89),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3501,Z4643⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z6457 u21 21) u85 85),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1420 32),(R Z7200 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2755 u50 50),(R (R Z7655 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3821⟩,⟨⟨Z539,(R (R Z6822 u21 21) u85 85),Z539,Z539⟩,⟨(R u32 Z1642 32),(R (R Z7320 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z3051 u115 115),Z7800,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4111⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1993,(R (R Z7433 u21 21) u85 85),Z1993,Z1993⟩,Z3328,Z4387⟩,⟨⟨Z1168,(R (R (R Z7107 u21 21) u85 85) u89 89),Z1168,Z1168⟩,⟨(R u110 Z2326 110),Z7544,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3578,Z4711⟩⟩,⟨⟨⟨Z314,(R Z6731 u74 74),Z314,Z314⟩,⟨Z1473,(R (R (R Z7232 u21 21) u74 74) u85 85),Z1473,Z1473⟩,⟨(R Z2810 u51 51),(R (R Z7671 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3868⟩,⟨⟨Z588,(R Z6859 u119 119),Z588,Z588⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7340 u21 21) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z3127 u57 57),Z7816,(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4167⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z7021,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z2113,Z7465,Z2113,Z2113⟩,Z3395,Z4458⟩,⟨⟨(R u96 Z1235 96),(R Z7125 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 (R u110 Z2387 110) 112),(R (R (R Z7574 u21 21) u85 85) u119 119),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3645,Z4909⟩⟩⟩,⟨⟨⟨⟨Z184,Z5448,Z184,Z184⟩,⟨Z1348,Z7160,Z1348,Z1348⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),Z7613,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,Z3716⟩,⟨⟨Z380,(R Z6762 u74 74),Z380,Z380⟩,⟨(R u96 Z1547 96),(R Z7270 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2958,(R Z7702 u89 89),Z2958,Z2958⟩,Z3979⟩,⟨⟨Z670,Z6894,Z670,Z670⟩,⟨Z1896,Z7386,Z1896,Z1896⟩,Z3193,Z4247⟩,⟨⟨Z1019,(R Z7057 u89 89),Z1019,Z1019⟩,⟨Z2201,(R Z7497 u119 119),Z2201,Z2201⟩,Z3455,Z4551⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6121 u21 21) u85 85),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,(R Z7187 u74 74),Z1394,Z1394⟩,⟨(R u49 Z2693 49),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3773⟩,⟨⟨(R Z482 u9 9),Z6791,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1580 32),Z7301,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z3009,(R Z7772 u119 119),Z3009,Z3009⟩,Z4055⟩,⟨⟨Z764,Z6943,Z764,Z764⟩,⟨(R u98 Z1957 98),Z7417,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u48 (R u32 Z3283 32) 48),Z4326⟩,⟨⟨Z1138,(R (R Z7083 u21 21) u85 85),Z1138,Z1138⟩,⟨(R u48 Z2243 48),(R Z7520 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3510,Z4655⟩⟩,⟨⟨⟨Z281,(R (R Z6469 u21 21) u85 85),Z281,Z281⟩,⟨(R u32 Z1432 32),(R Z7207 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2774,(R (R Z7659 u21 21) u85 85),Z2774,Z2774⟩,Z3830⟩,⟨⟨Z548,(R (R Z6826 u21 21) u85 85),Z548,Z548⟩,⟨(R u96 Z1648 96),Z7326,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z3087,(R Z7804 u119 119),Z3087,Z3087⟩,Z4123⟩,⟨⟨Z883,(R Z6984 u89 89),Z883,Z883⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z7438 u89 89),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,Z3351,Z4405⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R Z7112 u21 21) u85 85),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u110 Z2330 110),Z7551,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3595,Z4723⟩⟩,⟨⟨⟨(R Z321 u3 3),(R Z6737 u89 89),(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1488 u21 21),(R (R (R Z7236 u21 21) u74 74) u85 85),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2852,(R (R Z7675 u21 21) u85 85),Z2852,Z2852⟩,Z3872⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6863,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z7345 u89 89),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z3133,Z7820,Z3133,Z3133⟩,Z4175⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z7036,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z2130 u97 97),Z7469,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3417,Z4487⟩,⟨⟨(R u96 Z1242 96),Z7138,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2402 48),(R Z7580 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3661,Z4948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5089,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1279 u9 9) u57 57),Z7146,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2407 48),Z7597,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3670⟩,⟨⟨Z340,Z6746,Z340,Z340⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7257 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R Z7680 u21 21) u85 85),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,Z3877⟩,⟨⟨Z626,Z6872,Z626,Z626⟩,⟨Z1874,Z7364,Z1874,Z1874⟩,⟨Z3155,Z7825,Z3155,Z3155⟩,Z4187⟩,⟨⟨Z991,(R (R Z7042 u74 74) u89 89),Z991,Z991⟩,⟨Z2136,Z7477,Z2136,Z2136⟩,Z3427,Z4511⟩⟩,⟨⟨⟨Z194,Z5603,Z194,Z194⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z7167 u119 119),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),Z7620,(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,Z3758⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6773,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1559 96),(R (R Z7279 u74 74) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7709 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4015⟩,⟨⟨(R Z697 u46 46),(R Z6916 u74 74),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1918 u97 97),(R Z7400 u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3222,Z4279⟩,⟨⟨Z1038,(R Z7064 u119 119),Z1038,Z1038⟩,⟨Z2209,(R (R Z7505 u21 21) u85 85),Z2209,Z2209⟩,Z3489,Z4619⟩⟩,⟨⟨⟨Z251,(R (R Z6301 u21 21) u85 85),Z251,Z251⟩,⟨(R Z1407 u89 89),(R Z7193 u74 74),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3797⟩,⟨⟨Z519,Z6805,Z519,Z519⟩,⟨(R u96 Z1602 96),(R (R Z7308 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7787 u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4079⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6964,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u110 (R u98 Z1968 98) 110),(R (R Z7426 u21 21) u85 85),(R u110 (R u98 Z1968 98) 110),(R u110 (R u98 Z1968 98) 110)⟩,Z3321,Z4346⟩,⟨⟨(R Z1144 u85 85),(R (R Z7095 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2307,(R Z7535 u119 119),Z2307,Z2307⟩,Z3540,Z4683⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z6485 u21 21) u85 85),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1450 96),(R Z7221 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2786 u114 114),(R (R Z7664 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3852⟩,⟨⟨(R Z560 u67 67),(R Z6838 u89 89),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7809,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4138⟩,⟨⟨(R Z931 u114 114),(R Z7012 u119 119),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u48 Z2045 48),Z7453,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3359,Z4419⟩,⟨⟨(R u32 Z1203 32),(R (R Z7117 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2347 u111 111),Z7566,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3616,Z4733⟩⟩⟩,⟨⟨⟨⟨Z141,Z5432,Z141,Z141⟩,⟨Z1312,Z7151,Z1312,Z1312⟩,⟨(R u48 Z2411 48),Z7602,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3697⟩,⟨⟨(R Z349 u67 67),(R Z6751 u74 74),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1520 32),(R (R Z7261 u74 74) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2924 113),(R (R (R Z7684 u21 21) u85 85) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3881⟩,⟨⟨(R Z641 u9 9),Z6883,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1885,Z7372,Z1885,Z1885⟩,⟨(R Z3181 u46 46),(R Z7829 u119 119),(R Z3181 u46 46),(R Z3181 u46 46)⟩,Z4219⟩,⟨⟨Z999,(R Z7047 u74 74),Z999,Z999⟩,⟨(R (R Z2157 u34 34) u46 46),(R Z7485 u119 119),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,Z3434,Z4530⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5746,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1371,Z7172,Z1371,Z1371⟩,⟨(R u100 Z2674 100),Z7624,(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3762⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z6782 u89 89),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1573 32),(R (R Z7288 u74 74) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2994 u114 114),(R (R Z7719 u89 89) u119 119),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4027⟩,⟨⟨Z735,Z6926,Z735,Z735⟩,⟨(R Z1923 u97 97),Z7409,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3250,Z4299⟩,⟨⟨Z1095,Z7068,Z1095,Z1095⟩,⟨Z2231,(R (R Z7509 u21 21) u85 85),Z2231,Z2231⟩,Z3496,Z4635⟩⟩,⟨⟨⟨Z263,(R (R Z6401 u21 21) u85 85),Z263,Z263⟩,⟨(R Z1412 u89 89),(R Z7197 u74 74),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2749,(R (R Z7652 u21 21) u85 85),Z2749,Z2749⟩,Z3813⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),Z7315,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z3046 u115 115),Z7797,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4102⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6975 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1988,(R (R (R Z7430 u21 21) u85 85) u119 119),Z1988,Z1988⟩,Z3325,Z4359⟩,⟨⟨Z1158,Z7104,Z1158,Z1158⟩,⟨Z2314,Z7541,Z2314,Z2314⟩,Z3559,Z4702⟩⟩,⟨⟨⟨Z304,Z6724,Z304,Z304⟩,⟨(R u96 Z1457 96),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2797,(R (R Z7668 u21 21) u85 85),Z2797,Z2797⟩,Z3857⟩,⟨⟨Z565,Z6856,Z565,Z565⟩,⟨Z1765,(R (R Z7337 u21 21) u85 85),Z1765,Z1765⟩,⟨Z3115,(R Z7813 u119 119),Z3115,Z3115⟩,Z4157⟩,⟨⟨Z936,Z7017,Z936,Z936⟩,⟨(R (R Z2107 u9 9) u57 57),Z7460,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3382,Z4442⟩,⟨⟨(R u32 Z1221 32),(R Z7122 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 (R u110 Z2378 110) 112),(R (R Z7571 u21 21) u85 85),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3620,Z4800⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z5440,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨Z1317,Z7156,Z1317,Z1317⟩,⟨(R u113 Z2515 113),Z7610,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3704⟩,⟨⟨Z365,(R Z6758 u74 74),Z365,Z365⟩,⟨(R u32 Z1534 32),(R Z7267 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2936 113),(R Z7697 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3959⟩,⟨⟨Z667,(R (R Z6889 u21 21) u85 85),Z667,Z667⟩,⟨Z1892,Z7376,Z1892,Z1892⟩,⟨(R u110 Z3190 110),Z7847,(R u110 Z3190 110),(R u110 Z3190 110)⟩,Z4239⟩,⟨⟨Z1016,Z7054,Z1016,Z1016⟩,⟨(R u110 (R u98 Z2179 98) 110),Z7494,(R u110 (R u98 Z2179 98) 110),(R u110 (R u98 Z2179 98) 110)⟩,Z3451,Z4546⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5869,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1376,(R Z7180 u74 74),Z1376,Z1376⟩,⟨(R u49 Z2686 49),(R Z7629 u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3767⟩,⟨⟨Z478,Z6788,Z478,Z478⟩,⟨(R u32 Z1577 32),(R (R Z7295 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2999,Z7769,Z2999,Z2999⟩,Z4043⟩,⟨⟨Z749,Z6939,Z749,Z749⟩,⟨(R (R Z1950 u34 34) u46 46),Z7414,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,(R (R (R Z3262 u111 111) u119 119) u128 128),Z4315⟩,⟨⟨Z1121,Z7077,Z1121,Z1121⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7515 u89 89),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3503,Z4645⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z6461 u21 21) u85 85),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1424 32),(R Z7201 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2756 u50 50),(R (R (R Z7656 u21 21) u85 85) u119 119),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3823⟩,⟨⟨Z541,(R (R Z6823 u21 21) u85 85),Z541,Z541⟩,⟨(R u96 Z1643 96),Z7323,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z3052,Z7801,Z3052,Z3052⟩,Z4114⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6979 u21 21) u85 85),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1996,(R Z7435 u89 89),Z1996,Z1996⟩,Z3335,Z4389⟩,⟨⟨(R Z1172 u21 21),(R (R Z7109 u21 21) u85 85),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u110 Z2327 110),Z7545,(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3589,Z4715⟩⟩,⟨⟨⟨Z315,Z6732,Z315,Z315⟩,⟨Z1478,(R (R (R Z7233 u21 21) u74 74) u85 85),Z1478,Z1478⟩,⟨(R Z2813 u51 51),(R (R Z7672 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3869⟩,⟨⟨Z591,Z6860,Z591,Z591⟩,⟨(R u100 Z1796 100),(R (R Z7341 u21 21) u85 85),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z3130 u57 57),Z7817,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4170⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z7025,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z2116,Z7466,Z2116,Z2116⟩,Z3412,Z4459⟩,⟨⟨(R u96 Z1236 96),(R Z7126 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 (R u110 Z2388 110) 112),(R (R Z7575 u21 21) u85 85),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3647,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z5459,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1351,Z7161,Z1351,Z1351⟩,⟨Z2628,(R Z7614 u119 119),Z2628,Z2628⟩,Z3719⟩,⟨⟨(R Z400 u80 80),(R Z6763 u74 74),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1549 96),(R Z7271 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2959,(R Z7705 u89 89),Z2959,Z2959⟩,Z3987⟩,⟨⟨Z671,(R Z6901 u74 74),Z671,Z671⟩,⟨Z1897,Z7387,Z1897,Z1897⟩,(R u110 Z3194 110),Z4255⟩,⟨⟨Z1022,Z7059,Z1022,Z1022⟩,⟨Z2202,Z7500,Z2202,Z2202⟩,Z3456,Z4605⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6153 u119 119),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1395,(R Z7188 u74 74),Z1395,Z1395⟩,⟨(R u49 Z2698 49),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3774⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6792,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1582 32),Z7302,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z3018,Z7773,Z3018,Z3018⟩,Z4059⟩,⟨⟨Z767,(R (R Z6947 u21 21) u85 85),Z767,Z767⟩,⟨(R u110 Z1958 110),Z7421,(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u48 (R u32 Z3284 32) 48),Z4334⟩,⟨⟨Z1139,(R Z7084 u89 89),Z1139,Z1139⟩,⟨(R u48 Z2249 48),(R Z7521 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3531,Z4659⟩⟩,⟨⟨⟨Z287,(R (R Z6471 u21 21) u85 85),Z287,Z287⟩,⟨(R u96 Z1440 96),(R Z7208 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2781 u114 114),(R (R Z7660 u21 21) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3842⟩,⟨⟨Z550,(R (R Z6827 u21 21) u85 85),Z550,Z550⟩,⟨(R u96 Z1649 96),Z7327,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z3093,Z7805,Z3093,Z3093⟩,Z4126⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z7001,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R Z7439 u89 89),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,Z3352,Z4407⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R Z7113 u21 21) u85 85),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2338,Z7556,Z2338,Z2338⟩,Z3596,Z4725⟩⟩,⟨⟨⟨(R Z322 u3 3),Z6739,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1490 u21 21),(R (R (R Z7237 u21 21) u74 74) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2864,(R (R Z7676 u21 21) u85 85),Z2864,Z2864⟩,Z3873⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z6864,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u100 Z1854 100),(R Z7346 u89 89),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z3145,Z7821,Z3145,Z3145⟩,Z4179⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7037 u74 74),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z2131 u97 97),(R Z7470 u119 119),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3418,Z4494⟩,⟨⟨(R u96 Z1244 96),Z7139,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2403 48),(R Z7581 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3663,Z4953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28676 ok28676)
